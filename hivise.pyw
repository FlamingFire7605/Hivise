"""Hivise: say "Hivise, <command>" to control Discord, Spotify and more."""
import array
import base64
import ctypes
import datetime
import difflib
import faulthandler
import glob
import io
import json
import math
import os
import queue
import re
import shutil
import struct
import subprocess
import sys
import threading
import time
import traceback
import wave
import winsound
from ctypes import wintypes
from urllib.parse import quote_plus

import keyboard
import sounddevice as sd
from PySide6.QtCore import (
    QEasingCurve, QPoint, QPointF, QPropertyAnimation, QRectF, QSize, Qt,
    QTimer)
from PySide6.QtGui import (
    QBrush, QColor, QIcon, QLinearGradient, QPainter, QPainterPath, QPen,
    QPixmap)
from PySide6.QtWidgets import (
    QApplication, QCheckBox, QColorDialog, QComboBox, QDialog, QFileDialog, QFrame,
    QGridLayout, QHBoxLayout, QHeaderView, QInputDialog, QLabel, QLineEdit,
    QMenu, QMessageBox, QPushButton, QScrollArea, QSlider, QSystemTrayIcon,
    QTabWidget, QTreeWidget, QTreeWidgetItem, QVBoxLayout, QWidget)
from vosk import KaldiRecognizer, Model

# With no console window there is nowhere to print, so throw output away
if sys.stdout is None:
    sys.stdout = open(os.devnull, "w")
if sys.stderr is None:
    sys.stderr = open(os.devnull, "w")

# Wake names -> what the recognizer listens for (first one it knows is used)
NAMES = {
    "Hivise": ["high wise"],  # said like "high wise"
    "Jarvis": ["jarvis", "jar vis"],
    "Friday": ["friday"],
    "Boggles": ["boggles", "bog gulls"],
}
RATE = 16000
ANSWER = "answer call"  # special action, not a key combo

# Starting list. After the first change, your saved list is used instead.
DEFAULTS = {
    "commands": {
        "mute": "ctrl+shift+f9",
        "unmute": "ctrl+shift+f9",
        "deafen": "ctrl+shift+f10",
        "share": "ctrl+shift+f11",
        "leave": "ctrl+shift+f7",
        "answer": ANSWER,
        "clip": "f8",
        "pause": "play/pause media",
        "play": "play/pause media",
        "skip": "next track",
        "back": "previous track",
        "volume up": "volume:up",
        "volume down": "volume:down",
        "start recording": "ctrl+shift+f5",  # set these in OBS
        "stop recording": "ctrl+shift+f6",
    },
    "sound": True,
    "auto_start": False,
    "has_volume": True,
    "has_recording": True,
    "name": "Hivise",
}
SETTINGS_FILE = os.path.join(
    os.environ.get("APPDATA", os.path.expanduser("~")), "Hivise", "settings.json")


def load_settings():
    settings = json.loads(json.dumps(DEFAULTS))  # a fresh copy
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as f:
            saved = json.load(f)
        settings.update(saved)
        # Give lists saved by an older version the volume commands, once
        if not saved.get("has_volume"):
            settings["commands"].setdefault("volume up", "volume:up")
            settings["commands"].setdefault("volume down", "volume:down")
        if not saved.get("has_recording"):
            for word in ("start recording", "stop recording"):
                settings["commands"].setdefault(
                    word, DEFAULTS["commands"][word])
    except (OSError, ValueError):
        pass
    if "routines" not in settings:
        settings["routines"] = json.loads(json.dumps(ROUTINES))
    return settings


def save_settings(settings):
    os.makedirs(os.path.dirname(SETTINGS_FILE), exist_ok=True)
    with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
        json.dump(settings, f, indent=2)


SOUNDS = ["Knock", "Pop", "Sci-fi"]


def make_chime(kind="Knock", volume=100):
    rate = 44100
    if kind == "Pop":  # a bubble: the pitch sweeps upward
        samples, phase = [], 0.0
        for i in range(int(rate * 0.13)):
            t = i / rate
            phase += 2 * math.pi * (250 + 4500 * t) / rate
            samples.append(0.55 * min(1.0, t / 0.004) * math.exp(-t * 22)
                           * math.sin(phase))
    elif kind == "Sci-fi":  # two quick notes
        samples, phase = [], 0.0
        for i in range(int(rate * 0.2)):
            t = i / rate
            phase += 2 * math.pi * (520 if t < 0.07 else 780) / rate
            samples.append(0.3 * min(1.0, t / 0.005) * math.exp(-t * 9) * (
                math.sin(phase) + 0.5 * math.sin(phase * 2.01)))
    else:  # warm wooden double knock
        samples = [0.0] * int(rate * 0.3)
        for delay, freq in [(0, 440), (0.085, 587.33)]:
            for i in range(int(rate * delay), len(samples)):
                t = i / rate - delay
                body = 0.4 * math.exp(-t * 24) * math.sin(
                    2 * math.pi * freq * t)
                click = 0.15 * math.exp(-t * 60) * math.sin(
                    2 * math.pi * freq * 3.9 * t)
                samples[i] += min(1.0, t / 0.002) * (body + click)
    loud = max(0, min(100, volume)) / 100
    samples = [x * loud * min(1.0, (len(samples) - i) / 400)
               for i, x in enumerate(samples)]
    out = io.BytesIO()
    with wave.open(out, "wb") as f:
        f.setnchannels(1)
        f.setsampwidth(2)
        f.setframerate(rate)
        f.writeframes(b"".join(
            struct.pack("<h", int(32767 * max(-1.0, min(1.0, x))))
            for x in samples))
    return out.getvalue()


chimes = {}  # made once each


def play_chime(settings):
    key = (settings.get("chime", "Knock"), settings.get("chime_volume", 100))
    if key not in chimes:
        chimes[key] = make_chime(*key)
    winsound.PlaySound(chimes[key], winsound.SND_MEMORY)


def microphones():
    """Names of the microphones Windows has, without the repeats."""
    try:
        usual = sd.query_devices(kind="input")["hostapi"]
        return {d["name"]: i for i, d in enumerate(sd.query_devices())
                if d["max_input_channels"] > 0 and d["hostapi"] == usual}
    except Exception as error:
        print("Couldn't list microphones:", error)
        return {}


def open_mic(name, callback):
    """The chosen microphone, or the usual one if it isn't there.
    Returns (stream, True if it had to fall back)."""
    def stream(device):
        return sd.RawInputStream(
            samplerate=RATE, blocksize=1600, dtype="int16", channels=1,
            callback=callback, device=device)

    if name:
        device = microphones().get(name)
        if device is not None:
            try:
                return stream(device), False
            except Exception as error:
                print("Couldn't open that microphone:", error)
    return stream(None), bool(name)


def press(keys):
    # Hold briefly so Discord notices the key press
    keyboard.press(keys)
    time.sleep(0.1)
    keyboard.release(keys)


def find_discord():
    # Return the Discord app window, or None if it's closed or in the tray
    user32, kernel32 = ctypes.windll.user32, ctypes.windll.kernel32
    kernel32.OpenProcess.restype = wintypes.HANDLE
    found = []

    def check(hwnd, _):
        if not user32.IsWindowVisible(wintypes.HWND(hwnd)):
            return True
        pid = wintypes.DWORD()
        user32.GetWindowThreadProcessId(wintypes.HWND(hwnd), ctypes.byref(pid))
        process = kernel32.OpenProcess(0x1000, False, pid.value)
        if process:
            path = ctypes.create_unicode_buffer(520)
            size = wintypes.DWORD(520)
            kernel32.QueryFullProcessImageNameW(
                wintypes.HANDLE(process), 0, path, ctypes.byref(size))
            kernel32.CloseHandle(wintypes.HANDLE(process))
            title = ctypes.create_unicode_buffer(256)
            user32.GetWindowTextW(wintypes.HWND(hwnd), title, 256)
            if path.value.lower().endswith("\\discord.exe") and title.value:
                found.append(hwnd)
        return True

    callback = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
    user32.EnumWindows(callback(check), 0)
    return found[0] if found else None


def focus(hwnd):
    user32 = ctypes.windll.user32
    window = wintypes.HWND(hwnd)
    if user32.IsIconic(window):
        user32.ShowWindow(window, 9)  # un-minimize
    keyboard.press_and_release("alt")  # lets Windows allow the switch
    user32.SetForegroundWindow(window)
    time.sleep(0.4)


def answer_call():
    # Ctrl+Enter only works while Discord is in front, so switch to it
    user32 = ctypes.windll.user32
    user32.GetForegroundWindow.restype = wintypes.HWND
    previous = user32.GetForegroundWindow()
    discord = find_discord()
    if not discord:
        print("Couldn't find a Discord window")
        return False
    focus(discord)
    if user32.GetForegroundWindow() != discord:
        print("Windows wouldn't switch to Discord")
        return False
    time.sleep(1.0)  # give Discord time to be ready
    keyboard.press("ctrl")
    time.sleep(0.1)
    keyboard.press("enter")
    time.sleep(0.1)
    keyboard.release("enter")
    keyboard.release("ctrl")
    time.sleep(0.8)
    if previous and previous != discord:
        focus(previous)  # back to what you were doing
    return True


def in_chat(search, actions):
    """Open a chat with Discord's search, then do actions there."""
    user32 = ctypes.windll.user32
    user32.GetForegroundWindow.restype = wintypes.HWND
    previous = user32.GetForegroundWindow()
    discord = find_discord()
    if not discord:
        return False
    focus(discord)
    time.sleep(0.6)
    steps = [(lambda: press("ctrl+k"), 0.8),
             (lambda: keyboard.write(search, delay=0.04), 1.2),
             (lambda: press("enter"), 1.5)] + actions
    for action, wait in steps:
        # Never type or press anything if Discord isn't in front
        if user32.GetForegroundWindow() != discord:
            return False
        action()
        time.sleep(wait)
    if previous and previous != discord:
        focus(previous)
    return True


def call_chat(search):
    return in_chat(search, [(lambda: press("ctrl+'"), 1.0)])


def message_chat(search, text):
    return in_chat(search, [
        (lambda: keyboard.write(text, delay=0.02), 0.5),
        (lambda: press("enter"), 0.8)])


def search_for(code):
    kind, name = code.split(":", 1)
    # "@" tells Discord to search for a person
    return "@" + name.lstrip("@") if kind == "call" else name


# The voice file is packed inside the app by "build hivise.bat"
VOICE_FILE = os.path.join(
    getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__))),
    "voices", "en_US-danny-low.onnx")
voice = None
voice_lock = threading.Lock()  # one sentence at a time


talk_back = True  # set from your settings


def speak(text, always=False):
    """Read text aloud as Danny, or as the Windows voice if that fails."""
    global voice
    if not (talk_back or always):
        return
    with voice_lock:
        try:
            trace(f"speak: {text[:40]!r}")
            if voice is None:
                trace("speak: loading voice")
                from piper import PiperVoice
                voice = PiperVoice.load(VOICE_FILE)
            sound = io.BytesIO()
            trace("speak: making sound")
            with wave.open(sound, "wb") as f:
                voice.synthesize_wav(text, f)
            trace("speak: playing")
            winsound.PlaySound(sound.getvalue(), winsound.SND_MEMORY)
            trace("speak: done")
            return
        except Exception as error:
            print("Danny voice failed:", error)
        speak_windows(text)


def speak_windows(text):
    """The Windows voice, in its own process so it can't take Hivise down."""
    trace(f"windows voice: {text[:40]!r}")
    subprocess.run(
        ["powershell", "-NoProfile", "-Command",
         "Add-Type -AssemblyName System.Speech; "
         "(New-Object System.Speech.Synthesis.SpeechSynthesizer)"
         ".Speak([Console]::In.ReadToEnd())"],
        input=text, text=True, capture_output=True,
        creationflags=0x08000000)


# ---- trace (to find out where a crash happens) ----
TRACE_FILE = os.path.join(os.path.dirname(SETTINGS_FILE), "trace.log")


def trace(text):
    try:
        with open(TRACE_FILE, "a", encoding="utf-8") as f:
            f.write(time.strftime("%H:%M:%S ") + text + "\n")
            f.flush()
            os.fsync(f.fileno())
    except OSError:
        pass


# ---- spelling ----
WORD_FILE = os.path.join(
    getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__))),
    "voices", "words.txt")
dictionary = None  # loaded the first time it's needed


def words():
    """Every English word we know, or an empty set if the list is missing."""
    global dictionary
    if dictionary is None:
        try:
            with open(WORD_FILE, encoding="utf-8") as f:
                dictionary = {w.strip().lower() for w in f if w.strip()}
        except OSError:
            dictionary = set()
    return dictionary


def spell_out(word):
    return "-".join(word.upper())


def close_words(word, known, count=3):
    """Real words that look like this one (kept quick on a big list)."""
    near = [w for w in known if w[:1] == word[:1]
            and abs(len(w) - len(word)) <= 2]
    return difflib.get_close_matches(word, near, n=count, cutoff=0.75)


def spelling_answer(text):
    """(what to show, what to say) for one or more words."""
    shown, said = [], []
    trace("spell: loading word list")
    known = words()
    trace(f"spell: {len(known)} words, checking")
    for word in re.findall(r"[a-z']+", text.lower()):
        letters = word.replace("'", "")
        line = f"{word}: {spell_out(word)}"
        if known and word not in known:
            close = close_words(word, known)
            if close:
                line += "   Not a word. Did you mean " + " or ".join(
                    f"{c} ({spell_out(c)})" for c in close) + "?"
        trace(f"spell: checked {word}")
        shown.append(line)
        said.append(", ".join(letters.upper()))
    return "\n".join(shown), ". ".join(said)


# ---- time and timers ----
def amount(number, unit):
    return f"{number} {unit}" + ("" if number == 1 else "s")


def length_text(total):
    minutes, seconds = divmod(total, 60)
    parts = [amount(minutes, "minute")] if minutes else []
    if seconds:
        parts.append(amount(seconds, "second"))
    return " ".join(parts)


def reply_phrases():
    """The time, plus "timer one minute thirty seconds" -> "timer:90"."""
    phrases = {"what time is it": "time:"}
    starts = ["timer", "timer for", "set timer", "set timer for",
              "set a timer for"]
    for minutes in list(range(0, 21)) + [25, 30, 45, 60]:
        for seconds in range(0, 60, 5):
            total = minutes * 60 + seconds
            if not total:
                continue
            parts = []
            if minutes:
                parts.append(number_words(minutes)
                             + (" minute" if minutes == 1 else " minutes"))
            if seconds:
                parts.append(number_words(seconds) + " seconds")
            for joined in {" ".join(parts), " and ".join(parts)}:
                for start in starts:
                    phrases[f"{start} {joined}"] = f"timer:{total}"
    return phrases


def alarm_phrases():
    """ "set an alarm for seven thirty a m" -> "alarm:7:30:am" """
    minutes = {0: ["", " o'clock"]}
    for m in range(5, 60, 5):
        said = number_words(m)
        minutes[m] = [" o " + said, " oh " + said] if m < 10 else [" " + said]
    phrases = {}
    for hour in range(1, 13):
        for minute, ways in minutes.items():
            for way in ways:
                for ampm, said in [("", ""), ("am", " a m"), ("pm", " p m")]:
                    at = number_words(hour) + way + said
                    code = f"alarm:{hour}:{minute:02d}:{ampm}"
                    for start in ("alarm", "alarm for", "set alarm",
                                  "set alarm for", "set an alarm for"):
                        phrases[f"{start} {at}"] = code
    for kind in ("alarm", "timer"):
        phrases["stop " + kind] = "silence:"
        phrases["cancel " + kind] = "cancel:" + kind
    return phrases


def next_time(hour, minute, ampm, now=None):
    """The next moment the clock shows that time."""
    now = now or datetime.datetime.now()
    hours = [hour % 12, hour % 12 + 12]  # morning, evening
    if ampm:
        hours = [hours[ampm == "pm"]]
    choices = []
    for h in hours:
        when = now.replace(hour=h, minute=minute, second=0, microsecond=0)
        if when <= now:
            when += datetime.timedelta(days=1)
        choices.append(when)
    return min(choices)


def clock(stamp):
    return time.strftime("%I:%M %p", time.localtime(stamp)).lstrip("0")


def countdown(seconds):
    hours, rest = divmod(max(0, int(seconds + 0.99)), 3600)
    minutes, seconds = divmod(rest, 60)
    if hours:
        return f"{hours}:{minutes:02d}:{seconds:02d}"
    return f"{minutes}:{seconds:02d}"


def make_alarm_tone():
    rate = 22050
    samples = []
    for i in range(int(rate * 1.0)):
        t = i / rate
        on = (t % 0.25) < 0.15  # four beeps a second
        samples.append(int(9000 * on * math.sin(2 * math.pi * 880 * t)))
    out = io.BytesIO()
    with wave.open(out, "wb") as f:
        f.setnchannels(1)
        f.setsampwidth(2)
        f.setframerate(rate)
        f.writeframes(struct.pack(f"<{len(samples)}h", *samples))
    return out.getvalue()


# ---- Steam and Epic games ----
NUMBERS = ("zero one two three four five six seven eight nine ten eleven "
           "twelve thirteen fourteen fifteen sixteen seventeen eighteen "
           "nineteen").split()
TENS = "twenty thirty forty fifty sixty seventy eighty ninety".split()
# Made-up words the recognizer can't know, spelled how they sound
SOUNDS_LIKE = {"fortnite": ["fort", "night"]}
EPIC_FOLDER = os.path.join(
    os.environ.get("PROGRAMDATA", r"C:\ProgramData"),
    "Epic", "EpicGamesLauncher", "Data", "Manifests")
ROMAN = {"ii": "two", "iii": "three", "iv": "four", "vi": "six"}
# Words too vague to open a game on their own
VAGUE = set("the of and a an to in on for game games edition definitive "
            "ultimate deluxe remastered online simulator world super "
            "legacy enhanced complete year tom clancy's".split())


def steam_games(folders=None):
    """Return {app id: name}. Also fills folders with install locations."""
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER,
                            r"Software\Valve\Steam") as key:
            steam = winreg.QueryValueEx(key, "SteamPath")[0]
    except (ImportError, OSError):
        return {}

    def read(path):
        try:
            with open(path, encoding="utf-8", errors="ignore") as f:
                return f.read()
        except OSError:
            return ""

    libraries = [steam]
    for path in re.findall(r'"path"\s+"(.*?)"', read(
            os.path.join(steam, "steamapps", "libraryfolders.vdf"))):
        libraries.append(path.replace("\\\\", "\\"))

    games = {}
    for library in libraries:
        for manifest in glob.glob(os.path.join(
                glob.escape(library), "steamapps", "appmanifest_*.acf")):
            text = read(manifest)
            app = re.search(r'"appid"\s+"(\d+)"', text)
            name = re.search(r'"name"\s+"(.*?)"', text)
            if app and name and not name.group(1).startswith(
                    ("Steamworks", "Proton", "Steam Linux")):
                games[app.group(1)] = name.group(1)
                where = re.search(r'"installdir"\s+"(.*?)"', text)
                if folders is not None and where and where.group(1):
                    folders[app.group(1)] = os.path.join(
                        library, "steamapps", "common", where.group(1))
    return games


def epic_games():
    """Return {app name: manifest} for installed Epic games."""
    games = {}
    for path in glob.glob(os.path.join(glob.escape(EPIC_FOLDER), "*.item")):
        try:
            with open(path, encoding="utf-8-sig") as f:
                item = json.load(f)
            app = item["AppName"]
            # Skip add-ons and tools such as Unreal Engine
            if (item.get("MainGameAppName", app) in (app, "")
                    and "games" in item.get("AppCategories", ["games"])):
                games[app] = item
        except (OSError, ValueError, KeyError):
            continue
    return games


def installed_games():
    """Return {"steam:123" or "epic:Name": game title}."""
    games = {"steam:" + app: name for app, name in steam_games().items()}
    titles = {tuple(spoken(name)) for name in games.values()}
    for app, item in epic_games().items():
        name = item.get("DisplayName", app)
        # Installed in both stores: keep the Steam copy
        if tuple(spoken(name)) not in titles:
            games["epic:" + app] = name
    return games


def launch(code):
    store, app = code.split(":", 1)
    if store == "steam":
        os.startfile("steam://rungameid/" + app)
        return True
    item = epic_games().get(app)
    if not item:
        return False
    full = "%3A".join([item.get("CatalogNamespace", ""),
                       item.get("CatalogItemId", ""), app])
    os.startfile(f"com.epicgames.launcher://apps/{full}"
                 "?action=launch&silent=true")
    return True


def steam_folders():
    folders = {}
    steam_games(folders)
    return folders


def number_words(n):
    if n < 20:
        return NUMBERS[n]
    if n < 100:
        return TENS[n // 10 - 2] + (" " + NUMBERS[n % 10] if n % 10 else "")
    return (number_words(n // 100) + " " + number_words(n % 100)
            if n < 10000 else str(n))


def spoken(name):
    """Turn a game title into the words you would say."""
    name = name.lower().replace("’", "'").replace("&", " and ")
    words = []
    for word in re.findall(r"[a-z']+|\d+", name):
        if word.isdigit():
            words += number_words(int(word)).split()
        elif word in SOUNDS_LIKE:
            words += SOUNDS_LIKE[word]
        else:
            words.append(ROMAN.get(word, word))
    return words


def game_phrases(games, known):
    """Return {"open siege": app id, ...}. known(word) says if it's hearable."""
    options = {}  # phrase -> set of app ids
    for app, name in games.items():
        words = spoken(name)
        choices = [words, spoken(re.split(r":| - ", name)[0])]
        choices += [[w] for w in words if len(w) > 3 and w not in VAGUE]
        choices += [words[i:i + 2] for i in range(len(words) - 1)
                    if not VAGUE & set(words[i:i + 2])]
        for choice in choices:
            if choice and all(known(w) for w in choice):
                options.setdefault("open " + " ".join(choice), set()).add(app)
    # Skip anything that could mean two different games
    return {phrase: apps.pop() for phrase, apps in options.items()
            if len(apps) == 1}


# ---- opening apps ----
# Names the recognizer may struggle with: app name -> other ways to say it
APP_NICKNAMES = {
    "spotify": ["spotify", "spot if i", "spot a fly"],
    "openrgb": ["r g b", "open r g b"],
    "robloxplayer": ["roblox", "row blocks"],
    "roblox": ["roblox", "row blocks"],
    "claude": ["claude"],
}


def start_apps():
    """Return {"app:<id>": name} for everything in the Start menu."""
    try:
        result = subprocess.run(
            ["powershell", "-NoProfile", "-Command",
             "[Console]::OutputEncoding = [Text.Encoding]::UTF8; "
             "Get-StartApps | ConvertTo-Json"],
            capture_output=True, encoding="utf-8", errors="ignore",
            creationflags=0x08000000, timeout=30)
        found = json.loads(result.stdout)
    except (OSError, ValueError, subprocess.SubprocessError):
        return {}
    if isinstance(found, dict):
        found = [found]
    skip = ("uninstall", "readme", "help", "documentation", "website")
    return {"app:" + item["AppID"]: item["Name"] for item in found
            if not any(word in item["Name"].lower() for word in skip)}


def open_phrases(apps, known):
    phrases = {}
    for code, name in apps.items():
        key = re.sub(r"[^a-z0-9]", "", name.lower())
        for say in [" ".join(spoken(name))] + APP_NICKNAMES.get(key, []):
            if say and all(known(word) for word in say.split()):
                phrases.setdefault("open " + say, code)
    return phrases


# ---- RGB lights (through OpenRGB) ----
COLORS = {
    "red": (255, 0, 0), "green": (0, 255, 0), "blue": (0, 0, 255),
    "purple": (140, 0, 255), "pink": (255, 20, 120), "orange": (255, 90, 0),
    "yellow": (255, 200, 0), "teal": (0, 255, 180),
    "white": (255, 255, 255), "off": (0, 0, 0),
}


def light_phrases():
    phrases = {"lights " + name: "lights:" + name for name in COLORS}
    phrases["lights on"] = "lights:white"
    phrases["lights flash"] = phrases["flash lights"] = "lights:flash"
    return phrases


def paint(device, color):
    # OpenRGB's color object, or a plain (r, g, b)
    values = ((color.red, color.green, color.blue)
              if hasattr(color, "red") else tuple(color))
    if values == (0, 0, 0):
        # "Direct" black fades back on once Hivise disconnects. The device's
        # own Off mode (or Static black) stays off.
        for mode in [m.name for m in getattr(device, "modes", [])
                     if str(getattr(m, "name", "")).lower() == "off"]:
            try:
                device.set_mode(mode)
                return
            except Exception:
                pass
        modes = ("static", "direct")
    # Motherboards often drop "direct" colors, so try "static" first there
    elif getattr(getattr(device, "type", None), "name", "") == "MOTHERBOARD":
        modes = ("static", "direct")
    else:
        modes = ("direct", "static")
    for mode in modes:
        try:
            device.set_mode(mode)
            break
        except Exception:
            continue  # this device doesn't have that mode
    device.set_color(color)


def lights(what):
    """Change every light. Returns a problem to show, or None."""
    try:
        from openrgb import OpenRGBClient
        from openrgb.utils import RGBColor
        client = OpenRGBClient(name="Hivise")
    except Exception:
        return "Open OpenRGB and start its SDK Server"
    try:
        devices = client.devices
        if not devices:
            return "OpenRGB found no lights"
        if what != "flash":
            for device in devices:
                paint(device, RGBColor(*COLORS[what]))
            time.sleep(0.6)  # let each device take it before we disconnect
            return None
        # Remember how things looked so the flash can put them back
        before = [(d, d.active_mode, list(d.colors)) for d in devices]
        for _ in range(3):
            for name in ("white", "off"):
                for device in devices:
                    paint(device, RGBColor(*COLORS[name]))
                time.sleep(0.25)
        for device, mode, colors in before:
            device.set_mode(mode)
            time.sleep(0.05)
            if colors:
                device.set_colors(colors)
        return None
    except Exception as error:
        return f"Lights error: {error}"
    finally:
        client.disconnect()


# ---- Spotify volume ----
def volume_phrases():
    """ "volume down thirty percent" and friends, in steps of five."""
    phrases = {}
    for percent in range(5, 101, 5):
        said = "one hundred" if percent == 100 else number_words(percent)
        for direction in ("up", "down"):
            code = f"volume:{direction}:{percent}"
            for by in ("", "by "):
                for end in ("", " percent"):
                    phrases[f"volume {direction} {by}{said}{end}"] = code
    return phrases


def spotify_volume(change):
    """Move only Spotify's mixer slider. change is "up" or "down:30"."""
    import comtypes
    from pycaw.pycaw import AudioUtilities

    comtypes.CoInitialize()
    direction, _, percent = change.partition(":")
    step = int(percent or 10) / 100
    if direction == "down":
        step = -step
    found = False
    for session in AudioUtilities.GetAllSessions():
        process = session.Process
        if process and process.name().lower() == "spotify.exe":
            volume = session.SimpleAudioVolume
            level = volume.GetMasterVolume() + step
            volume.SetMasterVolume(max(0.0, min(1.0, level)), None)
            found = True
    return found


# ---- stick keys ----
class StickyKeys:
    """Keeps keys held down after you let go of them."""
    # arrows, page/home/end, insert/delete, right ctrl and alt
    EXTENDED = set(range(0x21, 0x29)) | {0x2D, 0x2E, 0xA3, 0xA5}
    # not mouse buttons, Windows keys, media keys or "either side" duplicates
    SKIP = set(range(0, 8)) | {0x10, 0x11, 0x12, 0x5B, 0x5C} | set(
        range(0xA6, 0xB8))

    def __init__(self):
        self.lock = threading.Lock()
        self.held = set()
        self.cancel = None

    def is_down(self, key):
        return bool(ctypes.windll.user32.GetAsyncKeyState(key) & 0x8000)

    def send(self, key, down):
        user32 = ctypes.windll.user32
        flags = (1 if key in self.EXTENDED else 0) | (0 if down else 2)
        user32.keybd_event(key, user32.MapVirtualKeyW(key, 0), flags, 0)

    def stick(self):
        """Grab whatever is held now. Returns how many keys that was."""
        self.release()
        pressed = {k for k in range(256)
                   if k not in self.SKIP and self.is_down(k)}
        if pressed:
            self.cancel = threading.Event()
            threading.Thread(target=self.watch, daemon=True,
                             args=(pressed, self.cancel)).start()
        return len(pressed)

    def watch(self, waiting, cancel):
        pressed_at = {}
        while not cancel.is_set() and (waiting or pressed_at):
            with self.lock:
                if cancel.is_set():
                    break
                for key in list(waiting):
                    if not self.is_down(key):  # you let go: press it again
                        self.send(key, True)
                        waiting.discard(key)
                        self.held.add(key)
                        pressed_at[key] = time.time()
                for key, when in list(pressed_at.items()):
                    # Tapping a stuck key yourself releases it
                    if time.time() - when > 0.1 and not self.is_down(key):
                        del pressed_at[key]
                        self.held.discard(key)
            time.sleep(0.01)

    def release(self):
        with self.lock:
            if self.cancel:
                self.cancel.set()
            for key in self.held:
                self.send(key, False)
            self.held.clear()


sticky = StickyKeys()


# ---- routines ----
# New copies start with no routines. Each PC saves its own ones, made with
# "Edit routines" in the window.
ROUTINES = {}
# Apps whose program file isn't just their name
PROGRAMS = {
    "steam": ["steam.exe", "steamwebhelper.exe"],
    "roblox": ["robloxplayerbeta.exe"],
    "obs": ["obs64.exe"], "obsstudio": ["obs64.exe"],
    "opera": ["opera.exe"], "operagx": ["opera.exe"],
    "edge": ["msedge.exe"],
}


def keep_programs(names):
    programs = set()
    for name in names:
        key = name.lower().replace(" ", "").removesuffix(".exe")
        programs.update(PROGRAMS.get(key, [key + ".exe"]))
    return programs


# Never closed by any routine: Hivise, lights, graphics and parts of Windows
ALWAYS_KEEP = {
    "hivise.exe", "openrgb.exe", "radeonsoftware.exe",
    "textinputhost.exe", "shellexperiencehost.exe", "searchhost.exe",
    "startmenuexperiencehost.exe",
}


def should_close(path, window_class, keep, game_folders):
    program = os.path.basename(path).lower()
    if program == "explorer.exe":
        return window_class == "CabinetWClass"  # folder windows only
    if program in ALWAYS_KEEP or program in keep:
        return False
    return not any(path.lower().startswith(f + os.sep) for f in game_folders)


def close_other_windows(keep, keep_games):
    """Click the X on every other open window. Nothing is forced."""
    user32 = ctypes.windll.user32
    folders = []
    if keep_games:
        folders = list(steam_folders().values()) + [
            item.get("InstallLocation", "")
            for item in epic_games().values()]
    folders = [os.path.normpath(f).lower() for f in folders if f]
    programs = dict(running_processes())

    def check(hwnd, _):
        window = wintypes.HWND(hwnd)
        # Only real app windows: visible, with a title, not a popup of another
        if (not user32.IsWindowVisible(window)
                or not user32.GetWindowTextLengthW(window)
                or user32.GetWindow(window, 4)):
            return True
        pid = wintypes.DWORD()
        user32.GetWindowThreadProcessId(window, ctypes.byref(pid))
        name = ctypes.create_unicode_buffer(256)
        user32.GetClassNameW(window, name, 256)
        path = programs.get(pid.value)
        if (path and pid.value != os.getpid()
                and should_close(path, name.value, keep, folders)):
            user32.PostMessageW(window, 0x0010, 0, 0)  # same as clicking X
        return True

    callback = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
    user32.EnumWindows(callback(check), 0)


def routine_phrases(routines):
    phrases = {}
    for name, routine in routines.items():
        for say in routine["say"]:
            phrases[say] = "routine:" + name
            if say.startswith("lets "):  # the recognizer may add the '
                phrases["let's " + say[5:]] = "routine:" + name
    return phrases


def run_routine(routine):
    """Do everything in a routine. Returns the apps it couldn't find."""
    installed = {title.lower(): code[4:]
                 for code, title in start_apps().items()}
    if routine.get("close_others"):
        close_other_windows(keep_programs(routine.get("keep", [])),
                            routine.get("keep_games", False))
        time.sleep(3)  # let the browser finish closing before reopening
    for url in routine.get("websites", []):
        os.startfile(url)  # your default browser
        time.sleep(0.5)
    missing = []
    for app in routine.get("apps", []):
        if app.lower() in installed:
            os.startfile("shell:AppsFolder\\" + installed[app.lower()])
            time.sleep(0.5)
        else:
            missing.append(app)
    problems = []
    if routine.get("quit"):  # e.g. lghub.exe
        stuck = force_quit(routine["quit"])
        if stuck:
            problems.append("Couldn't quit " + ", ".join(stuck)
                            + " (run Hivise as administrator)")
    if routine.get("lights") in COLORS:  # only if the routine asks for it
        problem = lights(routine["lights"])
        if problem:
            problems.append(problem)
    return missing, problems


def force_quit(programs):
    """Stop background helpers at once, in the order given. Anything that
    gets restarted by another helper is stopped again."""
    names = [p.lower() for p in programs]
    refused = []  # ones Windows wouldn't let us stop
    for sweep in range(3):
        stopped = False
        for program in names:
            for pid, path in running_processes():
                if os.path.basename(path).lower() == program \
                        and pid != os.getpid():
                    done = subprocess.run(
                        ["taskkill", "/F", "/T", "/PID", str(pid)],
                        capture_output=True, creationflags=0x08000000)
                    if done.returncode == 0:
                        stopped = True
                    elif program not in refused:
                        refused.append(program)
        if not stopped:
            break
        time.sleep(1)  # then check nothing brought them back
    return [p for p in refused
            if any(os.path.basename(path).lower() == p
                   for _, path in running_processes())]


def routine_result(name, routine):
    if routine is None:
        return "That routine was deleted"
    missing, problems = run_routine(routine)
    if missing:
        return f"{name}: couldn't find {', '.join(missing)}"
    if problems:
        return f"{name}: {problems[0]}"
    return f"{name} started"


# ---- websites ----
# Built in for everyone. Add your own in the window by putting the address
# in the Keys box.
WEBSITES = {
    "youtube": "https://www.youtube.com",
    "you tube": "https://www.youtube.com",
    "twitch": "https://www.twitch.tv",
}


def website_code(text):
    """ "youtube.com" -> "web:https://youtube.com", else None."""
    address = text[4:] if text.lower().startswith("web:") else text
    if (not re.fullmatch(r"(https?://)?[\w-]+(\.[\w-]+)+([/?#:]\S*)?",
                         address, re.IGNORECASE)
            or address.lower().endswith(".exe")):
        return None
    if "://" not in address:
        address = "https://" + address
    return "web:" + address


# ---- closing apps and games ----
# program file -> ways to say it (unhearable spellings are skipped)
APPS = {
    "spotify.exe": ["spotify", "spot if i", "spot a fly"],
    "discord.exe": ["discord"],
    "steam": ["steam"],
    "epicgameslauncher.exe": ["epic", "epic games"],
    "taskmgr.exe": ["task manager"],
    "chrome.exe": ["chrome"],
    "msedge.exe": ["edge"],
    "openrgb.exe": ["r g b"],
    "robloxplayerbeta.exe": ["roblox", "row blocks"],
    "claude.exe": ["claude"],
}


def app_phrases(known):
    return {"close " + say: "close:" + program
            for program, names in APPS.items() for say in names
            if all(known(word) for word in say.split())}


def running_processes():
    """Return [(process id, full path of its program)]."""
    kernel32, psapi = ctypes.windll.kernel32, ctypes.windll.psapi
    kernel32.OpenProcess.restype = wintypes.HANDLE
    ids = (wintypes.DWORD * 4096)()
    used = wintypes.DWORD()
    psapi.EnumProcesses(ids, ctypes.sizeof(ids), ctypes.byref(used))
    found = []
    for pid in ids[:used.value // ctypes.sizeof(wintypes.DWORD)]:
        process = kernel32.OpenProcess(0x1000, False, pid)
        if not process:
            continue
        path = ctypes.create_unicode_buffer(520)
        size = wintypes.DWORD(520)
        if kernel32.QueryFullProcessImageNameW(
                wintypes.HANDLE(process), 0, path, ctypes.byref(size)):
            found.append((pid, path.value))
        kernel32.CloseHandle(wintypes.HANDLE(process))
    return found


def game_folder(code):
    store, app = code.split(":", 1)
    if store == "epic":
        folder = epic_games().get(app, {}).get("InstallLocation", "")
    else:
        folder = steam_folders().get(app, "")
    return os.path.normpath(folder).lower() if folder else ""


def close(code):
    """Close an app or game. Returns what to show in the window."""
    kind, target = code.split(":", 1)
    if kind == "closegame":
        folder = game_folder(target)
        if not folder:
            return "That game isn't installed"

        def matches(path):
            return path.lower().startswith(folder + os.sep)
    else:
        program = "steam.exe" if target == "steam" else target

        def matches(path):
            return os.path.basename(path).lower() == program

    def running():
        return [pid for pid, path in running_processes()
                if matches(path) and pid != os.getpid()]

    def taskkill(pid, *extra):
        subprocess.run(["taskkill", "/PID", str(pid), *extra],
                       capture_output=True, creationflags=0x08000000)

    if not running():
        return "It isn't running"
    if code == "close:steam":
        os.startfile("steam://exit")  # Steam's own way to quit
    else:
        for pid in running():
            taskkill(pid)  # ask nicely first
    for _ in range(10):
        time.sleep(0.5)
        if not running():
            return None
    for pid in running():
        taskkill(pid, "/F")  # then insist
    time.sleep(0.5)
    return "Windows blocked closing it" if running() else None


# Colours for the window
BG = "#0f1117"
CARD = "#181b24"
FIELD = "#222633"
TEXT = "#eef0f6"
MUTED = "#8b91a5"
ACCENT = "#6c5ce7"
ACCENT_HOVER = "#7d6ff0"
RED = "#e5484d"
RED_HOVER = "#ef5f63"
GREEN = "#3dd68c"
YELLOW = "#f5c451"
FONT = "Segoe UI"


def matches(search, *texts):
    """True if every word typed appears somewhere in the texts."""
    haystack = " ".join(texts).lower()
    return all(word in haystack for word in search.lower().split())


# ---- cheat sheet ----
# (group, what to say, what it does) for commands that are always there
BUILT_IN = [
    ("Games and apps", "open <name>", "Opens a game or app"),
    ("Games and apps", "close <game name>", "Closes a game"),
    ("Games and apps", "close spotify / discord / steam", "Closes it"),
    ("Games and apps", "close chrome / claude / task manager", "Closes it"),
    ("Music", "volume up thirty / volume down thirty",
     "Spotify only, in steps of five"),
    ("Web", "open youtube / open twitch", "Opens the website"),
    ("Web", "google  (wait for the knock)", "Searches what you say next"),
    ("Lights", "lights red / blue / green", "Changes color"),
    ("Lights", "lights purple / pink / teal", "Changes color"),
    ("Lights", "lights orange / yellow / white", "Changes color"),
    ("Lights", "lights off", "Turns them off"),
    ("Lights", "flash lights", "Flashes white"),
    ("Time", "what time is it", "Reads the time"),
    ("Time", "timer one minute thirty seconds", "Starts a timer"),
    ("Time", "set alarm for seven thirty a m", "Sets an alarm"),
    ("Time", "stop timer / stop alarm", "Quiets one that's ringing"),
    ("Time", "cancel timer / cancel alarm", "Removes all of that kind"),
    ("Computer", "lock computer", "Locks your PC"),
    ("Hivise", "spell  (wait for the knock)", "Spells the word you say"),
    ("Computer", "stick keys  (while holding them)", "Keeps keys held"),
    ("Computer", "release keys", "Lets stuck keys go"),
    ("Hivise", "just your wake name, then wait",
     "Knocks, then waits 5 seconds"),
    ("Hivise", "go to sleep / wake up", "Pauses and resumes commands"),
    ("Hivise", "what can i say", "Shows this list"),
]


def describe(code):
    """Plain words for what a saved command does."""
    if code.startswith("web:"):
        return "Opens " + code[4:].split("://")[-1].split("?")[0].rstrip("/")
    kinds = {"call:": "Calls ", "group:": "Calls group ",
             "close:": "Closes ", "app:": "Opens an app",
             "steam:": "Opens a Steam game", "epic:": "Opens an Epic game"}
    for start, words in kinds.items():
        if code.startswith(start):
            return words if words.startswith("Opens") else (
                words + code[len(start):])
    if code == ANSWER:
        return "Answers a Discord call"
    if code.startswith("volume:"):
        return "Spotify volume " + code[7:]
    return "Presses " + code


# What the "add a command" list offers: (id, name, hint for the value box)
KINDS = [
    ("key", "Press a key", "Key, like f8 or ctrl+shift+m"),
    ("web", "Open a website", "Address, like youtube.com"),
    ("call", "Call a friend", "Their Discord username"),
    ("group", "Call a group chat", "The group chat's name"),
    ("open", "Open a game or app", ""),
    ("close", "Close an app", "Program name, like obs64.exe"),
    ("volume", "Spotify volume", ""),
    ("answer", "Answer a Discord call", ""),
]
SAY_HINTS = {
    "key": "clip that", "web": "open my site", "call": "call lime",
    "group": "call the boys", "open": "open siege", "close": "close obs",
    "volume": "louder", "answer": "pick up",
}


def split_command(code):
    """A saved code -> (which kind it is, the part you filled in)."""
    if code == ANSWER:
        return "answer", ""
    if code.startswith(("steam:", "epic:", "app:")):
        return "open", code
    for kind in ("web", "call", "group", "close", "volume"):
        if code.startswith(kind + ":"):
            return kind, code[len(kind) + 1:]
    return "key", code


def make_command(kind, value):
    """The code to save, or ValueError with what's wrong."""
    value = value.strip()
    if kind == "answer":
        return ANSWER
    if not value:
        raise ValueError("Fill in what it should do.")
    if kind == "web":
        if value.startswith("web:"):
            value = value[4:]
        code = website_code(value)
        if not code:
            raise ValueError("That doesn't look like a website address.")
        return code
    if kind == "open":
        return value
    if kind in ("call", "group"):
        return kind + ":" + value.lower()
    if kind == "close":
        return "close:" + value.lower()
    if kind == "volume":
        return "volume:" + value.lower()
    keys = value.lower()
    try:
        keyboard.parse_hotkey(keys)
    except ValueError:
        raise ValueError(f"I don't know the key '{value}'.\n"
                         "Examples: f8, ctrl+shift+f9, play/pause media"
                         ) from None
    return keys


ICONS = {"web": "\U0001F310", "call": "\U0001F4DE", "group": "\U0001F465",
         "open": "\U0001F3AE", "close": "\u26D4", "volume": "\U0001F50A",
         "answer": "\U0001F4F2", "key": "\u2328\uFE0F"}
GROUP_ICONS = {
    "Your routines": "\u25B6\uFE0F", "Games and apps": "\U0001F3AE",
    "Music": "\U0001F3B5", "Web": "\U0001F310", "Lights": "\U0001F4A1",
    "Time": "\u23F0", "Computer": "\U0001F5A5\uFE0F",
    "Hivise": "\U0001F399\uFE0F", "Your commands": "\U0001F4AC",
}
WORD_ICONS = [("deafen", "\U0001F3A7"), ("mute", "\U0001F507"),
              ("record", "\u23FA\uFE0F"), ("clip", "\U0001F3AC"),
              ("camera", "\U0001F4F7"), ("share", "\U0001F4FA"),
              ("leave", "\U0001F44B")]


def command_card(say, code, app_names=None):
    """(icon, title, small print) for one of your commands."""
    kind, value = split_command(code)
    title = say.title()
    if kind in ("call", "group") and not say.startswith("call "):
        title = "Call " + title
    icon = ICONS[kind]
    if code in ("play/pause media", "next track", "previous track"):
        icon = "\U0001F3B5"
    elif kind == "key":
        icon = next((i for word, i in WORD_ICONS if word in say), icon)
    if kind == "open":
        name = (app_names or {}).get(code)
        detail = "Opens " + name if name else describe(code)
    elif kind == "key":
        detail = "Presses " + "+".join(p.title() for p in code.split("+"))
    else:
        detail = describe(code)
    return icon, title, f"Say \u201c{say}\u201d  \u00b7  {detail}"


def cheat_sheet(settings):
    rows = [("Your routines", " / ".join(r["say"]), "Runs " + name)
            for name, r in settings["routines"].items()]
    for say, code in settings["commands"].items():
        rows.append(("Your commands", say, describe(code)))
        if code.startswith(("call:", "group:")):
            who = say[5:] if say.startswith("call ") else say
            rows.append(("Your commands", "message " + who,
                         "Sends a message you speak"))
    return rows + BUILT_IN


# ---- background picture ----
# The Hivise picture, stored as text so there's no extra file to lose
DEFAULT_BACKGROUND = """
/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAQDAwQDAwQEBAQFBQQFBwsHBwYGBw4KCggLEA4RERAO
EA8SFBoWEhMYEw8QFh8XGBsbHR0dERYgIh8cIhocHRz/2wBDAQUFBQcGBw0HBw0cEhASHBwcHBwc
HBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBz/wAARCAPoA+gDASIA
AhEBAxEB/8QAHwAAAQUBAQEBAQEAAAAAAAAAAAECAwQFBgcICQoL/8QAtRAAAgEDAwIEAwUFBAQA
AAF9AQIDAAQRBRIhMUEGE1FhByJxFDKBkaEII0KxwRVS0fAkM2JyggkKFhcYGRolJicoKSo0NTY3
ODk6Q0RFRkdISUpTVFVWV1hZWmNkZWZnaGlqc3R1dnd4eXqDhIWGh4iJipKTlJWWl5iZmqKjpKWm
p6ipqrKztLW2t7i5usLDxMXGx8jJytLT1NXW19jZ2uHi4+Tl5ufo6erx8vP09fb3+Pn6/8QAHwEA
AwEBAQEBAQEBAQAAAAAAAAECAwQFBgcICQoL/8QAtREAAgECBAQDBAcFBAQAAQJ3AAECAxEEBSEx
BhJBUQdhcRMiMoEIFEKRobHBCSMzUvAVYnLRChYkNOEl8RcYGRomJygpKjU2Nzg5OkNERUZHSElK
U1RVVldYWVpjZGVmZ2hpanN0dXZ3eHl6goOEhYaHiImKkpOUlZaXmJmaoqOkpaanqKmqsrO0tba3
uLm6wsPExcbHyMnK0tPU1dbX2Nna4uPk5ebn6Onq8vP09fb3+Pn6/9oADAMBAAIRAxEAPwD4Aoo7
0tWAUUUUwClpKWgBKWikoAWjiiimIKKKKYgxRRS4oASlxiiimAYpe9GPzpcUxBRRRTQC0CgClppC
CloxSgVVhCUDrTsUAU7CuJS4pcUoWnYLjcUU7HajFOwrjcUYp2KAKLBcTHFGKdjmlxTsFxmKXFO2
0badhXG9qTFOxijFFh3GY9KXFLilxSsFxnSjrTsUYpWC4zFGOadijbRYdxmKMU7FGKVh3G0Yp2KM
UWC43FJin4xSUWAaaAKXFJ3pWGJijFOpcUWC4wiinYpCOaLANwKMU7FJilYYmAaMUuKMUrANxigA
UvNGKLAIRRS9qTFKwBRxRilxTsAlHQUtGKLAJRS0UWATpRS44oxRYBtGKWjFFh3EopcUYosFxtLR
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
AGQ99KAT9E6n8q+ZPE37TPi3VleLSzb6NbNx/oq7pce7tz+WK8f1TXr3Vrp7i9uprmdzlpJnLsfx
NfO4zOVvUqfKP+f/AA55lSNSq97I+tPEP7TfhnQw0Ph/TptUmXhZJf3EA+g+8f0rxDxt8ffGfjHf
BPqbWVi3H2Sw/dJj0JHzN+Jrykzk96iL5r57EZ0/+XMeXz3f3vb5WJp4GnF3auy692zkknk9T3NQ
NKW71BvpN2TXj1cZOo7ydzrUEiUyGk3VGTSFq5ZVWUokm6mlqZupN1ZuZSiP3U0mmk0mc1m5DSFz
SZpM0ZqHIqwpNJmkJpPek2OwuaM8UmaSpuA7tRmm0tFwFFLSCnqPyq4pvRCYDmpBgU3NArXYkevW
pVqJamStoGcieMVoW4+YVQjFaNqMsK9TCL3kclV6H1R+x0ufFWv/APYOX/0YK928bJ/xOrn/AHV/
lXh37HMf/FVeID/1Dl/9GCvePGyZ1i4/3V/lX0NLTF2/uo/H+MNMQ5ea/wDSTz66Tk1lypW3dJya
zZYxX0dKR85RnoZbx1CY60Gjpnk8dK6lM7I1Ch5We1SxwE1cWDNW4rXOOKUqthTrWRVhtsnpWtaW
JJGRVi0sssOK7Xwz4ZOoyCSQFbZD8x/vH0FebisZGnFybOKVSVWXJAh8MeFzqDiaZStqh5P9/wBh
WH8bvjPafDbTm0fRjG/iOWPAAwVskPRmH970H4mr3xp+MFl8LdIGm6Z5UniK4j/cxdVtU/56OPX0
Hfr0r4M1zW7rVb24vLueSe5nYvJLI2Wdj1JNeTBe1/2vEr3fsx7+b8vz9N/teH+HvaNVay0/P/gF
bVtUmv7ue5uJnlnmYu8jtlmYnJJPc1hzTE96fNKWPWqcjZrx8djJVZNtn6dRoqKSQyR6gZs05mqI
mvDqzudsUNNMNKTTTXJJmqE9aTvRmkrJlIKKDSVIxaKSigC7pI/4mNv/AL39K0/EQxHa/Vv6Vm6R
/wAhG3/3v6Vp+I/9Xa/Vv6V9bgV/wgYh/wB5f+2COfpc0lFfKAL0rV8PH/ibwf8AAv5GsnNavh7/
AJC0H/Av5GvUyWX/AAoUP8cfzQ1uafi05Nn9H/pXNda6PxYfns/91v5iubzXpcVyvm1b/t3/ANJi
N7i0UmaUV85cApRSdacKaAUU8U1aetbwKJEFeofDNc2F7/12X/0GvMEr1T4YLnT77/rsv/oNfacI
6Y6L8n+R6OWf7zH5/keg66n/ABQ2vn/p3P8AMV88S96+j9fj/wCKD18+lv8A1FfOMo616fE2tVHV
m/8AFj6fqyq9QtUzVC1fDVTx2RNTDUh6VGa4JkDDTaeaZXNIkSig0VmAUoNJSimiRRThTQKcK1iJ
kgqRKiFSpXXS3M5FqKtayHzp9ayojWtY8yJ9a+pyle+jir7H3x8JV/4s34O/64S/+jGrz39ooY8H
WX/X8P8A0A16T8JUz8G/B3obeT/0Y1edftGrjwXZH/p/X/0A19HgH/wpyX9+X5s+Fwq/4UF/i/U+
Tbj71VCKtz4yaqnkmufHx/eM/RqC0AD0q7arlhVVRV+0GGFc2HjeR6+GWp6L8PNMGo+ItItSuRPd
RRkexYZr728VAw6LfBeBwg+mcV8M/Cu6Sz8W6FM5wqXsJJ9twr7z8QWjXGlX8YGW2lh+BzW+evkn
hk9tfzR9jh7Q9k33/wAjwPVlJZq4+/j5NehapacniuQ1G0wTxXsYOorI+llE4q8Q7j61lyoQSTXS
3lvknisuW168V79GorGEokOlaxNpbFcF4GOSvp7isvXvh3pfiTfe6NPHaXb/ADPCR+7Y/Tqp+nFX
5LfFRKrxPuQsrDupwajEYSliFrucmIw1OvHkqK6PJdc8G6xorN9rsJRGP+WsY3of+BCuba2Jr6Tt
dauoeJAJV754JpLmHw5qeTfaPbtIerGIZ/MYNfOYnh5Sd4nz1fIU3elP7/8AP/gHzM1sfSomgI7V
9Ey+BvBV0SRbtCT/AHJ2X+eaqy/CvwpJyl1eJ9LhT/SvIqcOVen6nnTyPELaz+f/AAD59MJpnkn0
r37/AIVR4YB5vb0/9tl/wpf+FX+E4/vTXTfW4H9BWP8AqzXfb8f8jJ5JifL7zwDySexo8gjtX0Gn
w/8AB0PP2Yyf787t/KrUfh7wtaEGLRbUkdzGW/ma1hwnWlu1+Ilktbq1+P8AkfOIh3HA5PoOa0rT
wzq1/j7Npl5KD0Kwtj86+h0lsrUYtbCCIf7Ear/IUSalOy4UAD867qXB0d6k/wAP+HNFktvin+B4
rafDDxHdMN9kluvrPKF/QZNb1t8H5Ewb7VokHdYIyf1bFd/JcTv1dh7DioSjN1JJ9+a9Whwpgaes
05er/wArG0Mqox3u/n/kc7a/D3w1ZEGYz3bD/no+AfwWt22t9K00AWOlwQn+8sYB/Pk1OtsW4xUg
sm9K9mhl2Dw/8OCXyOqGFpw+GKRHJqFxIuN2BVNhLK3zMx+prbi01mHT9Ksx6Rk8iuv20IbGnIc6
lsx7VYSxLdua7Gy8LXV4yiC1lk9wvH5101h8NruTBuJI4F9B8zf4VyVszo0/ikQ4pbnmMelk9q07
LQprhtsUTyMeyrmvXB4R0Lw/B9p1SaKOJeTLeShF/LvXK678c/A3hqNodPkk1KZeNlnGEj/Fz/QG
vNqZzKa/dRbXfZfeclatCnuxml/Dy9uNpnCW6f7Ry35CuqXwNo2iwfatSnVYV5Ml1IIkr588SftL
+Ib3fHo8NtpUR6NGPMl/76bgfgK8i1zxfq3iG4afU9RuryU/xTyl/wCfSvExeb2/iVbeUf8AP/gs
8utj1tDU+vdY+OHgDwlG0NlO2ozKP9Xp8eEz7ucD8s15F4o/af1/UA8Wh2lrpMJ4EgHmzf8AfR4H
4CvAZLhnPWoDIa+dr53GL/dQ+b1f+X4HmVKs57s6HXPFeq+IbhrjVNRubyY/xTyFsfTPArFect3N
V91Gc4968bE5jWru85NmPKPLmm7s1sWHhjUdR2sIvIiP/LSf5R+A6n8q9E8E/DTS7/U4obtpLzb8
8mTsQKPYcn8TXbhMgzHGr2kYcsP5paL5dX8kYV8TSoRcpvY8iPSm55rtPipaW1h491q2tII4LaKR
VjijXaqjYOAK4onmvDxVN0asqbd7Nr7jWhUVWnGoluk/vFzRmmGjNcjkbWHbqTNNJ5oJqXIdhxNJ
mkzSZqbjsLmkJpM5ozU3AXNJmiilcYZpKKKLgLRSUUrgLQKKljjzyenpVwg5uyE3YRUzyelOJ2j3
pztt4HWovet5Wh7qJ3HU4U0U4GpQmSCpVqJeamWuiBnIsRitK1X5hWfEK1LQfMK9fBr3kcdZ6H1b
+xyv/FUeIP8AsHL/AOjBXvXjVP8AibXB9l/lXhf7HPPijX/+wcv/AKMFe+eNFzqtx9F/lXuN2xv/
AG6j8h4xXvc395f+knnlynJrOkj61tXEfJ4qhJFk17tOZ8lSnYzTHmlSAntVwRZPSrMdvnHFbOpY
2dWxSjts9q07WyLEcVZgs9xHFdZ4e0Br+UFgVgX7zevsK4cRi1Ti5NmPNKrJQjuyLw94ba/kDOCs
Cn5m9fYVU+Lvxc034T6L9isvKl8QzR/6PbdRAp/5aOP5Dv8ASrPxb+Kem/CXQ1hgEU2u3EZ+yWnU
Rj/no4/uj07mvgLxJ4kvde1O61DULmS5vLlzJJLIclif89O1edSp+3/2rE/B0Xf/AIH5n3PD/D/M
/aVV/wAH+v68meJPEV5rmo3N/fXElxd3DmSSWRsszHua5eafOadcT5JqhI+a4Mfj5VZNs/TcPh4w
ikkJI/vVdmoZ6iZs18/VqXO+MQJzUZNKWphNckpGqQGmk0pNNNYtliUdqKDUMoKSlopAJS0UUAX9
G/5Cdt9T/I1peJRiO0+rf0rN0X/kKW31P8jWp4n/ANXaf8C/pX2WB/5J3Ef41/7YNbM5yiig9K+O
EHWtPw+f+JrAfZv5Gsw1p6D/AMhSH6N/I16WT/7/AEP8cfzQ1uaHio5ktP8Adb+dc7W/4n/1lp/u
t/OsGu7id3zWt8v/AElDe4fhQKKUV4IhetLTRTq0Qxwp60wVItbwGiZO1er/AAuX/iXXx/6br/6D
XlMSl2VVBLE4AHU17T8NtMex02cSsDJJKGKj+HjpX3HCVKcsT7RLSKd36nqZVFvEJ9r/AJHca+Me
APEP/Xt/UV81y96+nPEsYX4f+If+vY/zFfMk3U128RO9Q6c3/ix9P1ZUeoWqd6rvXxFY8VkTUxul
SNUZrz5kMYabTjTTXNIkQ0UGiswClpKXrVIkWnCkHJpwrSImOFSpUYFSIOa7KW5nItR9q17AfOn1
rIjFa9hxIn1r6zJ43mjir7H6DfCRMfBfwYf+mEn/AKMavN/2j/8AkSrL/r/H/oBr0n4Rtu+C/g3/
AK4SD/yI1ebftIj/AIoqx/6/1/8AQDXuYD/kay/xz/NnwuFf/Cgv8R8k3HU1WFWpxyaqnilmH8Rn
6PQ2HJ1q7btgiqANTxPgiuClPlkerQlZnc+HbwwzxurYZSCCOxHSv0d8H61B4t8LaVrERDLdwL5g
9HAw6n8Qfzr8xNNuvLdSK+pf2dfi7b+GrptB1mbZo184ZJmPFtL03H/ZPQ+nBrvzTDSx+CUqSvOn
rbunul57P5H09GXtqFo7r+meseKdBOnXskRU+W3zRn1WuB1GwJ3cV9G65pcGsW3kyY/vRyLzjPQj
1Bry/VvCl3ZORLFui7SKPlP+FeXluZJxSm9T6DAY6FaCjN+9+Z5Bc6Ycn5eKy59PI7V6hd6LtzxW
Hc6Oc/dr6Wjjk+p6FkzzuWwzniqz2BGeK719GP8AdqrLpJH8Nd0Mau5nKBxRsiCeOKhezya7F9KP
92om0k/3a3WLRhKBxrWTdMVG9kR2/SuybScdqjbSSTjbWixiMZROOFkfT9KkFkfSurGkkfw08aUT
2pvGIxcTkxZt6U77Cxrrl0nH8NTJpIPBFQ8akZSgcZ9gfOcU4ac3pXfQeGbm5/1NrLJn+6hNa9r8
PtTmxut0iX1kYD9KwnmlOHxSSMnBLc8vXSiedtSLpB/u17RZ/DNTj7Rdc/3Yk/qa1JfCHh7Q4fO1
BoIUXkyXs4QfkSK4p59STtG7fkZScEeHW2ivKwVI2dvRRk10Nh4D1G6wfsxiU/xSnb+ldLrHxj+H
fhhSkWppdOv/ACz06Hd/49wP1rzPxB+1SiF00LQY1Haa9k3n/vlcD9ayqZliZLSPKv7zt+Ds/wAz
iq42jT3a/M9PsPhquR9ouGZv7kK/1NT3sng7waN+p31hauvaeQPJ/wB8jJ/SvlLxN8dvGPiIPHNr
E0Fu3/LG1xCuPT5eT+Jrzi41Wa4dneRmZupJyT+NeTXzGK0q1W/KOi+9/wCR5lXNV9hH17r/AO0l
4S0pWj0qzu9SkXoSBDF+vP6CvJvEn7S/irVN8envb6VAegtUy+P99sn8sV4c9yT3qs0pPevJq5xC
n/Cgvnq/x0+5HmVcdVn1t6G/rHijUtZnae/vbi6mPJeaQuf1rFkuWbkk1BvyKiY5NeTiczrVnecm
zibu7kzSlutRF8mn29vNdyBIInlY9kGa27Xwjdy4a4dIF7qPmb9OKnCZfjcxf+zU3Lz6fe9PxBQl
LZHP7s1ZtdOur0/uIHcf3gMKPx6V11toum2ABMXnSD+KT5v06Vce6JGFGAOg9K+pwXBUpLmx1W3l
HV/e9F9zG6dtzCtPCRwGvLgIP7sXP6mt6ygsNMH+jW6mT/noRlvzP9KhLM/3mJp6rmvqMFlGCwLT
w9JX7vV/e9vlYwqIvi7llPJx9K9I+E8Bn1W99Rb5/wDHq81gQkjjpXrHwbAGrajkf8u3/s1eniOZ
UJyfY8HNrLDT9DxX4wxmP4keIFPUTL/6AtcE1eifGz/kp/iL/rsn/oC152xr8MzH/eKnq/zPUy7X
C0v8MfyQ000nmlpprzWzvQuaTOaSiouMWkoopXAXNJRRSGLSUUUAFFFFABRRViKDgMw+grSlTlUl
aIm0hsUWcM3T0p8sgXgdf5USy7cgdf5VXrpqSjSXs4b9yEr6sdnNLSUtcyKHDpThTBUgrSJDHrU6
dqgWrCV00zKRZjrVs/vCsyIcitSz+8K9nBfEjhr7H1n+xuufFOv/APYOX/0YK+gfGEedVuPov8q8
F/Y1j/4qXxAf+ocv/owV9CeLI86rcf8AAf5V61Z2x3/bqPyfjFe5zf3l/wCknAzwcmqUkGSa3J4u
Saq+RntXpwqWPhIzsZaW2TV+1tNx6VbitNx6Vv6Poj3sygDEY+83pUVsSoK7ZceepLlirtjNF8Pv
fSjgiJfvN/Sk+KPxO0n4Q+H0wkc2szofsdln/wAiP6KP1PFWviV8SdI+EfhtZpFjn1SdSLKxzy5/
vt6IO579BX5++NfGWp+Ldau9V1W6e4vbltzu3QegA7AdAK46FB4lfWcRpTWy/mf+Xd/JdbfoHD/D
9rTqb/1/X9aReL/FuoeKdXu9U1S6e5vbly8kjnr7D0A6Adq424nJzzTrm43E81nSSE1y5hj3Ufkf
pmGw6pxSSCSTNVnbNDNmo2avn6tS56EY2GsajJpWNNNccpGyQ0mkJpaaaxbLQhpCeKU0lQ2MKKKK
kYUUUUAGM0UUUwL+jf8AIUtvqf5GtPxMcpaf8C/pWboiltTgwCcZJ9uDWl4mGEtf+Bf0r7HAp/6u
4h/31/7YUvhZzvailo96+OJErU8PjOqw/Rv5VmdeK1vDgzq0Xsrfyr1MlV8wof44/mhx3Rb8VDEt
p/uN/Ouf610fiwYls/8Acb+dc7XdxSrZtWXp/wCkxKmveEpaOlGa8FIkUUooFKKtDQ4VLGpdgqgl
mOAB1NRKrMwVQSxOAB1NdTpenJZR+bKV87HLE8IPQV7GVZdUx1XljpFbvt/wTSnBydizpGlrZL50
mDNjk9kH+e9en+ALpbu2u9o+SOQKCe/FeTzX5uG8tMiEf+PV6p8LY92n3p/6bL/Kv0zKq1Gmvq+G
Vopfe+57OWzSrxhHbX8jvPE0Z/4V/wCIj2+zH+Yr5fmGCa+qfFC/8W88R/8AXsf5ivliYcmvFz3W
RecfxY+n6spPUDCrDioGr4usjxGQt3phFPbimGvOmZsYaaetONNNc0iRpooJorIApwptOFUiRRTs
UlOFaxJY4VMlRipUPNdtHczkWYhzWvYDMifWsiHrW1YDMifWvr8lV6iOKvsfoD8JP+SL+DcdfIl/
9GNXnH7Ro/4oqyz/ANBAf+gGvRvhCpHwY8Hf9cZf/RjV51+0lx4Jsf8Ar/H/AKAa9jA/8jaX+Of5
yPhcM/8AhQX+I+SZ+pqm55q1cHk+tUXassxl+8Z+jUXoLup6vVfdSh68f2lmd9OVjWtp9proLDVD
CVw1cfHLjvV2C5II5r0cLjXTejPVw2JdN3R9W/CP9oi+8LQwaXrCNqWjJwil8TQD/YY9R/snj0xX
1t4V8Y+GfHFoJNE1S3uXIy1rIQky+xjPJ/DIr8sbXUjHjBresPFNxaOjxSsjqcqytgj6EVpjMuwe
YfvE/Zz7rZ+q/wAredz2HVo4lXk+WXdfqv8Ahj9K9X8H2N2zfunt5D3Tgfka5e5+G9wxzBcRSD0c
bTXyp4X/AGkPGugxpGmtyXUC8eTfKJ1/NuR+deqaN+2NIgVdW8NWU5xy9pO0RP4HIrz3lOZ4dfuJ
Ka9bf+lW/M6oV8VRVqU1Jev+f+Z6DdfD/VY84s949UYGsibwVqi9dPnx7Jmltf2ufBdwB9q0TVrd
v+mbxyD+YrTi/al+HTjLNq0fsbUH+TUl/a9P4qDfpr+TZqs0xcV79Nf182YEngvUv+gdc/8Afs1F
/wAINqrH5dNuT/2zNdK/7Ufw4A/4+NUP/bp/9lVKf9rD4dwglY9ZlP8As26j+b1pGvmvTDsTzat/
z7Rkj4e61JjGmTD64FTp8L9aflrWOMf7Uq1UvP2xfBsIP2bQdWmPbzHjQfzNctqX7aEIyLDwlCvo
bi8LfoqitFPN3/y7S9Wv/kjKWbVesUv69T0GH4T3px5txbJ9MtWjB8J7UEedeSsfSNAP51876t+2
L4suCws7LSLNexWBpCPxZq4LWP2lfiFqisjeJrqFD/DbqkX6qAf1qnDHv+JWjH8fyX6nPPNZdZfc
faq/DfR7JN8sEjKOrTybV/pWPqOveA/C+ftWr6Lasv8ACJVd/wAhk1+f+q+Pdb1h2e/1a9umbqZr
hm/ma5+XVJGJO85+tZONJfxq8pemn5t/kcU82fqfdOtftI+ANIVktZr7UXHQW8OxPzcj+VeZ69+1
vcDemjeHrWEfwyXcplb8hgV8rSXrMck1Xe5J71g8XhKXwQv6tv8AyX4HDUzOo9tD2PXv2i/Hes71
/tt7SI/8s7NFiH5gZ/WvNdT8TX+pyGW8u57iQnJeWQuf1NYDTZqIyZrmqZzUS5ab5V5afkcFTETn
8Url6W9d+rE/jVdrg+tVy9MLV5lXGznq2YORK0pNMLmn21tNeSCO3iklc/wxqWP6V0Vr4C1WcK1w
I7RD/wA9Dlv++R/WnhcHi8a7YeDl6f57FU6VSr8CbOXLZp8MEty4jhieSQ/wouTXolp4I0qxAe6e
S4cdpDtU/wDAR/jWms9vaR+VawJGg7Iu0V9RguCMVU97GTUF2Wr/AMvxZ1LL5L+LK34nB2ng7UZy
DPstk/2zlvyFbcHhbTbNQZi07/8ATQ4H5CtaW4kk/iwPQcVVI5r6rB8NZZgtVT55d5a/ht+BfsaU
Nlf1FEiQJ5cEaog7KMD8hULzSPwTx6Din7eKiK817HvLRaIzm2Rsp7U1U5yRVnFIU5peyvqc80MV
ckZFW4ouOaZHCc5q/DFngda2hRvucdRiwR8jNet/B61zqepN/wBOv/s1eeadot5qMipaW7yt7Dgf
U9q9j+Hvhybwybm8vLqPMkOyRRwka5zksa58znTp4WUL6tbHzOc1oKjKm3qz5w+Ny7Pih4jH/TZP
/Ra15w1egfGbU7PVviT4gu7C5iubWSVdk0LblbCAHB78ivPWOa/BswknXnbu/wAz28tTWFpJ/wAs
fyQmfSkNFJXmtnoIKKKKgAooooGFFFFABRRRQAUUVbgt9uGcc9h6VtQoSrS5Ykt2GwwY+Zx9BTpp
9mVX73r6UTz7flQ/N3PpVSuutUjRj7Kl82SlzasKWkpa88sUU4U3FOFUhMcKeKYOlPFaxIZIvWp0
qFamSuqmZSLUPUVr2Q+YVkw9a2bEfMK9nA/EjgxGx9f/ALGa/wDFSeIP+wev/owV9DeK486rcYH9
3+VfPv7GC/8AFS6//wBg9f8A0YK+jvE8X/E2uD/u/wAq78ZK2P8A+3UfmHFsObDX/v8A6HESwcmo
ltix6VrvDuJ4q5p2lPdyhVGB/E3oK6HXUY3Z+ewpSnJQirtlTSdHe+lCKMKPvN6VP8RfH2j/AAi8
Nfa7gLLfygrZ2WcNM/8Aeb0Udz+FT+PfHWi/Cbw2b69KyXMgItLMHD3D+p9FHc18AfEL4g6p441u
51XVbky3MxwAOEjXsijsoqMNh/rf7+vpSWy/mf8Al3fyWu36DkGQcnvTWvXyKfjfxzqnjHW7rVdW
umnvJ2yT2QdlUdlHYVw11cFyeaLq4JJrOklzUY/MHPTotj9Kw2GjTilFDZZearM9K7VCzV89Vq3Z
6cI2BjUZNBPFMJrjlI1SAmm0GkJrFstIM802g0hrNsoKKKKkYlFLRQAUUtJTAOlT2lpLezCKIZY8
knoo9TT7Gwlv5vLiHA5Zj0UV1kFvb6XatghI15d26sf89q+iyPIZ49+2re7Rju+9t0v1fQqMbiWl
nBpds3IAAzJI3Gf8+lc1quonUJhtGIo8hB3PuadqmqvqD7Vylup+VPX3PvWdXRnmdU60FgcCuWjH
8bfp17t6sJS6ISlpB1pa+VJCtjwyM6sn+438qx62vDH/ACFk/wCub/yr18iX/CjQ/wAcfzRcPiRb
8XcTWf8AuN/OucrpfGH+vsx/0zb+dc1XdxV/yNq3y/8ASYjqK02LigCjrSivASIAVIiNI6ooLMxw
AOpNM6V02mWCWUInkYGRl3Fj0UHsK9PLcvnjanLHSK1b7I0hDmdiTT9LSwjMspXzsfM3ZB6D/Gqt
3em5bYmRCDwP73uabeag10di5EIPA/ve5qBRX0lfE0owWGwmkF+P9f1obuStyx2LMA5FexfCof8A
EvvvTzV/lXj8A5FeyfCkf8S++/66r/KvcyL4m/I9DK1/tEfn+R6J4oT/AIt54kP/AE6n+Yr5Tn71
9YeKl/4tz4kx/wA+p/mK+T5hya5s61f9eRvm/wDFj6fqU5KgerD1XevjqyPEZCwqM1KwqJq82oZs
YaaacaaetcsiRpooPNFZMQU4U2nDFUiRRTxTacK2iSx4qZKhFTJXZR3M5FqEc1tacMyL9axoeorb
07/Wp9a+yyNfvEcGI2P0F+Ea4+C3gw/9MJf/AEY1eZ/tKj/iibL/ALCC/wDoBr1D4TjHwW8F/wDX
vIf/ACI1eXftKZ/4Quy/6/1/9ANepgP+RtL/ABz/ADkfC0H/AMKEf8R8h3B5NUmq5cfeNUnrmzN/
vGfodF6DCcU3JpTTM14U5HbGRIHNSrLiquaN3NZqrY6IzsaCXBHerCXRB61kCSpBJW0MU11OiNZo
3478qOtSjUT61z3nEd6X7QfWuuOZSjpc6I4qSOiGpsP4jSHVG7NXPfaDjrTftB9at5tPuP65Lubz
am396oX1Jv71YpnNRmc1jLNZ9zOWKb6mw98T/FVd7w+tZhmphmPrXLUzOT6mMq7Zee6J71Xe4Pc1
VMtML1xVMdJ9TF1Gyw05PeozKagL00vXHPEtmbkTNJmoy9RlqbmueVZshskL00tzTCaM1m6jYh+a
ltUD3UCkZVpFBB78ioBVuw/4+7f/AK6L/wChCt8OuepFPuB9E6ja2+hWu63t444mfaI41CgflXLX
d/NO3Xavotdp4xhI09CennD+RrhWSv6CwcYukrI+yxd4y5Y6IqyZJyTk1Cy1adeajKVvKNzzJRKz
LxioylWSlMZeKzdO5hKJWxTCuaslKTZTjSuYSRXC4qaNOmanhtJLg4RCffsK3LTRre3jM97KixJy
S7bUH1NW4wpLmmzjrTUFqZtjps98wS3iLn17D8a7fR/BlvaRm61SZfLjG5stsjUe7GuO1L4p6Zoq
GDRrZbydRgSN8sK/Tu36V5pr/i3V/Esu/Ub15YwflhHyxp9FHFfFZxxphsPenhnzPy2+/wDyueRV
jWru0fdX4nu+t/Gvw/4btzZ6FbLqNwvAZRst1P16t+H514x4q+IniDxe5XUr9za5ytrF8kK/8BHX
6nNcoXNNJr8zzDPMTjW+eVl2X9ajw+X0aL5rXl3e4rMTUZpTSV4kpXO9IO9JRRWbGFFFFIYUUUUA
FFFFABRQOTV23g8v5m+96eldGHw068uWPzE3YILXZhnHzdh6U24nxlUPPc0XF1wUQ/U1Urrr14UY
+xofNkJN6sKKKK8wsKUUlKBzTAUU4U0UtUhMeBTxTFpw61rEhkq1MlQKamQ10wZlIuw1s2P3xWJD
W3YfeFezgPjRwYnY+yv2LV/4qPxB/wBeC/8AowV9KeJIw2pz4/2f5V82fsXsP+Eh8Qf9g9f/AEYK
+ntStnu9YljQcnGT6cV1ZlLlx7f91H55xFTdXDKEVq5/oczBp73M4RRx3PoKXxt440T4V+GjqOoE
PM+VtbRTh7mT+ijue1aHjrxZovwu8MyapqTBnOVt7YHD3MmOg9B6nsK/PH4m/EjVfHev3OqanPuk
f5Y41PyQp2RR2A/WtcHh1i17atpSX/kz7Ly7v5LXbnybIXRneXxfl/X9dBPiR8RNU8d65c6rqtwZ
J5DhUXhIk7Io7AV5pdXO4nmlubwsTzWZNLk1pj8ep6R0S0S7H6FhMKqSshJZc1UdqV3zULGvnatV
tnqwhYRmqMmlLUwmuOUjZIQmmmlJpuaxbLSENJmg0lQ2UgoooqWMKKKKQBRRRTAKvabpsuoy7U+W
Nfvuei/4ml0vS5NRk4+SBT87/wBB712H+i6XZ84jgjH1JP8AUmvq+H+Hfrq+tYt8tGOva9vyXd/J
d1cIX1Y1Y7bS7M4xHAnJJ6k/1NcnqeqPqMvdIV+4n9T70mp6nLqU2T8sS/cj9Pc+9UKrP+IFil9U
wa5aMdO17fkuy+b7InK+iEoFHtS5xXyZAYzRRSihIAra8MD/AImq/wDXNqxgK6PwnZStdm7K4gVW
UE/xE+le3w9SlUzKgoq9pJ/JPVmtJXmhfF//AB8Wn/XNv51zldP4zA+02eP+ebf+hVzFdPFC/wCF
Wt6r/wBJQ63xsAKcBzQKWvCSMxD0P0rr7gf8Sk/9c1/pXJY4P0rr7hf+JST/ANM0/pX1XDy/d4j/
AA/ozoorSXoYIHNSoPWmKOamQVjSjqCLVuORXs3woXOn33/XVf5V45bqcivaPhOv/Evvv+uq/wAq
+yyaNk35HrZUr14/P8j0XxUuPhr4mP8A06n+Yr5KmHJr688WR/8AFs/E/H/Lqf8A0IV8izjk1wZr
q36/5GucL97H0/VlGTrVdxVlxzVd+9fI10eGyB6japWqJq8yojJkZppp5pjVyyJYhxRQaKyEJTqQ
daWqRLHD3pw602nCtYEsetTJUa1Ko6V3UdzKRah61taef3ifWsWHqK2tOH7xPrX2eRr95E4cRsfo
d8Jhn4LeCv8Ar3k/9GNXmH7Sq/8AFFWf/X+v/oJr0/4SDHwW8Ff9e8n/AKMavMv2lznwTZ/9fy/+
gmu7Af8AI3l/18n+cj4Ki/8Ab1/iPjq64YjtVFqvXX3jVF6wzP8AiM/QqD90iJphNPNRmvAqM7Is
CaaTQaYTXLJmykO3Ypd9Rk0mayci1IlL0m81EWpN1S6jK5iXfSF6i3UhaodRhzEhemGSmFqaTWUq
rJch5ekLmoyabmsZVGK48tSFqYTSZrJzFcdmkJpKTNQ5CuLmkJpKM1HMIXNKKbSimmA8Vc08f6Zb
f9dE/wDQhVMVd0//AI/bb/rqn/oQr0MGv3kfUD6l8cwhdHiOP+W4/ka83YV6n4+jxokXH/LcfyNe
YOMV+/ZW70Pmz7bEq8iqyioyKsMKjK16Fjz5RKxWmlfarQiL9BxRKsVrE0s8iJGvVnOBSlyxXNJ2
Ri4MqrCX6CrK28USNLcOqRpyzOcKPxrmdT8b29vuj0+Lzm6eY4wg+g6n9K43UNWvNTk33U7SY6Ke
FX6DoK+NzbjfA4K9PDfvJ+Xwr59flf1POr14R0jqzv8AUviBZ2CmLTYRcyDjzHyIx9B1P6Vw+ra/
qGtyb725aQD7qdEX6L0rLzmmk1+X5rxFjsyb9tP3f5Vov+D87nnv3ndjy2abmkpK8FyCwuaQ0UlZ
tgFFFLU3GFJRRSAKKKKBhRRRQAUoBJwByaACxAAyT0FX4LbyhluX/lXVhcJPESsturJcrCW9t5eG
bl/5VFcXOconToT60XFzuykZ+XufWqtdeJxMKUPYYfbq+5KV9WFFFFeUWFFFFABS0UUwFHNLSCnC
rQmOFOFNFOBrREsetSqcVCKkXrW0GZtFyI1r2UmCtYkbYrQtpwpGTXqYWpyyTOOvC6Ptb9iUmXxL
4iH/AFD1P/kQV9OfELxxo3w00a51vVnAZztht1I8y5cDhV/qegFfFX7LXxU0H4a3ni7WNcuNsUem
osMCH95cSeYMIg9T69hzXnnxV+L2rfEzxBPquoy7VOVgt0P7u3j7Iv8AU9zXqTw8cTifbVnamkvV
+S/VnzlXCe0fKlqn92i/r+tbfxR+K+rfELW59S1KfOcrDAh/dwJ2RR/Xua8nvLsyE81Hc3hkJ5rO
klyarG5hzrkhpFbJdD1sLg1SWgssvvVV3pHeoWavAq1bnqQhYVmqJjSk0wmuSU7myQmaTNGaafas
my0gNIelBNJUNlBSGiipGHeiiikAUCiigAFaOlaU+oSbmylup+ZvX2HvRpumteNvkysAPJ7t7Cuk
kuINPtgzYSJOFVe/sK+ryLI4V19bxvu0lrrpf/Jfn0LjHqyw0tvploC2I4YxgKvU+w9TXIalqUuo
zbn+WNfuIDwv/wBem3+oS6hNvk4UcKg6KKqUs+4gljv9nw/u0Y9Nr22v5dl+uxKd9FsFJS0CvlzM
KMUuMmlximkMSlFLiuk8O+Gzfbbu7Ui1HKJ0Mv8A9j/OvQy/La+YVlQw6u39yXd+X9LU0hBzfLEr
aHoD6iRPOCtoDx2Mn09veuj1TUYdGt1AVd+MRQrwMf0FS6xqsOjxAYDTsP3cQ4GPU+grg7q6lvJn
mmcvI3Un+X0r7bGYjDcOYd4PB+9XfxS7f10j8359MnGguWO4lzdzXs7TTuXkb8h7D0FQ4zSU4cV+
fznKpJzm7t9Wcm+rFFOFIKcKqKGB5B+ldndKRo5/65p/SuOxwfpXc3qY0U/9c0/pX1/DcL0sS/7v
6M6sOrxn6HMAc1PGuTTFHNWI16VFGnqKKLVuvIr2v4SpnTr7/rsv8q8bt16V7b8IY86Zfn/psv8A
Kvrstjy05P8ArdHs5VH9+vn+R6N4ujx8MPE//Xof/QhXx7OvWvsvxhHj4X+KD/06H/0IV8cXA5Ne
Xj/eTfn+iLzlfvY+hmuKrPVqQVWevlMQjwZED1E1StURryqhiyM00080w1xyJY0iiiismIBTqb3p
1UiWKKeopop61tAhj1qZKhFTx130FqZyLUQ5Fbmmr+8T61iQjkYre0wfvE+tfaZCv3kTzsS9D9Cv
hR/yRbwV/wBe8n/oxq8u/aVBPgmz/wCv9f8A0E16n8Jhn4LeC/8Ar3k/9GNXmP7Sq/8AFD2f/X+v
/oJrry//AJHEl/08n+cj4GnL/b16nxvdj5jVB+DWjeD5jWc/BqM0j+8Z+g0JaELVGxqRqibg183V
R2xY0mmmlzTSa4ps0TEzSE5oPem5rBs0TAk00mlJpprNsdxaaTRTTWbYXFzTTSUGspMLgTSZpKQm
smwuFGaSiobAM0lLSVNxBmiigUgFpRSUCriBIKuafxeW3/XVP5iqQq9pwze2o9ZU/wDQhXo4N/vI
jPrn4hgDQYj389f5GvKH71698Q7Zjo8ESkZacH8ADXmdzBaabatcXlxHGg/ikOF/+vX7rlleFLDc
03ZXZ9xWs3dmWsLP0HHrRceRZRGW5mSOMfxucCuZ1n4iQR7otKh3nGPOlGF/Bep/GuCv9SutSmM1
3O8z9tx4H0HQV4Oa8cYXDJwwq9pL/wAl+/r8vvPGxGYUqelP3n+B22q+PIYg0emxeY3TzZRhfwHU
/jXE3+p3WpS+ZdTvK3bceB9B0FVCaaTX5pmvEGNzJ/v5+7/KtF93X53Z41bE1Kz95/ICaSim5xXg
ykYC5pPaiis2xhmkoNFTcBaSlpKQAKKKKQC0lFFABRRRQAUqKXYKoyT2pURpGCqMsa1be3S3Qk43
Y5au7BYGeKl2it2TKSiMt7ZYFyfv9z6VWurrzMoh+TufWi7u/O+ROIx/49VSunGYyEY/V8NpFbvv
/X4+gox6sKKKK8ksKKKUUgEooopgFKKKO9MBetKKbS5poQ7NOzTM04VaYmh4PNSA1F0pwNaxZDRO
rVMkhFVQaerVvCdjOUbmjHcFaV7kkdao+ZSGSun6y7WuZeyV7lhpc96gZ6YXqMvWEqtzSMLDi1Rs
aQmmk1zykapAWpCaSkJrNsqwGkzRmkqLlJCUUtJSGFFAopAFFFFABV7T9PNwRJJkQg/i1JZWXnHz
JOI+w/vf/WrUluo7WPJ+iqO9e/leXQa+s4rSC1s+vr5fn+bSLU11HZQBmwFAwqDv7Cucu7yS8l3y
HpwFHRRTZ7h7iQvIeew7AVDU5tnNTGv2UNKa6d/N/ougOVxaSilrxCQpQKBThVJDsIBTsd6UCu58
K+ES3l3+oxfJ96KBx970Zh6eg7/SvXyrKq+Y11QoLXq+iXd/1qa0qUqsuWJR8P8AhUzql5foRCfm
jhPV/c+g/nW3retxaPCFAV7ph8kXYD1PoKteKPEEWkxmNCJL5xlUPRB/eb+g715lPNJcSvLK7PI5
yzN1Jr7XMMww3DtB4DL9ar+KXb/g9lsuuu/bVnHDr2dPfqLcXEt1M80zl5XOWY96hzSmkxX5xOcp
ycpO7Z57dwp1JSikgFFPApop4FaxRSF/hP0rv9QT/iSN/wBc0/pXBY4P0r0HUuNFP+4n9K+34Xj+
5xX+H9JHbhF7tT0/zOVVasxrzUairMS9KVCnqKCLtqmSK9z+EEf/ABK78f8ATdf/AEGvFbOPJFe5
/CJCNLv/APrsv/oNfVYaHLh5P0/NHuZXH96meheNUx8LfFPH/Lof/QhXxjcDk19reN1x8KfFR/6d
f/Zlr4ruR8xrw8RrCXq/yROcr96vQzZRVR+9XJRVNxXy2J3PAkQGojUzVE1eTUMWRmmmnHrTTXHI
gZRRRWTEIOtPpoGeadTRDHCnLTactbwJZKtTIKhUVOld9DcykXIOSK3dMH7xPrWHCOlb+ljMi19x
kEb1InnYl6H6F/CVf+LL+C/+veT/ANGNXmf7Sq/8URZ/9f6/+gGvT/hMMfBjwYP+nd//AENq8z/a
TGfBVn/1/L/6Ca0y5/8ACzL/AK+T/Nn55CX/AAoL1PjW8X5jWZIOtbN6uWNZMq1tmsP3jP0GhLQq
NUTdanZahI7V8xWid0WRmmHmnkU0jniuCaNkxlJTsUhrnki0xhpDSnrSYrFodxuKQjFOIpMVm0Fx
hpDxTzTSKykh3Gnmkp2KTGazaHcb2op23FJioaC4lJTsUlTYYmKKWilYAoooAqkA5at2Mqx3luzN
tRZFJJ7DIqnS55ropVHCSkhJntnj741Lql/ImjQ74YxsjuJxwR6qnv7/AJV5Hqer3urT+feXMk8n
YueF+g6D8KoFs0ma9LG5zicWuWpL3ey2+7/M6sRi6uIf7x6dugpNNJpKK8iU7nMFJQaSsmwCig0V
DYxKWjNJUgBooooAKKKKACiiigAooooAKfFE0zhEGSadBA9w4RB9T2Fa8cEdnETkADlmPevTy/Lp
Yp88tILd/wCX9aGc58ui3GwQJaxkkjplnNZ93eGc7V4jH60l3dm4bAyIx0Hr7mq1bY7Hxcfq+GVo
L8f6/EIQ6y3A0UUV4xoFFFFIAooo60AFFFHSmAUUUdaYC0tJRTAWnD9ab1FKDVITHilzTKWrTJH5
pwNR5pc5qkxWJd1IWqPNJVcwrDy1NzSE001DkOw8mmGjNJmpbKDNITSUVNx2ClpKKQxaSijtQAUU
dqWgBKtW1tvw7j5ew9abBCCQzDjsPWrMs4hX1Y9BXo4TDwX72tsgJpbhYFyeT2X1rLllaZy7nJ/l
SO7SMWY5JptTjMdPEvl2iugBQKWiuEApcUAU4DNVFDACngUKua9g8A/D5bMRapq8QNzw0Fs44i9G
cf3vQdu/NezlWVVswq+zpL1fRI2oUJ1pcsTP8G+APJij1PVosyEBoLZx930dx/Ifias+L/E8ei7r
eHbJqDjODyI8929/QVs+OfG8Xh9XsrMrLqrjknkQZ7t6t6D8TXiU87zyvLK7PI5LMzHJYnua+wx+
aUMkw7wGXfG/il1/4f8AL1O+tUhho+ypb9X/AF/SGzzSXEryyuzyOcszHJJqLNKTmmmvzyc3Jts8
thmikxThUAGKcKQU4CrSGKBTwKQVv6FoLX7LPcArag8DoZPYe3vXo4DBVcZVVGirt/h5vyNKdOU5
csRdA0FtRYTTgraD8DIfQe3vXQa3fQrE1nGAzcBsdEA7fWmarrAtU+y2mFdRtLKOIx6D3/lWAua+
7vQyyg8Hhvek/jl+i/rT1O9uNKPs4bvdkqLVyFeRVeNCSK0LeEkgVlhKTlIIRuzRsIskV7l8KY9u
mXvHBmX/ANBrzXwl4Yn1qbODHaofnlx+g96918MWUFtbvb2wVY4WClV7H396+mq2pYdw6s+ly2g4
2mzc8djHwo8UD/p1H/oS18U3Q5avt34gRbfhN4oP/TsP/Q1r4kuxgmvmp60pf4n+SOLOV+9XoZMw
qnIKuzCqclfL4rc+cmiu1RN1qZqiNeRUMWRmmGnmmGuORIw0UporFkhS0g6UoNUiB1PWmCnrW0CW
Sr1qdO1QL1qxGK9ChuYyLkI5FdFpS5kT61z8A5FdJpI+dK++4ej+8R5mLfun6E/Ccf8AFmfBn/Xu
/wD6G1eaftHrnwVa+18v/oJr0/4SJu+DPg32t3/9DavPf2hrff4G3f8APO8jP5gissuklnT/AOvk
v/SmfnUpcuPj6o+ML1PmNZEq1v38fzGsaZOa9XN6VqjP0DDy0M91qBlxVyRarstfJV4HfGRXIqNh
U7LUZFefOJsmRkU0ipCKaVrmlE0TIyKTbUm2nbM1Ps7hzEJWmkVY8o+lNMZFKVCVth86IMZppFSl
aaVrmlAdyMikxT8UmKwcSrjaQ06kxWbiMbik606ipcR3G4o60tFKw7iUCjFFFgFpKKKADNFFHvSb
ATtSGlpKhjEoooqWMDRR1opAJRS0UgEooopAFFLSUwCiloosAlTW9u9y+1B9SegqSzspLx8DhB95
vT/69bLLBp8HPyoPzY/417eWZQ8Qvb13y0l17+n+ZjUq8vurcaqQ2MB52qOpPVjWPd3bXT5PCD7q
026unuZMtwo6L2FQUsyzNVl7DDrlpr8f+B5ff5OnTtrLcKWkorxTUKWkopAFFFFIAooooAWikpQM
00rgGKKCRSU9gClFJS0IBRRSUCqQh2aWm+9LTQh30ozSUVVwFzQTik6UhNFwCikzSVNx2FzSUUUD
CiijtSAKKKKQBxRRS4pgFSRoM5b8qao9aeXAHvW1OKXvSAleYIPU+lVWJYknkmgnPXrSZorV5VNO
gBS0d6KxQBS0UtWkMUDNSIhYhQCSeABSIhdgqglicAAZJNemeEPDCaUyXt4ga+6oh5EP/wBl/Kve
yXJa+aVvZ0lot30S/wA+y6+l2bUKEq0uWJpeBfAi6d5WpanGGvfvQwMMiH/ab/a/l9av+NvHa6Cj
2Fg4fVGHzv1FuD/N/bt1NZXivx6dMR7HTnBvjxJMORD7D1b+X1ryuSVnZmYlmYkkk5JPqa+pzTNM
PlNF5dl26+KXn117/lsvL0K1eGHh7Ghv1f8AXUWaZ5pHkkdnkclmZjksT1JPrUJNBOaSvgJzcnc8
oDSUuKKyAKXrSU7FNIYoFKKBXR6B4eN3tubtSLfqkZ6yf/W/nXpZfl9bHVlRoK7f3Jd35GlOnKpL
liN0DQDfEXNyCLYfdXvIf8P51s6rq4hBtbQgMBtZ16IPQe/8qj1fWAhNraEDHyu69B/sisNRX2cq
lHLKTweDd5P4p9/Jf1p66nY5RpL2dPfqxyCrMa5NRItXIYya5MPTcmTCJPbx5xXb+DvCUuu3QZsx
2UZ/eS46/wCyPf8AlTfBPgqbxBMJpd0Wnxn55B1c/wB1ff37V6BrGr2+jwLpmlBYzGNpZOkY9B6t
719fl2EloktfyPcwOCulVqbfmXtQ1S20eBdN01UR4xtJXpH/AItXVfDhSdPvGYksZxknqeK8os1L
Nk8k9zXsPw5hxptx7zf0ruzKnGjhnFb6HvUtWjrPiLHj4Q+KDj/l2H/oa18NXg5avvD4lx7fg94o
OP8Al2X/ANDWvhG9HzNXx9N81Cb/ALz/ACR4Wb61PkY83WqclXJutU36V83itz56ZXaoTUzVEa8e
oYMjNMNPamGuORA00UGisWSA6UtJSjmqRA4U9aYOaetbQJZKvNWI81AtWI69HD7mMy/bjkV0elf6
xPrXOQHkV0elH50NfoHDz/eRPKxfwn6GfBRvP+C3hU/880lQ/hI1cl8drfzvAOpcf6uSJ/ybH9a6
P9nuYT/BfTUByYLq4jPt8+f61U+K9p9s8Ha5DjJNuzD6qQf6VwUZeyzqd+lV/wDpR+b42Xs8ZGXm
j4V1KPDtWFMnJrqdSjyxOOtc/cR8mvrs4o++2fd4WfuoyZVquwq9KtVmXrXxeIp6nqQkVWFR7asM
tRlcV5k4GyZDik2+1SkUbax5LsvmIwme1aujaHd61eJaWUDSzNzgcBR6k9hVWGLPavofwR4Yj8P+
HoGdAtxcIJ53PbIyBn0A/rXu5VlarPnnsjzswx31andat7HJaf8ABeNoA19qhEhH3beMED8W61l6
38IZYQzabfrOwGRFOoQn2DDj86v618VL555ItIWKG1Q4WWRNzye/PAFWPCvxAl1bUobDVEiEk52x
zxjaC3YMPf1FfQvCYKb9lJbnme0zCEfat/LT+vxueOXdhNZzy29xC8U8R2ujjBU1TdMGveviv4Xj
n0ddXRAt1aEJKQOXjJxz9D/OvDZVXPVfzr5PNsp+rS93VPY9rA4xYmnzr5lMrTStWCqj+JfzFMIX
+8PzFfOzoNHoKRAVpMVMQPUfmKaceo/MVzyplJkWKTFSHHqPzoOPUfnWTgVcjIpMYp5wO4/Ok4qO
UY3FHSncetJxU8oDaSnfjSHFJoYmTRRxR1qGhiUUUGk0MSkpaKgBKKWiiwCUcUUYpWGGaBSkUnSi
wBmijilFOwhKu2GnPevnlYV+839B71NpelNfN5j5WBTye7ew/wAa2r26h0yFVCjOMJGv+elfS5Tk
kZ0/ruOfLSX/AJN/wPxeyOarXs/Z09WRzSwabbgY2qOFQdSf896526upLqTfIfoB0ApLi4kuZTJI
2WP5AegqHmuTNs3ljH7OmuWnHZf5/ouhdKlyavcKSlpK8Nm4UCiipAKKKKACiiigAoop6rnk04xc
nZAIq557UE9qVmzwOlMqm0tEIKKKKgYUtJS1QBRRRTAWlptLTELnj3oopKYhaaTzTqTGaBoSjmlx
RilYBKKMUYxRYYUUUUrAHfmiiigApRRRVIBc4pOTRRQ22AUUGilYApcUClFNIYU9EZ2VUUszHAAG
STSIrOyqqlmY4AAySa7rQNDXTVE0oDXjD6iP2Hv717mSZLWzStyU9Ird9v8AN9l+hrSpOo7IseF/
DyabtublQ16fujqIvp/te/ajxL4sFqr2dg+bj7sky9I/Zff37Vma74kKB7Oyfn7sky9vZf8AGuTz
xX1ea57Qy3D/ANl5Tpb4pdb9bPv3fTZeXXUxCpR9lS+bBmzzmm9aCaSvz+UrnABoooqQCgClxmlF
CQwApaWuq8OeHRJsvL1P3fWOFv4v9pvb2r0suy2tj6yo0V6vol3ZrSpSqS5YkWgeHTOUu7tMQ9Y4
z/H7n2/nV/WNc37ra1fjo8q/yH+NN13XftBa2tG/d9HlH8XsPb3rBUYr62riKOX0ngsA7/zT6t+X
l/XdvrnKNNezpfN9xyip0WmIKtRx5rioU3JmUYkkUe6u68EeCZvEEy3E4aPTUbDP3kP91f6ntTvA
Pgd/EMwursNHpkbct0MxH8K+3qa77xH4jhtIhpWk7Y4418tpI+Ag/ur/AFNfWZZlzm07Ht4LBJxV
att0Xf8A4A7XfEMOnwDStJCxrENjPH0Qf3V9/U1ykKlj71Ai5rQt4skYr7KlSjRhaJ7MLzd2aWnw
5Ir2b4fQY0o/7Ux/pXlmmW33eK9q8D2uzSrUY++xb9a+fzqqvZW8zthGzNb4tn7P8HPEZP8AFFGv
5uK+DL77zeua+7fj3J9k+DupLnBmnt4/r82f6V8JX5yzV8phtcJJ95P8kfOZo7zMabrVOSrc3U1U
evnMVufPzK7VE1SvULV49QwYxqYacaYa5JkCHrRSUVixC/SlFIKdTRDFFPFMFPFbwJZMtWI+oqut
WEr0KD1MJl23610OmNhhXPQda3LBsMK+4yGpyVEzzcUro+7/ANl29+0fDXWLTdk22olsegeNT/Su
t8WWouLOeFhlZkZD+IxXlf7IWpCRvFmlk/6yCG5Uf7pKn+Yr2XxNDtgzjkGsM1i6OcVV3af3pP8A
M/NM7hy1L/1ufBOtWLQTyxMMNGxQ/gcVyt1HtJFevfE3SfsHibUFC4SVvOX6Nz/PNeW3sWGPFfe4
tLEUI1l1SPqctxHtKcZdzn5U9qquvtWnNHVGRK+NxVGzPfpyKTLUbCrLrioWXNePUpnVGRERSAU8
rzSisFDUu5atMKQT0FfVmp239p+GLuO05knsiIsdyU4r5Pjbaa93+FfjiC8sYdEvZljvYBtt2c4E
ydlz/eH6ivqssqr2fIt0eBnNKbjGrBX5TxR4mQlSCCOCD2Nafhywmvtb063gBM0k6bcdsEEn8AK9
51/4XaL4gunu3We0uZDmRrcgBz6lSMZqzoHgjSPCQkls43kumXa1xOwZgvcDsorthSpxnz3+RhPO
aTpaJ83Yn124treCWS5eJLUffaXGzk981yg1HwpnMl5o347P8K4n4reN4dWkXR9PlElpC++eVfuy
OOig9wPX1+leWO/sK48ZnEMM/ZqPNYMFk7q0lUqScW+h9Bzav4P5/wBK0b8k/wAKoyar4QIP+kaN
/wB8p/hXgTHPpTSa8mXE7X/LpHoxySC/5eM9wl1PwmTxNpH/AHwv+FUpr7wq3SbSf++V/wAK8aJp
hPNQ+LGv+XETeOURX/Lxnrkt74XPSXS/++V/wqk9z4aGf3mmfgo/wrzDNNJzWb4wl/0Dw+41jlaX
22ejT3Hh5vutp3/fI/wqq0+g+un/APfIrgSaQ1jPi6T/AOYeH3GscvS+2zt3k0Q9DY/kKiMmjHp9
i/IVxZpK5pcTuX/LiH3GqwS/nZ2DPo/rZ/kKiZtKzwbT8hXJ0Vzy4ib/AOXEPuLWEt9pnVFtLx1t
PyFRn+zPW1/SuYpKyln1/wDlzH7ilhf7zOmP9m+tr+lNI03/AKdv0rm6THNZvPP+nMfuKWH/ALzO
k/4lw7236UoOm9za/pXNGgGms+t/y5j9w/q/95nT50z1tf0pwOl8ZNp+lctSdatcRNf8uIfcL6tf
7TOuDaT/ANOn6UBtJ9bT9K5GitVxQ1/zDw+4l4T+8zsAdI9bP9Kfu0jH/Ll+QrjKK0XFb/6BofcL
6l/fZ2R/sj/py/Smk6T62f6Vx9FP/Wz/AKhofcH1P++zrLzV7aygC25jkfGFVD8q/X/CuXmmeeRp
JGLO3Umo6SvHzXOsRmUl7TSK2itkb0aEaW24Gij3orxmzcKPpQaSpAKWiigBKWkopAFLSVMkePma
rhBzdkJuwix8ZNNZ88DpRJJv4HSmVU5JLlgHqFFFFZDClo6UUwCij6UUwCijNFMAp1JS5qkhBilx
RUsMLTHjhR1NaQpub5Y7iGxQtK2FH1PpVj7A399fyq0NlvH6IP1qmdRfJ2qu3tmvTlh8Nh4pV3eT
Iu3sP/s5v+ei/lS/2Y3/AD1X8jUf9pyf3E/Kj+05f7qflSUsv6p/iP3iT+zG/wCei/kaQ6a3/PVf
yNM/tOX+6n5Un9oy/wB1PyqubLez/EaT6j/7Ob/nov5Uf2a//PRfypv9pS/3U/KlGpS/3E/I0r5d
2f4lC/2a/wDz0X8jQdMk/vr+tH9pyf3E/Wj+05f7ifrTvlvn+JSsKNMl/vp+tKNKlP8AGn60n9qS
/wBxP1pw1eYfwR/kaqKyzrf8SvdFGjzH+OP9ad/Yk56PH+ZoGszD/lnH+Rpw1ycD/VxfrW8Vk/Xm
/EpcgDQLg/8ALSL8zTh4duT/AMtIfzNKNenX/llF+tPHiG4H/LGH9a6IQyL7Tl+I0qYDw1dH/lpD
+Z/wqRPC923/AC1g/M/4UL4luB/yxh/WnDxTcqf9RB+tdMYcOp3bl+P+Ra9j1NbS9FTTMSuQ9yf4
h0Qe3+NUtY8RF1a1tGwnR5R39h7e9UL3xBc30BhKxxq33imckelZOMVWYZ7So0Fg8q92FtXs3+vq
/lsVKqkuWnsLmkPrS0V8k3c5xKSnYoxSsIbS4paXFFhiClFGK7Hw94c8gLe3ygOBuSJ+i/7Tf4V6
mWZXWzCt7KkvV9Eu7/rU2o0ZVZcsSHQfDn3bu9T/AGkib/0Jv8KXWdcNzutrZz5J4eQdX9h7fzpu
ua59tZre2Yi2/ifvJ/8AW/nWIBivpMTjKODpPA5f8P2pdZP/AC/pab9FSpGC9nS26vuSAVKozTEG
anjTkYrzaMHJmMUSRpk16F4A8CSeIZVvLwNHpcZ7cGc/3V9vU0vw9+HsniJ1v75Wj0lDwOhuCOw/
2fU/gK7XxL4ljiQ6VpJWO3jHlvJFwMD+Ffb3r6/Kcsc2pSR7eBwUbe3r/D0Xf/gEviTxLHBF/ZWk
7IoIl8tniGAB/dX/ABrkEXsKjQZx7VbiTP1r7ehSjSjyxPWu6krskiXJxitixg3EcVSghywFdFpt
tkjinWqWR3UoWRtaZa4AOK9s8JWuy1sYsfdUZry7R7TfJEuOCRXtnhS13eUccKtfGZ3X9yx1P3Vc
4f8Aaiuvsvw1022HW51BePZUJ/rXxFeHlq+vv2vL8R23hXTAeQk10w+pCj+Rr4+vGyTXk0fdwEH3
u/xZ8hj5c0rmXN3qnJVubvVR6+axT1PGmV3NRGpGPWomryKhgxhphp5phrkmQxtFBorFiFFKKSlF
UiBw9aeKYKcK2iSyVasIarKeanSu2izKRfgbpWxZNhhWHCea1bRsEV9VlVXlmjz68bo+m/2VtaGn
/EyytnfCalbTWh9zjcv6rX1h4sg220oxypr4D+GmvHw74q0XVAxH2O7ilJH90Nhv0Jr9D/FMK3Fv
JJGQ0cyb1I6EHkV6fEsOXGUMQtpxt84v/Jo/Ps/pe65dj5T+Muk7jY36rwQYXP05H9a8E1C3wzcV
9ceOdG/tbw7fwBcyxr5qD/aXn+Wa+XdUtsM3FfW5LWWIwnsnvEjIcVenydjjLiLqKzpI637qDrWX
NFjNebjcPZs+yo1NDLdKgZavvHVZ0r56tSsd0JFQrSEYqZlphHpXDKFjZMaDipElKkEHBHNRnikz
RCtKm7xY7XO20v4o+J9JtxDBqsjxKMBZ0WXH0J5rO174geINfRor3U5mhbrFHiND9QvWuXZyO9Qs
1a1M0rNWuYwwVBS51BX9EK7ZqFm96cxqNq8WrVctzuihpppNKaaa4pM0QhptKaSsWxhTaWkrNlCG
m040hFQxje9AFL3pKloYHk03FOo61LQxtGKWk7VNgG0UuM0lS0UJj8qDS0lKwAaMUUVNhiGkpaKQ
CUZ9KO1FIBKWjiigA4ooFFIYYooopAFFFFACUUtJQAUuM0AFjgDJq0sQhXcx5/lWlKi6j8u4m7DI
4xGNzdf5VHJIXPotJJIXPoOwplVUqK3JT2/MSXVhRRRWBQUuaSlp2ABRRRQAUUUoqkgExS0UtNIQ
UCjFT29sZfmPCfzralSlUlyxWomwhtzMc9EHU1fZkt48nAUdqa7pbpk8AcACs2WZpmy3QdB6V6kp
08DCy1m/6/ruSlzC3Fw075PCjoPSoqKM14s6kpycpO7ZYDpRRRUDCiiimAUUtFOwAKKUCjFOwBRi
lxS4qkhiUUoFKBTSAQClpdtKBVqIwFBFO20oWtFFjGClxTwlOCVSptjsR4oxUoSneXVqkwsQbaXb
U3l0hSn7FjsRYxS47etSCMkgAEknAA6mu98PeFl0uMahqAVbhRvVHPEI9T/tfy+tejleUVswrezp
6Jbvol/Wy/S7OjDYWdeVo7dX2KugeGRYot9fqBMBvWN+kQ9W9/5Vn69rp1Bmt7ckWoPLd5T/AIfz
p3iLxA2psbeAlbNTnnrKfU+3tWEK9zHY6jh6X9n5fpD7Uusn/l+fTTfetVhFexo7dX3/AK/rQFqQ
LTVFToua8enDmOVIVE6cV6Z8OPh03iJk1LUlZNJQ/KvQ3BHYei+p79BTvhx8NW10pquqo0ekqdyR
ng3GP5J6nv2rsPFXixJ0OmaUQlkg2PJGMBgP4V9F/nX12T5TKo1Oa0PbwOBikq9fbou//A/P03m8
U+Ko2j/srSSsdpGPLeSMYBA/hX0X+dcWFPYUiDpU6rmvu6NGNOPLE9WUnUd2Eac81fhTNQxR4rRt
YSSK6fhR1UaZcsrfcRxXU6ba8jisywt+nrXWabbcjivKxdY9CETotBs/n3Y4UfrXtvhOy8uzhJHJ
Ga8x0SyxBGMfNIc17boVqsMUQbASNcsT2AGTXwWd4i6sYY2fJTPjP9qvWft/xJntFfMem2sVtgdm
xub9Wr5wujya9F+J+vHxH4w13VC2Rd3csin/AGd2F/QCvNrluTXTjI+woQo/ypL8D5HGP3rFGU1U
erEpqs5r5LES1PLkyF6iapGNRNXlVGYsYaYaeaYa5JEMaeKKDzRWTEO70opvelFUiWPFOFNzSg1r
FkMlWpk7VAM1KprrpMzkXIjWnbNyKyYz0q/A/Ne9ganLJHHVV0dho04Eigng8V+jHw21seLvhR4e
1BnDzxQfZZvUPH8pz+ABr81tNlw6819ofsmeJ/tNhr3hqVxkBb+3Un/gMgH/AI6a+tzeH1rKlVj8
VJp/J6P80/kfI5xh+eEl3X9fkd9qVqIp2BXj09a+XPH/AIf/ALH129tlXEe/fH/utyK+vvENmVkJ
xXivxY8PG7sYNTjXLwHypcf3T0P4H+dTw7jvZ1km9JafPofC5fXeHxFns9D5lu4MZrHni68V2ep2
OwniucubfGa+wxlFTXMj7/C11JGBIlVHStWaLFU5I6+XxNGx61OZnOtQsvNXXSoHXH0rxqtOx1xk
VWqNuKnZaiZa8+pGxsmQNTDUzLUZXFcc0aJkRphqUimEVyyRomRmmYqQimkVhJFoZSEd6dikIrNo
q42kpxFGKzaHcZjrSU/vikPHcVNh3G02nZB7ig49R+dTYY2jFO4x1H50ceo/OjkC4zFGKfgeo/Oj
A9R+dP2YXI8UmKlIHqPzpMD1FDosdyIikxUpA9R+dNIHqPzrN0x3GYoxT+PUfnTePUfnWbgO42il
49aT8ahoYlGKM0ZqWhiYxRS5oz70rAJiilpKQB3ooopDCjFGaKQB3pVUudqjJNKiGRtqjmroRLWP
JPJ/M10UMO6nvPSK6kSlbQakaW6FmOW9f6CqssplPPQdBSSSNK24/gPSmUVqykuSnpFBGNtXuFLS
Utc1iw4oopaYCUUUU7AFFLiinYQUUuM0CqSAKXFGKt21qXwzj5ew9a3o0JVZcsES3Ybb2/mYZuE/
nVyWVLdMt9Ao702edbdemW7LWXJI0zlnOSa9KrVp4KHs6es31/r8iUnLUWWVpW3MfoPSmUUV4kpO
Tu3qahRRRUgFFFGKaQBT0RnOEUsfQDNWdO0641S6jtraPfK/5AepPYV6xo3h+18OWbEMrS7d01w3
GcfyUV9LkHDlfNpt35Ka3k/yW13+X3X6cPhZVnfZdzyIW03/ADxk/wC+DS/Zpv8AnjJ/3wa9Zk8V
aTxi+A/4C3+FIvivSe98P++W/wAK+i/1Oy9f8x8f/Jf/AJI6PqVL/n6vw/zPKPss3/PGT/vg0v2a
X/nlJ/3wa9ZHi3SB/wAv6/8AfLf4U9fF+jD/AJf1/wC+W/wo/wBUcu/6D4/+S/8AyRawFJ/8vV+H
+Z5H9nm/55Sf98Gl+zS/88pP++DXsKeMdGH/ADEE/wC+W/wqYeMtF/6CSf8AfLf4Uv8AVLAdMdH8
P/kjVZbRf/L5fh/meMeQ/wDzzf8A75NL5D/3G/75Ne3R+MtDB51KL8VP+FaEHjbw+Pvanb/ih/wq
XwnhFtjIv7v/AJI1jlNF/wDL9fh/meBCFv7rfkacIW/ut+Rr6Ng8c+GxwdUtfxT/AOxrRt/HXhjI
zqll+Kf/AGNL/VigtsQn93+ZtHJaL/5iI/h/8kfMYgb+6fyNSLbMex/Kvq+28d+FOM6tp/4qP/ia
1bXx34QJGdX0z8VH/wATS/1dpx2nf5f8E1WRUf8AoIj+H/yR8frbH+6fyqRbRj/Cfyr7Ut/HPgw4
zrGkfiF/+JrXtPHHgkYzrGifjs/+Jpf2PCPRv5FLIaf/AD/X3f8A2x8MLYsf4TUv9nPj7p/Kvv8A
tvG/gTgnWdA/Hy/8K1IvHPw/ZQDrHh38TF/hUPBQhp7Nv+vQTyWEf+Xif9ep+dTWDqOhqNbRpJFj
RWaRyFVVGSxPYCv0Ru/Fvw9kRsat4b/Axf4V59rHijwVBK0sWqaGojy26Mx7hj0wM5+lVTy6nUeq
cfUaySm1d1Uvl/wTwbw98PE8NWTaprGxL0Lvw5+W2X3P9737dBXB+J/EbavM0FvlLBTwDwZD6n29
BXQfEXx7J4ru2htVaDSo2/dxn70h/vN/Qdq8+bkmrzDHRo0fqWEVodX1k/P+vwOLGYmnGP1bDaQW
77/1/Wg0ihRShakVa8GMG2eXYVUr1L4a/DY60Y9X1iMppS/NFE3BuMdz6IP1q38MfhcNWWPW9dj8
vS1+eGCT5fPx/E3on8/pXR+MfFw1Itp+mnZp6fKzqMebjsPRfbvX1mT5Q6slOa0PbwOAikq+IWnR
d/Xy/P8ANPF3jH7cp0zTCEsUGx5EGPMA/hHov865BFpqpViNM8V95RpKC5YnptyqS5pDkSp41Jxx
0p0aZFWYo8muxKx006dx8MeTW1ZW/I4qvaWucGt6ztDkcVzV6qSsejThZF/T7XpxXX6VZGWREA5Y
4rL02zJ28V3nh7TsBpiP9lf6185jsRyps6oxsjpfD1iJr+CMD5VP6Cuo+JevDwl8M/EOphgsxtzb
Q+vmSfKP0JNL4O0zmW4I/wBkV5D+1x4pFrpmheGYpMNIWv51B7fdQH9TXx8Y/W8fTpdE7v0Wr/yP
EzCqpVFBdD491aTLtz04rmbhua2L+bczVhTt1rszWtzSZ8vipXkyrIearualkOarua+SryPPkxjV
ETT2NRk1502ZMaaZTjTSa5pMgQ0Uh60ViwHU4U2lFWiRwpwpoNOFaRZLHipVqIVItdNNmbLMZq3A
3NUUNW4jXq4admc9RG5ZSYYV7H8F/GZ8HeN9G1RnIt45RHOPWJ/lf9Dn8K8StpMYrp9Hudkq56V9
/ktWFaLoVPhkmn89DwsfS5os/T3W7FZomZcMuMgjuOxrgdT0qK8tbi0nXMMylGHsa0vgp4tXxx8O
LCSVw+oaaBZXPqdo+RvxXH5Vp6tZiGZhjg8ivkqftMJXnh5/FB2+7r+qPzTNsK6U+ePU+OvFmgy6
XfXNrKuJIWK9Oo7H8RXA31qVJ4r6j+KvhgXdomqxJ+8h/dzY7r2b8OlfP2q2O1m4r9QyvGRxmHTe
/X1PWyrHc8UnucFcQ4zWfLEa6S7tsE8VlTQ89K58ZhrXPq6Na6MSRKqyJWrLF3qnJH1r57EUT0Kc
zOdc1Ey1ddOtQuuK8mrSOqMimwxUTCrTL1qJlrgqUzaMisRTSKnK0xlrjnA1TICKaRUxWmFawlEt
MiIpCKl200rWLiVcj21c07TJdQlwuViX78nYew9TVvSdHfUXLElLdT8z+vsPf+VbGpanb6PCtpao
vnKOFHIj9z6mvVwOWRdP63i3y0198vJf1/muariXzeypay/IjlOmaaUhkSMEDIBTccepp66pomBk
Rf8Afj/61clLI0rs7sWdjkseSTUXerln86cmqVKKj0uv+CJYJSXvSdzuoNX8PKfnEP8A4DH/AArS
h17wuuNwt/xtT/hXmZHtSZ7ZrWnxViYKypQ/8Bf+ZlPK6c95y+//AIB6/B4m8HqBv+zZ/wCvM/8A
xNXovFfggY3G0/GyP/xNeJZpM1b4txL/AOXcPuf+ZzyyGjL/AJeS+9f5HvUfi/wEBy1n/wCAJ/8A
iani8X/D4HmSxH/bif8A4mvn7caN2Kn/AFrxPWEfuf8AmYvhqg/+Xs/vX+R9Ct4x+HpH+tsP/AE/
/E1A/i7wB/DJY/8AgEf/AImvAC1Ju96X+teIX2I/c/8AMS4ZoL/l7P71/ke7S+K/Ap6S2X/gGf8A
4mqUvifwW2dsln/4CH/4mvFd1JuNUuMMSv8Al3D7n/mbR4eox/5eS+9f5HrsviLwkQdr2n/gKf8A
4mqb6/4Xbo9r/wCAx/8Aia8tzSE0/wDXXFr/AJc0/uf/AMkdEclpL7cvvX+R6TLrXhpuj2v/AIDn
/wCJqq+reHznDW3/AH4P+Fef0VnLjPFS3o0//AX/APJG0cqpr7cvv/4B20upaI3Rrf8A78//AFqg
a/0c9Gg/79f/AFq48ikrjqcU1570ofc/8zVZfBfaZ1L3ulHo0P8A36/+tUL3mnHoYv8Av3/9aucN
JXJPP6sv+Xcfuf8AmarBxX2mb5u7A94/++P/AK1RNcWJPWP/AL4/+tWLSVyyzeo/sR+7/glrDRXV
mw1xZ9tn/fFRGa19V/75rMzRWTzKb+yvuKVFLqzS862/2f8AvmkMtv8A7P8A3zWdRWbx0n9lfcV7
Jdy81xEgOzH0AxmqckjStuY//WptBrCriJ1FZ6LyKjBRCkpRRWFigooFGKLDCijFLinYQUUUtNIA
xRR9aXHNWoiAUClA7VetrTbh3Hzdge1dWHw0q0uWJMpJDba06PIPotT3N0tuuOsh6D0+tMursQDa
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
"""


# ---- start with Windows ----
RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"


def startup_command():
    if getattr(sys, "frozen", False):  # running as Hivise.exe
        return f'"{sys.executable}"'
    return f'"{sys.executable}" "{os.path.abspath(__file__)}"'


def startup_enabled():
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY) as key:
            winreg.QueryValueEx(key, "Hivise")
        return True
    except (ImportError, OSError):
        return False


def set_startup(on):
    """Add or remove Hivise from your account's startup programs."""
    import winreg
    with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0,
                        winreg.KEY_SET_VALUE) as key:
        if on:
            winreg.SetValueEx(key, "Hivise", 0, winreg.REG_SZ,
                              startup_command())
        else:
            try:
                winreg.DeleteValue(key, "Hivise")
            except FileNotFoundError:
                pass  # it wasn't there


# ---- themes ----
THEME_KEYS = ("background", "see_through", "text_color", "orb_color",
              "box_color", "orb_style")
PICTURE_TYPES = (".png", ".jpg", ".jpeg", ".bmp", ".webp", ".gif")
ORB_STYLES = {"bars": "Bars", "ring": "Pulsing ring", "wave": "Waveform"}
SECTIONS = [("orb", "Voice circle"), ("heard", "Last heard"),
            ("typed", "Type-a-command box"),
            ("options", "Wake name and options"),
            ("routines", "Routines"), ("commands", "Commands"),
            ("history", "History")]


def own_picture(choice):
    return choice not in ("default", "none") and os.path.exists(choice)


def theme_picture_path(kind):
    folder = os.path.join(os.path.dirname(SETTINGS_FILE), "themes")
    os.makedirs(folder, exist_ok=True)
    kind = kind.lower() if kind.lower() in PICTURE_TYPES else ".png"
    return os.path.join(folder, f"theme{time.time_ns()}{kind}")


def make_theme(settings):
    """The way it looks right now, with its own copy of the picture."""
    theme = {k: settings[k] for k in THEME_KEYS if k in settings}
    picture = theme.get("background", "default")
    if own_picture(picture):
        copy = theme_picture_path(os.path.splitext(picture)[1])
        shutil.copyfile(picture, copy)
        theme["background"] = copy
    return theme


def use_theme(settings, theme):
    for key in THEME_KEYS:
        if key in theme:
            settings[key] = theme[key]
        else:
            settings.pop(key, None)


# ---- setup checklist ----
def key_name(keys):
    return "+".join(part.title() for part in keys.split("+"))


def setup_steps(commands):
    """(id, heading, what to do) for the keys other apps need to know."""
    wanted = [
        ("Discord  (Settings \u2192 Keybinds)", [
            ("mute", "Toggle Mute"), ("deafen", "Toggle Deafen"),
            ("share", "Toggle Screen Share"),
            ("leave", "Disconnect from Voice Channel")]),
        ("OBS  (Settings \u2192 Hotkeys)", [
            ("start recording", "Start Recording"),
            ("stop recording", "Stop Recording")]),
        ("Your clip app  (Medal, etc.)", [("clip", "Save a clip")]),
    ]
    steps = []
    for heading, actions in wanted:
        for word, action in actions:
            keys = commands.get(word)
            if keys and split_command(keys)[0] == "key":
                steps.append((word, heading,
                              f"{action}:  {key_name(keys)}"))
    steps.append(("lights", "Lights  (only if you want them)",
                  "Open OpenRGB and start its SDK Server"))
    return steps


# ---- history ----
HISTORY_FILE = os.path.join(os.path.dirname(SETTINGS_FILE), "history.json")
HISTORY_LIMIT = 100


def load_history():
    try:
        with open(HISTORY_FILE, encoding="utf-8") as f:
            found = json.load(f)
        return [e for e in found if isinstance(e, dict)
                and {"when", "say", "does"} <= set(e)][-HISTORY_LIMIT:]
    except (OSError, ValueError, TypeError):
        return []


def save_history(history):
    try:
        os.makedirs(os.path.dirname(HISTORY_FILE), exist_ok=True)
        with open(HISTORY_FILE, "w", encoding="utf-8") as f:
            json.dump(history[-HISTORY_LIMIT:], f)
    except OSError:
        pass  # history is only a convenience


def what_it_does(code):
    """Plain words for any command, built in or yours."""
    words = {"time:": "Told the time", "silence:": "Quieted an alarm",
             "lock:": "Locked the PC", "help:": "Showed the command list",
             "stick:": "Stuck the keys", "unstick:": "Released the keys",
             "sleep:": "Went to sleep", "wake:": "Woke up",
             "google:": "Searched Google", "spell:": "Spelled a word"}
    if code in words:
        return words[code]
    kinds = {"timer:": "Started a timer", "alarm:": "Set an alarm",
             "cancel:": "Cancelled " , "lights:": "Changed the lights",
             "routine:": "Ran the routine ", "msg:": "Sent a message",
             "closegame:": "Closed a game"}
    for start, text in kinds.items():
        if code.startswith(start):
            return text + (code[len(start):] if text.endswith(" ") else "")
    return describe(code)


def when_text(stamp):
    then = datetime.datetime.fromtimestamp(stamp)
    clock_ = then.strftime("%I:%M %p").lstrip("0")
    if then.date() == datetime.date.today():
        return clock_
    return then.strftime("%b ") + str(then.day) + ", " + clock_


# ---- backups ----
def write_backup(path, settings):
    """Everything you've set up, in one file."""
    backup = {"hivise_backup": 1, "settings": settings}
    picture = settings.get("background", "default")
    if picture not in ("default", "none") and os.path.exists(picture):
        # include your own background picture too
        with open(picture, "rb") as f:
            backup["picture"] = base64.b64encode(f.read()).decode()
        backup["picture_type"] = os.path.splitext(picture)[1]
    pictures = {}
    for name, theme in settings.get("themes", {}).items():
        if own_picture(theme.get("background", "default")):
            with open(theme["background"], "rb") as f:
                pictures[name] = {
                    "type": os.path.splitext(theme["background"])[1],
                    "data": base64.b64encode(f.read()).decode()}
    if pictures:
        backup["theme_pictures"] = pictures
    with open(path, "w", encoding="utf-8") as f:
        json.dump(backup, f, indent=2)


def read_backup(path):
    """Put a backup in place. Raises ValueError if it isn't one."""
    try:
        with open(path, encoding="utf-8-sig") as f:
            backup = json.load(f)
        settings = backup["settings"]
        if not (backup["hivise_backup"] == 1
                and all(isinstance(v, str)
                        for v in settings["commands"].values())
                and isinstance(settings.get("routines", {}), dict)
                and all(isinstance(t, dict)
                        for t in settings.get("themes", {}).values())):
            raise ValueError
    except (OSError, KeyError, TypeError, AttributeError, ValueError):
        raise ValueError("That isn't a Hivise backup.") from None
    if "picture" in backup:
        kind = backup.get("picture_type", ".png").lower()
        if kind not in (".png", ".jpg", ".jpeg", ".bmp", ".webp", ".gif"):
            kind = ".png"
        picture = os.path.join(os.path.dirname(SETTINGS_FILE),
                               "background" + kind)
        os.makedirs(os.path.dirname(picture), exist_ok=True)
        with open(picture, "wb") as f:
            f.write(base64.b64decode(backup["picture"]))
        settings["background"] = picture
    for name, item in backup.get("theme_pictures", {}).items():
        if name in settings.get("themes", {}):
            copy = theme_picture_path(item.get("type", ".png"))
            with open(copy, "wb") as f:
                f.write(base64.b64decode(item["data"]))
            settings["themes"][name]["background"] = copy
    save_settings(settings)


# ---- typed commands ----
TYPED = object()  # marks messages that came from the text box


def drop_wake_name(text):
    names = "|".join(NAMES)
    return re.sub(rf"^\s*({names})\b[\s,]*", "", text, flags=re.IGNORECASE)


def typed_forms(text):
    """Ways to read typed text: as is, then the way you would say it."""
    plain = " ".join(text.lower().strip(" .!?").split())
    said = plain.replace("%", " percent")

    def clock_words(match):
        hour, minute = int(match.group(1)), int(match.group(2))
        words = number_words(hour)
        if 0 < minute < 10:
            words += " o " + number_words(minute)
        elif minute:
            words += " " + number_words(minute)
        return words

    said = re.sub(r"\b(\d{1,2}):(\d{2})", clock_words, said)
    said = re.sub(r"(\d|[a-z]) ?([ap])\.?m\b\.?", r"\1 \2 m", said) \
        if "alarm" in said else said

    def unit(match):
        number, name = int(match.group(1)), match.group(2)
        full = "minute" if name.startswith("m") else "second"
        return f"{number} {full}" + ("" if number == 1 else "s")

    said = re.sub(r"(\d+) ?(minutes?|mins?|seconds?|secs?)\b", unit, said)
    said = re.sub(r"\d+", lambda m: "one hundred" if m.group() == "100"
                  else number_words(int(m.group())), said)
    said = " ".join(re.sub(r"[^a-z' ]", " ", said).split())
    sounds = " ".join(" ".join(SOUNDS_LIKE.get(w, [w])) for w in said.split())
    return [plain, said, sounds]


# ---- window pieces ----
STYLE = f"""
QWidget {{ color: {TEXT}; font-family: "Segoe UI"; font-size: 10pt; }}
QDialog, QMessageBox {{ background: {BG}; }}
QLabel {{ background: transparent; }}
QLabel#title {{ font-size: 22pt; font-weight: bold; }}
QLabel#muted {{ color: #b4b9cb; }}
QLabel#section {{ color: #b4b9cb; font-size: 8pt; font-weight: bold; }}
QLabel#big {{ font-size: 13pt; }}
QLabel#icon {{ font-size: 15pt; }}
QLabel#cardtitle {{ font-weight: bold; font-size: 11pt; }}
QFrame#card {{ background: rgba(255,255,255,18); border-radius: 10px; }}
QPushButton#small {{ padding: 4px 8px; }}
QPushButton {{ background: rgba(255,255,255,28); border: none;
    border-radius: 8px; padding: 6px 12px; }}
QPushButton:hover {{ background: {ACCENT}; }}
QPushButton#primary {{ background: {ACCENT}; font-weight: bold; }}
QPushButton#primary:hover {{ background: {ACCENT_HOVER}; }}
QPushButton#start {{ background: {ACCENT}; font-size: 12pt;
    font-weight: bold; padding: 11px; }}
QPushButton#start:hover {{ background: {ACCENT_HOVER}; }}
QPushButton#stop {{ background: {RED}; font-size: 12pt;
    font-weight: bold; padding: 11px; }}
QPushButton#stop:hover {{ background: {RED_HOVER}; }}
QPushButton#tile {{ text-align: left; font-size: 11pt; font-weight: bold;
    padding: 9px 12px; }}
QLineEdit, QComboBox {{ background: rgba(0,0,0,110); border: 1px solid
    rgba(255,255,255,35); border-radius: 8px; padding: 5px 8px; }}
QLineEdit:focus {{ border: 1px solid {ACCENT_HOVER}; }}
QComboBox QAbstractItemView {{ background: {FIELD};
    selection-background-color: {ACCENT}; }}
QTreeWidget {{ background: rgba(0,0,0,80); border: none; border-radius: 8px;
    outline: none; }}
QTreeWidget::item:selected {{ background: {ACCENT}; }}
QHeaderView {{ background: transparent; }}
QHeaderView::section {{ background: rgba(0,0,0,120); color: #b4b9cb;
    border: none; padding: 5px; font-weight: bold; }}
QCheckBox {{ background: transparent; spacing: 8px; }}
QTabWidget::pane {{ border: 1px solid rgba(255,255,255,35);
    border-radius: 8px; }}
QTabBar::tab {{ background: transparent; color: #b4b9cb;
    padding: 6px 14px; border-bottom: 2px solid transparent; }}
QTabBar::tab:selected {{ color: {TEXT}; border-bottom: 2px solid {ACCENT}; }}
QMenu {{ background: {FIELD}; border: 1px solid rgba(255,255,255,45);
    padding: 4px; }}
QMenu::item {{ padding: 6px 18px; }}
QMenu::item:selected {{ background: {ACCENT}; }}
QScrollArea {{ background: transparent; border: none; }}
QScrollBar:vertical {{ background: transparent; width: 10px; }}
QScrollBar::handle:vertical {{ background: rgba(255,255,255,70);
    border-radius: 5px; min-height: 30px; }}
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical {{ height: 0; }}
QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical {{
    background: transparent; }}
"""
ROW_HEIGHT = 28


def button(text, action, kind=""):
    widget = QPushButton(text)
    widget.setObjectName(kind)
    widget.setCursor(Qt.PointingHandCursor)
    # Qt passes a "checked" value to clicks, which actions don't want
    widget.clicked.connect(lambda checked=False: action())
    return widget


def label(text="", kind=""):
    widget = QLabel(text)
    widget.setObjectName(kind)
    return widget


def row(*widgets):
    layout = QHBoxLayout()
    for widget in widgets:
        if widget is None:
            layout.addStretch()
        else:
            layout.addWidget(widget)
    return layout


def search_box():
    box = QLineEdit()
    box.setPlaceholderText("\U0001F50D  Search")
    box.setClearButtonEnabled(True)
    return box


def make_table(titles):
    table = QTreeWidget()
    table.setColumnCount(len(titles))
    table.setHeaderLabels(titles)
    table.setRootIsDecorated(False)
    table.setIndentation(0)
    table.header().setSectionResizeMode(QHeaderView.Stretch)
    return table


def add_row(table, values, data=None, group=False):
    item = QTreeWidgetItem([str(v) for v in values])
    item.setData(0, Qt.UserRole, data)
    for column in range(len(values)):
        item.setSizeHint(column, QSize(0, ROW_HEIGHT))
        item.setToolTip(column, str(values[column]))
    if group:
        font = item.font(0)
        font.setBold(True)
        item.setFont(0, font)
        item.setForeground(0, QBrush(QColor("#a99cff")))
    table.addTopLevelItem(item)


def clear_layout(layout):
    while layout.count():
        widget = layout.takeAt(0).widget()
        if widget:
            widget.hide()
            widget.deleteLater()


def command_row(icon, title, detail, edit=None, delete=None):
    card = QFrame()
    card.setObjectName("card")
    layout = QHBoxLayout(card)
    layout.setContentsMargins(10, 6, 8, 6)
    layout.setSpacing(10)
    picture = label(icon, "icon")
    picture.setFixedWidth(28)
    layout.addWidget(picture)
    words = QVBoxLayout()
    words.setSpacing(0)
    for text, kind in ((title, "cardtitle"), (detail, "muted")):
        line = label(text, kind)
        line.setWordWrap(True)
        words.addWidget(line)
    layout.addLayout(words, 1)
    for text, tip, action in (("\u270E", "Change", edit),
                              ("\u2715", "Delete", delete)):
        if action:
            small = button(text, action, "small")
            small.setToolTip(tip)
            layout.addWidget(small)
    return card


class NoWheelCombo(QComboBox):
    """So scrolling the page doesn't change the choice by accident."""

    def wheelEvent(self, event):
        event.ignore()


class Panel(QFrame):
    """A see-through box with frosted glass behind it."""

    def __init__(self):
        super().__init__()
        self.layout_ = QVBoxLayout(self)
        self.layout_.setContentsMargins(14, 12, 14, 12)
        self.layout_.setSpacing(8)

    def paintEvent(self, event):
        window = self.window()
        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing)
        shape = QPainterPath()
        shape.addRoundedRect(
            QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5), 14, 14)
        painter.setClipPath(shape)
        if window.blurred is not None:
            # the part of the blurred picture that is behind this box
            at = self.mapTo(window, QPoint(0, 0))
            painter.drawPixmap(-at.x(), -at.y(), window.blurred)
        tint = QColor(window.color("box_color"))
        tint.setAlpha(window.panel_alpha())
        painter.fillRect(self.rect(), tint)
        painter.setClipping(False)
        painter.setPen(QPen(QColor(255, 255, 255, 40), 1))
        painter.drawPath(shape)
        painter.end()


def mic_level(data):
    """How loud a piece of sound is, from 0 (silent) to 1 (loud)."""
    samples = array.array("h", data[:len(data) // 2 * 2])
    if not samples:
        return 0.0
    loudness = math.sqrt(sum(x * x for x in samples) / len(samples))
    decibels = 20 * math.log10(max(loudness, 1) / 32768)
    return max(0.0, min(1.0, (decibels + 55) / 40))


# Colors you can change in settings
THEME = {"text_color": TEXT, "orb_color": "#4f86f0", "box_color": "#0f1117"}


def mix(first, second, amount):
    """Blend two "#rrggbb" colors; amount is how much of the second."""
    pairs = [(int(first[i:i + 2], 16), int(second[i:i + 2], 16))
             for i in (1, 3, 5)]
    return "#" + "".join(f"{round(a + (b - a) * amount):02x}"
                         for a, b in pairs)


class Orb(QWidget):
    """A glowing shape that moves with your voice."""
    BARS = 48

    def __init__(self, app, small=False):
        super().__init__()
        self.app = app
        self.small = small
        self.shown_level = 0.0
        if small:
            self.setFixedSize(128, 128)
        else:
            self.setFixedHeight(180)
        self.timer = QTimer(self)
        self.timer.timeout.connect(self.animate)
        self.timer.start(33)  # about 30 frames a second

    def animate(self):
        target = self.app.level if self.app.stop_flag else 0.0
        # jump up quickly, fall back gently
        speed = 0.6 if target > self.shown_level else 0.15
        before = self.shown_level
        self.shown_level += (target - self.shown_level) * speed
        woke = (time.time() - self.app.heard_at < 1.6
                or time.time() < self.app.awaiting_until)
        if not self.small:
            self.app.orb_text.setText(self.caption(woke))
        # nothing to redraw when it's switched off and still
        if self.app.stop_flag or abs(before - self.shown_level) > 0.001:
            self.update()

    def caption(self, woke):
        if not self.app.stop_flag:
            return "Not listening"
        if self.app.asleep:
            return "Sleeping"
        if time.time() < self.app.awaiting_until:
            return "Yes? Say your command"
        if woke:
            return "I heard my name!"
        if self.shown_level > 0.4:
            return "Hearing you loud and clear"
        if self.shown_level > 0.2:
            return "A bit quiet"
        return "Waiting"

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing)
        painter.setPen(Qt.NoPen)
        on = bool(self.app.stop_flag) and not self.app.asleep
        woke = on and (time.time() - self.app.heard_at < 1.6
                       or time.time() < self.app.awaiting_until)
        level = self.shown_level if on else 0.0
        center = QPointF(self.width() / 2, self.height() / 2)
        if self.small:  # draw the same thing, only smaller
            painter.translate(center)
            painter.scale(0.7, 0.7)
            painter.translate(-center.x(), -center.y())
        main = self.app.color("orb_color")
        accent = "#3df5c8" if woke else mix(main, "#ffffff", 0.15)
        style = self.app.settings.get("orb_style", "bars")
        if style == "wave":
            self.draw_wave(painter, center, level, accent, on)
        else:
            radius = 42 + 5 * level + (3 if woke else 0)
            if style == "ring":
                self.draw_rings(painter, center, radius, level, accent, on)
            else:
                self.draw_bars(painter, center, radius, level, accent, on)
            self.draw_ball(painter, center, radius, main, on)
        painter.end()

    def draw_bars(self, painter, center, radius, level, accent, on):
        now = time.time()
        bar = QColor(accent)
        bar.setAlpha(235 if on else 70)
        painter.setBrush(bar)
        for i in range(self.BARS):
            # each bar moves a little differently
            wave_ = 0.55 + 0.45 * math.sin(now * 9 + i * 2.4) * math.sin(
                now * 4 + i * 0.9)
            length = 3 + 34 * level * wave_
            painter.save()
            painter.translate(center)
            painter.rotate(i * 360 / self.BARS)
            painter.drawRoundedRect(
                QRectF(-2, -(radius + 6 + length), 4, length), 2, 2)
            painter.restore()

    def draw_rings(self, painter, center, radius, level, accent, on):
        # three rings drifting outwards, further the louder you are
        now = time.time()
        painter.setBrush(Qt.NoBrush)
        for i in range(3):
            place = (now * 0.8 + i / 3) % 1.0 if on else i / 3
            ring = QColor(accent)
            ring.setAlpha(int((1 - place) * (90 + 160 * level))
                          if on else 50)
            painter.setPen(QPen(ring, 2 + 4 * level))
            size = radius + 5 + place * (10 + 30 * level)
            painter.drawEllipse(center, size, size)
        painter.setPen(Qt.NoPen)

    def draw_wave(self, painter, center, level, accent, on):
        now = time.time()
        span = 160 if self.small else min(self.width() - 20, 360)
        painter.setBrush(Qt.NoBrush)
        for layer, (alpha, size, speed) in enumerate(
                [(235, 1.0, 7), (130, 0.7, -5), (70, 0.45, 10)]):
            path = QPainterPath()
            for step in range(81):
                part = step / 80
                height = (4 + 62 * level) * size * math.sin(math.pi * part)
                x = center.x() - span / 2 + span * part
                y = center.y() + height * math.sin(
                    part * (11 + 3 * layer) + now * speed)
                if step:
                    path.lineTo(x, y)
                else:
                    path.moveTo(x, y)
            line = QColor(accent)
            line.setAlpha(alpha if on else alpha // 3)
            painter.setPen(QPen(line, 3 - layer * 0.8))
            painter.drawPath(path)
        painter.setPen(Qt.NoPen)

    def draw_ball(self, painter, center, radius, main, on):
        shade = QLinearGradient(center.x(), center.y() - radius,
                                center.x(), center.y() + radius)
        # darker at the top, nearly white at the bottom; greyed when off
        stops = [mix(main, "#000000", 0.3), main, mix(main, "#ffffff", 0.9)]
        if not on:
            stops = [mix(c, "#3a4260", 0.75) for c in stops]
        for place, shade_color in zip((0.0, 0.6, 1.0), stops):
            shade.setColorAt(place, QColor(shade_color))
        painter.setBrush(shade)
        painter.drawEllipse(center, radius, radius)


class Mini(QWidget):
    """Compact mode: just the circle, floating on top of everything."""

    def __init__(self, app):
        super().__init__(None, Qt.FramelessWindowHint
                         | Qt.WindowStaysOnTopHint | Qt.Tool)
        self.app = app
        self.drag_from = None
        self.setWindowTitle("Hivise")
        self.setAttribute(Qt.WA_TranslucentBackground)
        self.setFixedSize(128, 128)
        self.setToolTip("Drag to move. Double-click to open Hivise.")
        layout = QVBoxLayout(self)
        layout.setContentsMargins(0, 0, 0, 0)
        orb = Orb(app, small=True)
        orb.setAttribute(Qt.WA_TransparentForMouseEvents)
        layout.addWidget(orb)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing)
        painter.setPen(Qt.NoPen)
        painter.setBrush(QColor(10, 12, 18, 150))  # something to grab
        painter.drawEllipse(self.rect())
        painter.end()

    def mousePressEvent(self, event):
        if event.button() == Qt.LeftButton:
            self.drag_from = event.globalPosition().toPoint() - self.pos()

    def mouseMoveEvent(self, event):
        if self.drag_from is not None:
            self.move(event.globalPosition().toPoint() - self.drag_from)

    def mouseReleaseEvent(self, event):
        if self.drag_from is not None:
            self.drag_from = None
            self.app.set_option("mini_at", [self.x(), self.y()])

    def mouseDoubleClickEvent(self, event):
        self.app.open_window()

    def contextMenuEvent(self, event):
        menu = QMenu(self)
        for text, action in [
                ("Open Hivise", self.app.open_window),
                ("Stop listening" if self.app.stop_flag
                 else "Start listening", self.app.toggle),
                ("Quit Hivise", self.app.quit_app)]:
            menu.addAction(text).triggered.connect(
                lambda checked=False, run=action: run())
        menu.exec(event.globalPos())

    def closeEvent(self, event):
        if self.app.quitting:
            event.accept()
        else:  # Alt+F4 on the circle brings the window back
            event.ignore()
            self.app.open_window()


class App(QWidget):
    def __init__(self):
        super().__init__()
        first_time = not os.path.exists(SETTINGS_FILE)
        self.settings = load_settings()
        self.apply_voice()
        self.messages = queue.Queue()  # listener thread -> window
        self.stop_flag = None  # set while listening
        self.model = None
        self.routine_done = None
        self.level = 0.0  # how loud the mic is right now
        self.heard_at = 0.0  # when the wake name was last heard
        self.awaiting_until = 0.0  # waiting for a command until then
        self.asleep = False
        # Timers and alarms, saved so they survive closing the app
        self.alerts = [a for a in self.settings.get("alerts", [])
                       if a["when"] > time.time()]
        self.ringing = None  # set while something is going off
        self.ring_text = ""
        self.shown = None
        self.alert_labels = []
        self.history = load_history()
        self.tray = self.mini = None
        self.quitting = False
        self.picture = self.load_picture(
            self.settings.get("background", "default"))
        self.backdrop = self.blurred = None

        self.setWindowTitle("Hivise")
        screen = QApplication.primaryScreen().availableGeometry()
        self.setMinimumSize(440, 560)
        self.resize(480, min(820, screen.height() - 60))
        self.build()
        self.make_tray()
        self.draw_history()
        self.apply_sections()
        self.apply_colors()
        self.refresh()
        self.draw_routines()

        self.timer = QTimer(self)
        self.timer.timeout.connect(self.check_messages)
        self.timer.timeout.connect(self.tick)
        self.timer.start(150)
        if first_time:  # show a new person what to set up, once
            save_settings(self.settings)
            QTimer.singleShot(400, self.open_setup)
        if self.settings["auto_start"]:
            self.start()

    def build(self):
        outer = QVBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        outer.addWidget(scroll)
        page = QWidget()
        column = QVBoxLayout(page)
        column.setContentsMargins(22, 14, 22, 18)
        column.setSpacing(12)
        scroll.setWidget(page)
        scroll.viewport().setAutoFillBackground(False)
        page.setAutoFillBackground(False)  # must come after setWidget
        scroll.verticalScrollBar().valueChanged.connect(
            lambda _: page.update())
        self.scroller = scroll

        self.parts = {}  # what can be hidden

        def panel(part=None):
            box = Panel()
            column.addWidget(box)
            if part:
                self.parts[part] = [box]
            return box.layout_

        # name and status
        top = panel()
        self.dot = label("●")
        self.status = label("Stopped", "muted")
        gear = button("⚙", self.open_settings)
        small = button("\u25A3", self.compact)
        small.setToolTip("Compact mode")
        top.addLayout(row(label("Hivise", "title"), gear, small, None,
                          self.dot, self.status))
        self.hint = label("", "muted")
        top.addWidget(self.hint)
        self.set_status("Stopped", MUTED)

        # start button, last heard, timers
        middle = panel()
        self.orb_text = label("Not listening", "muted")
        self.orb_text.setAlignment(Qt.AlignCenter)
        self.orb = Orb(self)
        middle.addWidget(self.orb)
        middle.addWidget(self.orb_text)
        self.parts["orb"] = [self.orb, self.orb_text]
        self.button = button("Start listening", self.toggle, "start")
        middle.addWidget(self.button)
        heard = label("LAST HEARD", "section")
        middle.addWidget(heard)
        self.log = label("Nothing yet", "big")
        self.log.setWordWrap(True)
        middle.addWidget(self.log)
        self.typed = QLineEdit()
        self.typed.setPlaceholderText("Type a command and press Enter")
        self.typed.returnPressed.connect(self.type_command)
        middle.addWidget(self.typed)
        self.parts["heard"] = [heard, self.log]
        self.parts["typed"] = [self.typed]
        self.alert_box = QVBoxLayout()
        middle.addLayout(self.alert_box)

        # options
        options = panel("options")
        if self.settings["name"] not in NAMES:
            self.settings["name"] = "Hivise"
        names = self.names = NoWheelCombo()
        names.addItems(list(NAMES))
        names.setCurrentText(self.settings["name"])
        names.currentTextChanged.connect(self.change_name)
        options.addLayout(row(label("Wake name"), None, names))
        self.hint.setText(
            f'Say "{self.settings["name"]}" followed by a command')
        self.sound = QCheckBox("Knock sound")
        self.sound.setChecked(self.settings["sound"])
        self.auto = QCheckBox("Start listening when opened")
        self.auto.setChecked(self.settings["auto_start"])
        self.sound.toggled.connect(lambda _: self.save_options())
        self.auto.toggled.connect(lambda _: self.save_options())
        options.addLayout(row(self.sound, None, self.auto))

        # routines
        routines = panel("routines")
        routines.addWidget(label("ROUTINES", "section"))
        self.routine_grid = QGridLayout()
        routines.addLayout(self.routine_grid)

        # commands drop-down
        commands = panel("commands")
        self.commands_open = False
        self.tile = button("▸  Commands", self.toggle_commands, "tile")
        commands.addWidget(self.tile)
        self.section = QWidget()
        inside = QVBoxLayout(self.section)
        inside.setContentsMargins(0, 0, 0, 0)
        self.editing = None  # the phrase being changed
        self.app_list = None  # filled the first time it's needed
        self.form_title = label("ADD A COMMAND", "section")
        inside.addWidget(self.form_title)
        self.kind = NoWheelCombo()
        self.kind.addItems([name for _, name, _ in KINDS])
        self.kind.currentTextChanged.connect(lambda _: self.show_kind())
        inside.addLayout(row(label("It should"), self.kind))
        self.value = QLineEdit()
        inside.addWidget(self.value)
        self.choice = NoWheelCombo()
        self.choice.setMaxVisibleItems(15)
        inside.addWidget(self.choice)
        self.word = QLineEdit()
        inside.addWidget(self.word)
        self.save_button = button("Add command", self.add, "primary")
        self.cancel_button = button("Cancel", self.clear_form)
        inside.addLayout(row(
            self.save_button, self.cancel_button, None,
            button("Games && apps", self.show_games)))
        self.search = search_box()
        self.search.textChanged.connect(lambda _: self.refresh())
        inside.addWidget(self.search)
        self.cards = QVBoxLayout()
        self.cards.setSpacing(6)
        inside.addLayout(self.cards)
        self.clear_form()
        self.section.setVisible(False)
        commands.addWidget(self.section)
        self.slide = QPropertyAnimation(self.section, b"maximumHeight", self)
        self.slide.setDuration(240)
        self.slide.setEasingCurve(QEasingCurve.OutCubic)
        self.slide.finished.connect(self.slide_done)

        # history drop-down
        history = panel("history")
        self.history_open = False
        self.history_tile = button("\u25B8  History", self.toggle_history,
                                   "tile")
        history.addWidget(self.history_tile)
        self.history_section = QWidget()
        past = QVBoxLayout(self.history_section)
        past.setContentsMargins(0, 0, 0, 0)
        self.history_cards = QVBoxLayout()
        self.history_cards.setSpacing(6)
        past.addLayout(self.history_cards)
        past.addLayout(row(button("Clear history", self.clear_history), None))
        self.history_section.setVisible(False)
        history.addWidget(self.history_section)
        self.history_slide = QPropertyAnimation(
            self.history_section, b"maximumHeight", self)
        self.history_slide.setDuration(240)
        self.history_slide.setEasingCurve(QEasingCurve.OutCubic)
        self.history_slide.finished.connect(self.history_slide_done)
        column.addStretch()

    # ---- background ----
    def load_picture(self, choice):
        if choice == "none":
            return None
        if choice != "default":
            picture = QPixmap(choice)
            if not picture.isNull():
                return picture  # otherwise the file is gone
        picture = QPixmap()
        picture.loadFromData(base64.b64decode(DEFAULT_BACKGROUND))
        return None if picture.isNull() else picture

    def draw_backdrop(self):
        """Size the picture to the window, plus a blurred copy for boxes."""
        width, height = max(self.width(), 1), max(self.height(), 1)
        if self.picture is None:
            self.backdrop = self.blurred = None
        else:
            smooth = Qt.SmoothTransformation
            big = self.picture.scaled(
                width, height, Qt.KeepAspectRatioByExpanding, smooth)
            self.backdrop = big.copy((big.width() - width) // 2,
                                     (big.height() - height) // 2,
                                     width, height)
            painter = QPainter(self.backdrop)
            painter.fillRect(self.backdrop.rect(), QColor(0, 0, 0, 40))
            painter.end()
            soft = self.backdrop
            for w, h in [(width // 14, height // 14),
                         (width // 4, height // 4), (width, height)]:
                soft = soft.scaled(max(w, 1), max(h, 1),
                                   Qt.IgnoreAspectRatio, smooth)
            self.blurred = soft
        self.update()

    def panel_alpha(self):
        return int(255 * (100 - self.settings.get("see_through", 45)) / 100)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self.draw_backdrop()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.fillRect(self.rect(), QColor("#0b0d13"))
        if self.backdrop is not None:
            painter.drawPixmap(0, 0, self.backdrop)
        painter.end()

    # ---- settings ----
    def set_background(self, choice):
        self.picture = self.load_picture(choice)
        self.settings["background"] = choice
        save_settings(self.settings)
        self.draw_backdrop()

    def choose_background(self, parent=None):
        path, _ = QFileDialog.getOpenFileName(
            parent or self, "Choose a background", "",
            "Pictures (*.png *.jpg *.jpeg *.bmp *.webp *.gif)")
        if not path:
            return
        if QPixmap(path).isNull():
            QMessageBox.warning(self, "Hivise", "I couldn't open that picture.")
            return
        # Keep a copy, so moving the original doesn't break anything
        folder = os.path.dirname(SETTINGS_FILE)
        copy = os.path.join(
            folder, "background" + os.path.splitext(path)[1].lower())
        os.makedirs(folder, exist_ok=True)
        if os.path.abspath(path) != os.path.abspath(copy):
            shutil.copyfile(path, copy)
        self.set_background(copy)

    def set_see_through(self, value):
        self.settings["see_through"] = value
        save_settings(self.settings)
        self.update()
        self.scroller.widget().update()

    def dialog(self, title, width):
        window = QDialog(self)
        window.setWindowTitle(title)
        window.setAttribute(Qt.WA_DeleteOnClose)
        window.setMinimumWidth(width)
        layout = QVBoxLayout(window)
        dark_title_bar(window)
        return window, layout

    def open_settings(self):
        window, layout = self.dialog("Settings", 380)
        tabs = QTabWidget()
        layout.addWidget(tabs)

        def tab(name):
            page = QWidget()
            inside = QVBoxLayout(page)
            tabs.addTab(page, name)
            return inside

        def check(inside, text, on, action):
            box = QCheckBox(text)
            box.setChecked(on)
            box.toggled.connect(action)
            inside.addWidget(box)

        def slider(inside, low, high, value, action):
            bar = QSlider(Qt.Horizontal)
            bar.setRange(low, high)
            bar.setValue(value)
            bar.valueChanged.connect(action)
            inside.addWidget(bar)
            return bar

        general = tab("General")
        check(general, "Start Hivise when Windows starts", startup_enabled(),
              lambda on: self.change_startup(on, window))
        check(general, "Keep running by the clock when closed",
              self.settings.get("tray", True),
              lambda on: self.set_option("tray", on))
        general.addWidget(button("Setup checklist...", self.open_setup,
                                 "primary"))
        general.addWidget(label("BACKUP", "section"))
        general.addLayout(row(
            button("Save a backup...", lambda: self.save_backup(window)),
            button("Restore a backup...",
                   lambda: self.restore_backup(window))))
        general.addStretch()

        sound = tab("Sound")
        sound.addWidget(label("MICROPHONE", "section"))
        usual = "Windows default"
        mics = NoWheelCombo()
        mics.addItems([usual] + list(microphones()))
        chosen = self.settings.get("mic", "")
        if chosen and chosen not in microphones():
            mics.addItems([chosen])  # unplugged right now
        mics.setCurrentText(chosen or usual)
        mics.currentTextChanged.connect(
            lambda name: self.set_mic(name, usual))
        sound.addWidget(mics)
        sound.addWidget(label("KNOCK SOUND", "section"))
        kinds = NoWheelCombo()
        kinds.addItems(SOUNDS)
        kinds.setCurrentText(self.settings.get("chime", "Knock"))
        kinds.currentTextChanged.connect(
            lambda name: (self.set_option("chime", name), self.test_chime()))
        sound.addLayout(row(kinds, button("Play it", self.test_chime)))
        sound.addWidget(label("ITS VOLUME", "section"))
        slider(sound, 5, 100, self.settings.get("chime_volume", 100),
               lambda v: self.set_option("chime_volume", v))
        check(sound, "Hivise talks back",
              self.settings.get("talk_back", True), self.set_talk_back)
        note = label("Messages are always read back before sending.", "muted")
        note.setWordWrap(True)
        sound.addWidget(note)
        sound.addStretch()

        look = tab("Look")
        look.addWidget(label("THEMES", "section"))
        themes = NoWheelCombo()

        def list_themes(current=""):
            themes.clear()
            themes.addItems(["Pick a theme..."]
                            + list(self.settings.get("themes", {})))
            themes.setCurrentText(current or "Pick a theme...")

        def delete_theme():
            name = themes.currentText()
            if name in self.settings.get("themes", {}) and (
                    QMessageBox.question(window, "Hivise",
                                         f"Delete the {name} theme?")
                    == QMessageBox.Yes):
                del self.settings["themes"][name]
                save_settings(self.settings)
                list_themes()

        def save_theme():
            name = self.save_theme(window)
            if name:
                list_themes(name)

        list_themes()

        def pick_theme(name):
            self.apply_theme(name)
            # move the slider and list to match
            see_through.setValue(self.settings.get("see_through", 45))
            styles.setCurrentText(ORB_STYLES.get(
                self.settings.get("orb_style", "bars"), "Bars"))

        themes.textActivated.connect(pick_theme)
        look.addWidget(themes)
        look.addLayout(row(button("Save this look...", save_theme, "primary"),
                           button("Delete theme", delete_theme)))
        look.addWidget(label("BACKGROUND", "section"))
        look.addLayout(row(
            button("Choose...", lambda: self.choose_background(window)),
            button("Hivise picture",
                   lambda: self.set_background("default")),
            button("None", lambda: self.set_background("none"))))
        look.addWidget(label("HOW SEE-THROUGH THE BOXES ARE", "section"))
        see_through = slider(
            look, 0, 85, self.settings.get("see_through", 45),
            self.set_see_through)
        look.addWidget(label("COLORS", "section"))
        colors = []
        for key, title in [("text_color", "Text..."),
                           ("orb_color", "Circle..."),
                           ("box_color", "Boxes...")]:
            colors.append(button(
                title,
                lambda k=key, t=title: self.pick_color(k, t[:-3], window)))
        look.addLayout(row(*colors, button("Reset", self.reset_colors)))
        look.addWidget(label("VOICE CIRCLE STYLE", "section"))
        styles = NoWheelCombo()
        styles.addItems(list(ORB_STYLES.values()))
        styles.setCurrentText(ORB_STYLES.get(
            self.settings.get("orb_style", "bars"), "Bars"))
        styles.currentTextChanged.connect(self.set_orb_style)
        look.addWidget(styles)
        look.addStretch()

        show = tab("Sections")
        show.addWidget(label("SHOW THESE", "section"))
        hidden = self.settings.get("hidden", [])
        for part, name in SECTIONS:
            check(show, name, part not in hidden,
                  lambda on, p=part: self.show_section(p, on))
        show.addStretch()
        window.show()

    # ---- themes and layout ----
    def save_theme(self, parent):
        name, ok = QInputDialog.getText(
            parent, "Save this look", "Name it (Gaming, School...):")
        name = name.strip()
        if not ok or not name or name == "Pick a theme...":
            return ""
        themes = self.settings.setdefault("themes", {})
        if name in themes and QMessageBox.question(
                parent, "Hivise", f"Replace {name}?") != QMessageBox.Yes:
            return ""
        try:
            themes[name] = make_theme(self.settings)
        except OSError as error:
            QMessageBox.warning(parent, "Hivise", f"Couldn't save: {error}")
            return ""
        save_settings(self.settings)
        return name

    def apply_theme(self, name):
        theme = self.settings.get("themes", {}).get(name)
        if theme is None:
            return
        use_theme(self.settings, theme)
        save_settings(self.settings)
        self.apply_look()

    def apply_look(self):
        self.picture = self.load_picture(
            self.settings.get("background", "default"))
        self.draw_backdrop()
        self.apply_colors()
        self.orb.update()

    def set_orb_style(self, name):
        self.set_option("orb_style", next(
            key for key, value in ORB_STYLES.items() if value == name))
        self.orb.update()

    def show_section(self, part, on):
        hidden = set(self.settings.get("hidden", []))
        hidden.discard(part) if on else hidden.add(part)
        self.set_option("hidden", sorted(hidden))
        self.apply_sections()

    def apply_sections(self):
        hidden = self.settings.get("hidden", [])
        for part, widgets in self.parts.items():
            for widget in widgets:
                widget.setVisible(part not in hidden)

    # ---- setup checklist ----
    def open_setup(self):
        window, layout = self.dialog("Setup checklist", 400)
        intro = label("Set these keys in each app so your voice commands "
                      "work. Tick them off as you go.", "muted")
        intro.setWordWrap(True)
        layout.addWidget(intro)
        done = set(self.settings.get("setup_done", []))

        def mark(step, on):
            done.add(step) if on else done.discard(step)
            self.set_option("setup_done", sorted(done))

        heading = None
        for step, group, text in setup_steps(self.settings["commands"]):
            if group != heading:
                heading = group
                layout.addWidget(label(group, "cardtitle"))
            box = QCheckBox(text)
            box.setChecked(step in done)
            box.toggled.connect(lambda on, s=step: mark(s, on))
            layout.addWidget(box)
        layout.addWidget(button("Close", window.close, "primary"))
        window.show()

    # ---- tray and compact mode ----
    def make_tray(self):
        if not QSystemTrayIcon.isSystemTrayAvailable():
            return
        self.tray = QSystemTrayIcon(app_icon(), self)
        menu = QMenu(self)

        def item(text, action):
            entry = menu.addAction(text)
            entry.triggered.connect(lambda checked=False: action())
            return entry

        item("Open Hivise", self.open_window)
        self.listen_item = item("Start listening", self.toggle)
        item("Compact mode", self.compact)
        menu.addSeparator()
        item("Quit Hivise", self.quit_app)
        self.tray.setContextMenu(menu)
        self.tray.setToolTip("Hivise")
        self.tray.activated.connect(self.tray_clicked)
        self.tray.show()

    def tray_clicked(self, reason):
        if reason in (QSystemTrayIcon.Trigger, QSystemTrayIcon.DoubleClick):
            self.open_window()

    def open_window(self):
        if self.mini:
            self.mini.hide()
        self.showNormal()
        self.raise_()
        self.activateWindow()

    def compact(self):
        if self.mini is None:
            self.mini = Mini(self)
        spot = self.settings.get("mini_at")
        if spot and QApplication.screenAt(QPoint(spot[0] + 64, spot[1] + 64)):
            self.mini.move(*spot)
        else:  # bottom right corner
            screen = QApplication.primaryScreen().availableGeometry()
            self.mini.move(screen.right() - 150, screen.bottom() - 150)
        self.hide()
        self.mini.show()

    def quit_app(self):
        self.quitting = True
        self.close()

    def change_startup(self, on, parent):
        try:
            set_startup(on)
        except OSError as error:
            QMessageBox.warning(parent, "Hivise",
                                f"Windows wouldn't allow that: {error}")

    # ---- colors ----
    def color(self, key):
        value = str(self.settings.get(key, ""))
        return value if re.fullmatch("#[0-9a-fA-F]{6}", value) else THEME[key]

    def apply_colors(self):
        text = self.color("text_color")
        soft = mix(text, "#808599", 0.35)  # for the less important text
        # only the main page, so settings stay readable whatever you pick
        self.scroller.widget().setStyleSheet(
            f"QWidget {{ color: {text}; }}"
            f"QLabel#muted, QLabel#section, QHeaderView::section "
            f"{{ color: {soft}; }}")
        self.scroller.widget().update()

    def set_color(self, key, value):
        self.settings[key] = value
        save_settings(self.settings)
        self.apply_colors()

    def pick_color(self, key, title, parent):
        chosen = QColorDialog.getColor(QColor(self.color(key)), parent, title)
        if chosen.isValid():
            self.set_color(key, chosen.name())

    def reset_colors(self):
        for key in THEME:
            self.settings.pop(key, None)
        save_settings(self.settings)
        self.apply_colors()

    # ---- backups ----
    def save_backup(self, parent):
        path, _ = QFileDialog.getSaveFileName(
            parent, "Save a backup",
            os.path.join(os.path.expanduser("~"), "Hivise backup.json"),
            "Hivise backup (*.json)")
        if not path:
            return
        try:
            write_backup(path, self.settings)
        except OSError as error:
            QMessageBox.warning(parent, "Hivise", f"Couldn't save: {error}")
            return
        QMessageBox.information(parent, "Hivise", "Backup saved.")

    def restore_backup(self, parent):
        path, _ = QFileDialog.getOpenFileName(
            parent, "Restore a backup", os.path.expanduser("~"),
            "Hivise backup (*.json)")
        if not path or QMessageBox.question(
                parent, "Hivise", "Replace your current commands, routines "
                "and settings with this backup?") != QMessageBox.Yes:
            return
        try:
            read_backup(path)
        except (ValueError, OSError) as error:
            QMessageBox.warning(parent, "Hivise", str(error))
            return
        self.reload_settings()
        parent.close()
        QMessageBox.information(self, "Hivise", "Backup restored.")

    def reload_settings(self):
        listening = bool(self.stop_flag)
        self.stop()
        self.silence()
        self.settings = load_settings()
        if self.settings["name"] not in NAMES:
            self.settings["name"] = "Hivise"
        # update the controls without them saving over what we just loaded
        for widget in (self.names, self.sound, self.auto):
            widget.blockSignals(True)
        self.names.setCurrentText(self.settings["name"])
        self.sound.setChecked(self.settings["sound"])
        self.auto.setChecked(self.settings["auto_start"])
        for widget in (self.names, self.sound, self.auto):
            widget.blockSignals(False)
        self.hint.setText(
            f'Say "{self.settings["name"]}" followed by a command')
        self.alerts = [a for a in self.settings.get("alerts", [])
                       if a["when"] > time.time()]
        self.apply_voice()
        self.apply_sections()
        self.apply_look()
        self.clear_form()
        self.refresh()
        self.draw_routines()
        if listening:
            self.start()

    # ---- start / stop ----
    def toggle(self):
        if self.stop_flag:
            self.stop()
        else:
            self.start()

    def start(self):
        self.stop_flag = threading.Event()
        self.paint_button("Stop", "stop")
        self.set_status("Loading...", YELLOW)
        threading.Thread(
            target=self.listen,
            args=(self.stop_flag, dict(self.settings["commands"])),
            daemon=True).start()

    def stop(self):
        sticky.release()  # never leave a key stuck
        self.level = 0.0
        self.asleep = False
        self.awaiting_until = 0.0
        if self.stop_flag:
            self.stop_flag.set()
            self.stop_flag = None
        self.paint_button("Start listening", "start")
        self.set_status("Stopped", MUTED)

    def paint_button(self, text, kind):
        if self.tray:
            self.listen_item.setText(
                "Stop listening" if kind == "stop" else text)
        self.button.setText(text)
        self.button.setObjectName(kind)
        self.button.style().unpolish(self.button)
        self.button.style().polish(self.button)

    def set_status(self, text, color):
        self.status.setText(text)
        self.dot.setStyleSheet(f"color: {color};")

    def check_messages(self):
        while not self.messages.empty():
            sender, kind, text = self.messages.get()
            if sender is not TYPED and sender is not self.stop_flag:
                continue  # left over from before Stop was clicked
            if kind == "status":
                self.set_status(text, GREEN)
            elif kind == "sleep":
                self.set_status(text, YELLOW)
            elif kind == "help":
                self.show_help()
            elif kind == "log":
                self.log.setText(text)
            elif kind == "history":
                self.add_history(text)
            elif kind == "fail":
                self.fail_history(text)
            elif kind == "add":
                self.alerts.append(text)
                self.save_alerts()
            elif kind == "cancel":
                self.alerts = [a for a in self.alerts if a["kind"] != text]
                self.save_alerts()
                self.silence()
            elif kind == "silence":
                self.silence()
            else:
                self.stop()
                QMessageBox.critical(self, "Hivise",
                                     f"Hivise stopped:\n{text}")

    # ---- timers and alarms ----
    def alert_command(self, code, tell, speak=None):
        speak = speak or globals()["speak"]
        # Called by the listener; the window does the actual changes
        kind, _, detail = code.partition(":")
        if kind == "timer":
            seconds = int(detail)
            tell("add", {"kind": "Timer", "when": time.time() + seconds})
            speak(f"Timer set for {length_text(seconds)}.")
        elif kind == "alarm":
            hour, minute, ampm = detail.split(":")
            when = next_time(int(hour), int(minute), ampm).timestamp()
            tell("add", {"kind": "Alarm", "when": when})
            speak(f"Alarm set for {clock(when)}.")
        elif kind == "cancel":
            tell("cancel", detail.title())
            speak(f"{detail.title()} cancelled.")
        else:
            tell("silence", "")

    def save_alerts(self):
        self.settings["alerts"] = self.alerts
        save_settings(self.settings)

    def remove_alert(self, alert):
        if alert in self.alerts:
            self.alerts.remove(alert)
            self.save_alerts()

    def silence(self):
        if self.ringing:
            self.ringing.set()
            self.ringing = None

    def ring(self, stop, text):
        tone = make_alarm_tone()
        for _ in range(20):  # gives up after about two minutes
            if stop.is_set():
                break
            winsound.PlaySound(tone, winsound.SND_MEMORY)
            if not stop.is_set():
                speak(text)
            stop.wait(4)
        stop.set()

    def draw_alerts(self):
        # each line is its own widget, so clearing the box is easy
        clear_layout(self.alert_box)
        self.alert_labels = []

        def line(text, action_text, action):
            holder = QWidget()
            layout = QHBoxLayout(holder)
            layout.setContentsMargins(0, 0, 0, 0)
            text_label = label(text, "big")
            layout.addWidget(text_label)
            layout.addStretch()
            layout.addWidget(button(action_text, action))
            self.alert_box.addWidget(holder)
            return text_label

        if self.ringing:
            line(self.ring_text, "Stop", self.silence)
        for alert in sorted(self.alerts, key=lambda a: a["when"]):
            text_label = line("", "✕",
                              lambda a=alert: self.remove_alert(a))
            self.alert_labels.append((text_label, alert))

    def tick(self):
        now = time.time()
        for alert in [a for a in self.alerts if a["when"] <= now]:
            self.remove_alert(alert)
            self.silence()
            self.ring_text = f"{alert['kind']} done"
            self.ringing = threading.Event()
            threading.Thread(target=self.ring, daemon=True,
                             args=(self.ringing, self.ring_text)).start()
        if self.ringing and self.ringing.is_set():
            self.ringing = None
        state = (bool(self.ringing), self.ring_text,
                 [(a["kind"], a["when"]) for a in self.alerts])
        if state != self.shown:
            self.shown = state
            self.draw_alerts()
        for text_label, alert in self.alert_labels:
            left = countdown(alert["when"] - now)
            if alert["kind"] == "Alarm":
                text_label.setText(
                    f"Alarm {clock(alert['when'])}  (in {left})")
            else:
                text_label.setText(f"{alert['kind']}  {left}")

    # ---- commands drop-down ----
    def toggle_commands(self):
        self.commands_open = not self.commands_open
        arrow = "▾" if self.commands_open else "▸"
        self.tile.setText(f"{arrow}  Commands")
        self.slide.stop()
        if self.commands_open:
            self.section.setMaximumHeight(0)
            self.section.setVisible(True)
            self.slide.setStartValue(0)
            self.slide.setEndValue(self.section.sizeHint().height())
        else:
            self.slide.setStartValue(self.section.height())
            self.slide.setEndValue(0)
        self.slide.start()

    def toggle_history(self):
        self.history_open = not self.history_open
        arrow = "\u25BE" if self.history_open else "\u25B8"
        self.history_tile.setText(f"{arrow}  History")
        self.history_slide.stop()
        if self.history_open:
            self.history_section.setMaximumHeight(0)
            self.history_section.setVisible(True)
            self.history_slide.setStartValue(0)
            self.history_slide.setEndValue(
                self.history_section.sizeHint().height())
        else:
            self.history_slide.setStartValue(self.history_section.height())
            self.history_slide.setEndValue(0)
        self.history_slide.start()

    def history_slide_done(self):
        if not self.history_open:
            self.history_section.setVisible(False)
        self.history_section.setMaximumHeight(16777215)

    def add_history(self, entry):
        entry = {"when": time.time(), "say": str(entry.get("say", "")),
                 "how": entry.get("how", "voice"),
                 "does": str(entry.get("does", "")),
                 "fail": entry.get("fail", "")}
        self.history = (self.history + [entry])[-HISTORY_LIMIT:]
        save_history(self.history)
        self.draw_history()

    def fail_history(self, problem):
        if self.history:  # the command that just ran didn't work
            self.history[-1]["fail"] = problem
            save_history(self.history)
            self.draw_history()

    def clear_history(self):
        self.history = []
        save_history(self.history)
        self.draw_history()

    def draw_history(self):
        clear_layout(self.history_cards)
        if not self.history:
            self.history_cards.addWidget(label(
                "Nothing yet. Commands you say or type show up here.",
                "muted"))
        for entry in reversed(self.history):  # newest first
            how = "typed" if entry.get("how") == "typed" else "said"
            fail = entry.get("fail", "")
            detail = f"{when_text(entry['when'])}  \u00b7  {how}"
            if fail:
                detail += f"  \u00b7  {fail}"
            elif entry["does"]:
                detail += f"  \u00b7  {entry['does']}"
            self.history_cards.addWidget(command_row(
                "\u26A0\uFE0F" if fail else "\u2705",
                entry["say"].title() if entry["say"][:1] != "(" else
                entry["say"], detail))

    def slide_done(self):
        if not self.commands_open:
            self.section.setVisible(False)
            self.scroller.verticalScrollBar().setValue(0)
        self.section.setMaximumHeight(16777215)  # no limit again

    def show_help(self):  # "what can i say"
        self.open_window()
        for box in self.parts["commands"]:
            box.setVisible(True)  # even if you've hidden it
        if not self.commands_open:
            self.toggle_commands()

    def refresh(self):
        clear_layout(self.cards)
        self.shown_cards = []  # (title, small print) of what's listed
        mine = self.settings["commands"]
        rows = []
        for say, code in mine.items():
            icon, title, detail = command_card(say, code, self.app_list)
            rows.append(("Your commands", icon, title, detail, say))
        for kind, say, does in cheat_sheet(self.settings):
            if kind != "Your commands" or say not in mine:
                rows.append((kind, GROUP_ICONS.get(kind, "\U0001F4AC"), does,
                             f"Say \u201c{say}\u201d", None))
        rows.sort(key=lambda r: r[0] != "Your commands")  # keeps order
        group = None
        for kind, icon, title, detail, say in rows:
            if not matches(self.search.text(), kind, title, detail,
                           mine.get(say, "")):
                continue
            if kind != group:
                group = kind
                self.cards.addWidget(label(kind.upper(), "section"))
            self.shown_cards.append((title, detail))
            self.cards.addWidget(command_row(
                icon, title, detail,
                (lambda w=say: self.pick(w)) if say else None,
                (lambda w=say: self.remove(w)) if say else None))

    def kind_id(self):
        return next(k for k, name, _ in KINDS
                    if name == self.kind.currentText())

    def show_kind(self):
        """Show the right box for what's picked in the list."""
        kind = self.kind_id()
        hint = next(h for k, _, h in KINDS if k == kind)
        self.value.setPlaceholderText(hint)
        self.value.setVisible(bool(hint))
        self.value.setText("")
        self.choice.clear()
        self.choices = {}  # shown name -> what gets saved
        if kind == "open":
            for code, name in sorted(self.installed().items(),
                                     key=lambda a: a[1].lower()):
                self.choices.setdefault(name, code)
        elif kind == "volume":
            self.choices = {"Turn it up": "up", "Turn it down": "down"}
        self.choice.addItems(list(self.choices))
        self.choice.setVisible(kind in ("open", "volume"))
        self.word.setPlaceholderText(
            f"What you'll say, like \u201c{SAY_HINTS[kind]}\u201d")

    def installed(self):
        if self.app_list is None:
            self.app_list = dict(start_apps())
            self.app_list.update(installed_games())
        return self.app_list

    def clear_form(self):
        self.editing = None
        self.form_title.setText("ADD A COMMAND")
        self.save_button.setText("Add command")
        self.cancel_button.setVisible(False)
        self.kind.setCurrentText(KINDS[0][1])
        self.show_kind()
        self.word.setText("")

    def fill_form(self, word, code):
        kind, value = split_command(code)
        self.kind.setCurrentText(next(n for k, n, _ in KINDS if k == kind))
        self.show_kind()
        if kind in ("open", "volume"):
            name = next((n for n, v in self.choices.items() if v == value),
                        None)
            if name is None:  # something not installed, or "up:20"
                name = value
                self.choices[name] = value
                self.choice.addItems([name])
            self.choice.setCurrentText(name)
        else:
            self.value.setText(value)
        self.word.setText(word)

    def pick(self, word):
        code = self.settings["commands"].get(word)
        if code is None:
            return
        self.fill_form(word, code)
        self.editing = word
        self.form_title.setText(f"CHANGING \u201c{word.upper()}\u201d")
        self.save_button.setText("Save changes")
        self.cancel_button.setVisible(True)
        self.scroller.ensureWidgetVisible(self.word)

    def add(self):
        kind = self.kind_id()
        word = " ".join(self.word.text().lower().split())
        if kind in ("open", "volume"):
            value = self.choices.get(self.choice.currentText(), "")
        else:
            value = self.value.text()
        try:
            code = make_command(kind, value)
        except ValueError as problem:
            QMessageBox.information(self, "Hivise", str(problem))
            return
        if not word:
            QMessageBox.information(self, "Hivise",
                                    "Type what you'll say to use it.")
            return
        commands = self.settings["commands"]
        if self.editing and self.editing != word:
            commands.pop(self.editing, None)  # renamed
        commands[word] = code
        self.clear_form()
        self.commands_changed()

    def remove(self, word):
        if QMessageBox.question(
                self, "Hivise",
                f"Delete \u201c{word}\u201d?") != QMessageBox.Yes:
            return
        self.settings["commands"].pop(word, None)
        if self.editing == word:
            self.clear_form()
        self.commands_changed()

    def commands_changed(self):
        save_settings(self.settings)
        self.refresh()
        if self.stop_flag:  # restart so the new list is used
            self.stop()
            self.start()

    # ---- sound and mic ----
    def apply_voice(self):
        global talk_back
        talk_back = bool(self.settings.get("talk_back", True))

    def set_option(self, key, value):
        self.settings[key] = value
        save_settings(self.settings)

    def set_talk_back(self, on):
        self.set_option("talk_back", on)
        self.apply_voice()

    def set_mic(self, name, usual):
        self.set_option("mic", "" if name == usual else name)
        if self.stop_flag:  # restart on the new microphone
            self.stop()
            self.start()

    def test_chime(self):
        threading.Thread(target=play_chime, args=(self.settings,),
                         daemon=True).start()

    def save_options(self):
        self.settings["sound"] = self.sound.isChecked()
        self.settings["auto_start"] = self.auto.isChecked()
        save_settings(self.settings)

    def change_name(self, name):
        self.settings["name"] = name
        save_settings(self.settings)
        self.hint.setText(f'Say "{name}" followed by a command')
        if self.stop_flag:  # restart so it listens for the new name
            self.stop()
            self.start()

    # ---- routines ----
    def draw_routines(self):
        clear_layout(self.routine_grid)
        entries = [("▶  " + name, lambda n=name: self.press_routine(n))
                   for name in self.settings["routines"]]
        entries.append(("✎  Edit routines", self.edit_routines))
        for i, (text, action) in enumerate(entries):
            self.routine_grid.addWidget(button(text, action), i // 3, i % 3)

    def press_routine(self, name):
        # Works even when not listening
        self.log.setText(f"Starting {name}...")
        self.routine_done = None

        def work():
            self.routine_done = routine_result(
                name, self.settings["routines"].get(name))

        threading.Thread(target=work, daemon=True).start()
        self.watch_routine()

    def watch_routine(self):
        if self.routine_done is None:
            QTimer.singleShot(200, self.watch_routine)
        else:
            self.log.setText(self.routine_done)

    def edit_routines(self):
        window, layout = self.dialog("Edit routines", 430)
        new = "(new routine)"
        picker = QComboBox()
        fields = {key: QLineEdit()
                  for key in ("name", "say", "apps", "websites", "keep",
                              "quit")}

        def entry(key, title):
            layout.addWidget(label(title, "section"))
            layout.addWidget(fields[key])

        def split(text):
            return [part.strip() for part in text.split(",") if part.strip()]

        layout.addWidget(label("ROUTINE", "section"))
        layout.addWidget(picker)
        entry("name", "NAME")
        entry("say", "WHAT YOU SAY (separate with commas)")
        entry("apps", "APPS TO OPEN (separate with commas)")
        apps = QComboBox()
        apps.addItems(sorted(start_apps().values(), key=str.lower))

        def add_app():
            have = split(fields["apps"].text())
            if apps.currentText() and apps.currentText() not in have:
                fields["apps"].setText(", ".join(have + [apps.currentText()]))

        app_row = QHBoxLayout()
        app_row.addWidget(apps, 1)
        app_row.addWidget(button("Add app", add_app))
        layout.addLayout(app_row)
        entry("websites", "WEBSITES TO OPEN (separate with spaces)")
        close_others = QCheckBox("Close other windows first")
        keep_games = QCheckBox("Leave a running game open")
        layout.addWidget(close_others)
        layout.addWidget(keep_games)
        entry("quit", "QUIT THESE PROGRAMS FIRST (like lghub.exe)")
        layout.addWidget(label("LIGHTS (needs OpenRGB)", "section"))
        light_pick = QComboBox()
        light_pick.addItems(["No change", "Off"] + [
            c.title() for c in COLORS if c != "off"])
        layout.addWidget(light_pick)
        entry("keep", "KEEP OPEN WHEN CLOSING (Hivise always stays)")

        def load():
            name = picker.currentText()
            routine = self.settings["routines"].get(name, {})
            fields["name"].setText("" if name == new else name)
            for key in ("say", "apps", "keep", "quit"):
                fields[key].setText(", ".join(routine.get(key, [])))
            fields["websites"].setText(" ".join(routine.get("websites", [])))
            if name == new:
                fields["keep"].setText("claude")
            close_others.setChecked(routine.get("close_others", False))
            keep_games.setChecked(routine.get("keep_games", True))
            light_pick.setCurrentText(
                routine.get("lights", "").title() or "No change")

        def show(name):
            picker.blockSignals(True)
            picker.clear()
            picker.addItems(list(self.settings["routines"]) + [new])
            picker.setCurrentText(name)
            picker.blockSignals(False)
            load()

        def changed():
            save_settings(self.settings)
            self.draw_routines()
            self.refresh()
            if self.stop_flag:  # restart so the new phrases are heard
                self.stop()
                self.start()

        def save():
            name = fields["name"].text().strip()
            says = [" ".join(p.lower().split())
                    for p in split(fields["say"].text())]
            if not name or not says or name == new:
                QMessageBox.information(
                    window, "Hivise", "Give it a name and something to say.")
                return
            if self.model is not None:
                odd = [w for p in says for w in p.split()
                       if w != "lets" and not self.known(w)]
                if odd:
                    QMessageBox.warning(
                        window, "Hivise", "I can't hear these words: "
                        f"{', '.join(odd)}\nUse real English words.")
                    return
            routines = self.settings["routines"]
            old = picker.currentText()
            if old != name:
                routines.pop(old, None)  # renamed
            routines[name] = {
                "say": says,
                "apps": split(fields["apps"].text()),
                "websites": [u if "://" in u else "https://" + u
                             for u in fields["websites"].text().split()],
                "close_others": close_others.isChecked(),
                "keep": split(fields["keep"].text()),
                "keep_games": keep_games.isChecked(),
                "quit": [p.lower() for p in split(fields["quit"].text())],
                "lights": ("" if light_pick.currentText() == "No change"
                           else light_pick.currentText().lower()),
            }
            changed()
            show(name)

        def delete():
            name = picker.currentText()
            if name in self.settings["routines"] and QMessageBox.question(
                    window, "Hivise", f"Delete {name}?") == QMessageBox.Yes:
                del self.settings["routines"][name]
                changed()
                show(new)

        layout.addLayout(row(button("Save", save, "primary"), None,
                             button("Delete", delete)))
        picker.currentTextChanged.connect(lambda _: load())
        show(next(iter(self.settings["routines"]), new))
        window.show()

    # ---- games and apps ----
    def known(self, word):
        return self.model.vosk_model_find_word(word) >= 0

    def show_games(self):
        games = installed_games()
        apps = start_apps()
        if not games and not apps:
            QMessageBox.information(self, "Hivise", "No games or apps found.")
            return
        if self.model is None:
            QMessageBox.information(
                self, "Hivise", "Click Start listening first, then try again.")
            return
        phrases = game_phrases(games, self.known)
        for phrase, code in open_phrases(apps, self.known).items():
            phrases.setdefault(phrase, code)
        games.update(apps)
        rows = []
        for app, name in sorted(games.items(), key=lambda g: g[1].lower()):
            mine = [p for p, a in phrases.items() if a == app]
            say = min(mine, key=len) if mine else "add a nickname"
            rows.append((app, name, say))

        window, layout = self.dialog("Your games and apps", 640)
        window.resize(640, 520)
        search = search_box()
        table = make_table(["Name", "Say"])

        def fill():
            table.clear()
            for app, name, say in rows:
                if matches(search.text(), name, say):
                    add_row(table, [name, say], app)

        def use(item):
            if not self.commands_open:
                self.toggle_commands()
            self.clear_form()
            code = item.data(0, Qt.UserRole)
            self.fill_form("open ", code)

        search.textChanged.connect(lambda _: fill())
        table.itemDoubleClicked.connect(lambda item, _: use(item))
        layout.addWidget(search)
        layout.addWidget(table)
        layout.addWidget(label(
            "Double-click one to give it your own nickname.", "muted"))
        fill()
        window.show()

    # ---- listening (runs in the background) ----
    def build_commands(self, commands, known):
        """Everything you can say or type -> what it does."""
        games = game_phrases(installed_games(), known)
        # Your own commands win over automatic game names
        for phrase, app in games.items():
            commands.setdefault(phrase, app)
            commands.setdefault("close " + phrase[5:], "closegame:" + app)
        for phrase, code in open_phrases(start_apps(), known).items():
            commands.setdefault(phrase, code)
        for phrase, code in app_phrases(known).items():
            commands.setdefault(phrase, code)
        for phrase, code in volume_phrases().items():
            commands.setdefault(phrase, code)
        # Anyone you can call, you can also message
        for phrase, code in list(commands.items()):
            if code.startswith(("call:", "group:")):
                say = phrase[5:] if phrase.startswith("call ") else phrase
                commands.setdefault("message " + say, "msg:" + code)
        for phrase, code in light_phrases().items():
            commands.setdefault(phrase, code)
        for phrase, code in routine_phrases(
                self.settings["routines"]).items():
            commands.setdefault(phrase, code)
        for phrase, code in alarm_phrases().items():
            commands.setdefault(phrase, code)
        for phrase, code in reply_phrases().items():
            commands.setdefault(phrase, code)
        for name, url in WEBSITES.items():
            if all(map(known, name.split())):
                commands.setdefault("open " + name, "web:" + url)
        commands.setdefault("spell", "spell:")
        commands.setdefault("spelling", "spell:")
        commands.setdefault("google", "google:")
        commands.setdefault("search", "google:")
        for phrase in ("lock computer", "lock p c"):
            commands.setdefault(phrase, "lock:")
        commands["what can i say"] = "help:"
        commands["stick keys"] = "stick:"
        for phrase in ("unstick keys", "release keys"):
            if all(map(known, phrase.split())):
                commands[phrase] = "unstick:"
        commands["go to sleep"] = "sleep:"
        commands["wake up"] = "wake:"
        return commands

    def listen(self, stop, commands):
        # Runs in the background so the window stays responsive
        def tell(kind, text):
            self.messages.put((stop, kind, text))

        try:
            if self.model is None:
                self.model = Model(lang="en-us")
            commands = self.build_commands(commands, self.known)
            spellings = NAMES[self.settings["name"]]
            wake = next((w for w in spellings
                         if all(map(self.known, w.split()))), spellings[0])
            asleep = False
            named = [f"{wake} {word}" for word in commands]
            phrases = [wake] + named + ["[unk]"]
            recognizer = KaldiRecognizer(self.model, RATE, json.dumps(phrases))
            # used after you say just the name: no name needed this time
            follow = KaldiRecognizer(self.model, RATE, json.dumps(
                list(commands) + named + ["[unk]"]))
            until = 0  # when to stop waiting for that command
            talking = False
            audio = queue.Queue()

            def on_audio(data, frames, time_info, status):
                chunk = bytes(data)
                audio.put(chunk)
                self.level = mic_level(chunk)

            self.asleep = False
            stream, fell_back = open_mic(
                self.settings.get("mic", ""), on_audio)
            with stream:
                tell("status", "Listening")
                if fell_back:
                    tell("log", "Your chosen mic isn't there, "
                         "using the usual one")
                while not stop.is_set():
                    if until and time.time() > until and not talking:
                        until = self.awaiting_until = 0
                        recognizer.Reset()
                        tell("log", "I didn't catch a command")
                        tell("history", {"say": "(just the name)",
                                         "how": "voice", "does": "",
                                         "fail": "No command followed"})
                    try:
                        data = audio.get(timeout=0.2)
                    except queue.Empty:
                        continue
                    active = follow if until else recognizer
                    if not active.AcceptWaveform(data):
                        # a guess at what you're still in the middle of saying
                        so_far = json.loads(
                            active.PartialResult()).get("partial", "")
                        if until:
                            # don't cut you off mid-command (up to 4s more)
                            talking = (so_far not in ("", "[unk]")
                                       and time.time() < until + 4)
                        elif so_far.startswith(wake):
                            self.heard_at = time.time()
                        continue
                    heard = json.loads(active.Result()).get("text", "")
                    heard = heard.removesuffix(" [unk]")
                    talking = False
                    if until:
                        word = heard.removeprefix(wake + " ")
                        if word not in commands:
                            continue  # keep waiting
                        until = self.awaiting_until = 0
                        recognizer.Reset()
                    elif heard == wake:
                        # just the name: knock, then wait for the command
                        self.heard_at = time.time()
                        tell("log", "Yes?")
                        if self.settings["sound"] and not asleep:
                            play_chime(self.settings)
                        while not audio.empty():
                            audio.get()  # don't listen to the knock
                        follow.Reset()
                        until = self.awaiting_until = time.time() + 5
                        continue
                    elif heard.startswith(wake + " "):
                        word = heard[len(wake) + 1:]
                    else:
                        continue
                    self.heard_at = time.time()
                    if commands.get(word, "").startswith("time:"):
                        recognizer.Reset()
                    if word not in commands or stop.is_set():
                        continue
                    if commands[word] == "unstick:":  # works even asleep
                        sticky.release()
                    if commands[word] in ("sleep:", "wake:"):
                        sticky.release()
                        asleep = self.asleep = commands[word] == "sleep:"
                        tell("sleep" if asleep else "status",
                             "Sleeping" if asleep else "Listening")
                        tell("log", word)
                        speak("Going to sleep." if asleep else "I'm awake.")
                        while not audio.empty():
                            audio.get()  # skip what the mic heard of that
                        recognizer.Reset()
                        continue
                    # While asleep, only a ringing alarm can be stopped
                    if asleep and commands[word] not in ("silence:", "unstick:"):
                        continue
                    tell("log", word)
                    code = commands[word]
                    tell("history", {"say": word, "how": "voice",
                                     "does": what_it_does(code)})
                    if code.startswith("msg:"):
                        sent = self.take_message(code[4:], audio, stop, tell)
                        recognizer.Reset()
                        if not sent:
                            continue
                    elif code == "google:":
                        found = self.google(audio, stop, tell)
                        recognizer.Reset()
                        if not found:
                            continue
                    elif code == "spell:":
                        spelled = self.spell(audio, stop, tell)
                        recognizer.Reset()
                        if not spelled:
                            continue
                    elif code == "time:":
                        now = "It's " + time.strftime("%I:%M %p").lstrip("0")
                        tell("log", now)
                        speak(now)
                        while not audio.empty():
                            audio.get()  # skip what the mic heard of that
                        continue
                    elif code.startswith(
                            ("timer:", "alarm:", "cancel:", "silence:")):
                        self.alert_command(code, tell)
                        if not talk_back and self.settings["sound"]:
                            play_chime(self.settings)  # so you know it worked
                        while not audio.empty():
                            audio.get()  # skip what the mic heard of that
                        recognizer.Reset()
                        continue
                    elif code == "stick:":
                        if not sticky.stick():
                            tell("log", "Hold a key first")
                            continue
                    elif code == "unstick:":
                        pass  # already released above
                    elif not self.perform(code, tell):
                        continue
                    if self.settings["sound"]:
                        play_chime(self.settings)
        except Exception as error:
            tell("error", str(error))

    def perform(self, code, tell):
        """Do one command. Returns False if it didn't work."""
        problem = None
        if code == ANSWER:
            if not answer_call():
                problem = "Couldn't switch to Discord"
        elif code.startswith(("close:", "closegame:")):
            problem = close(code)
        elif code.startswith(("call:", "group:")):
            if not call_chat(search_for(code)):
                problem = "Couldn't switch to Discord"
        elif code.startswith("lights:"):
            problem = lights(code[7:])
        elif code == "help:":
            tell("help", "")
        elif code == "lock:":
            sticky.release()
            ctypes.windll.user32.LockWorkStation()
        elif code.startswith("routine:"):
            name = code[8:]
            tell("log", routine_result(
                name, self.settings["routines"].get(name)))
        elif code.startswith("volume:"):
            if not spotify_volume(code[7:]):
                problem = "Play something in Spotify first"
        elif code.startswith("web:"):
            os.startfile(code[4:])  # your default browser
        elif code.startswith("app:"):
            os.startfile("shell:AppsFolder\\" + code[4:])
        elif code.startswith(("steam:", "epic:")):
            if not launch(code):
                problem = "That game isn't installed"
        else:
            press(code)
        if problem:
            tell("log", problem)
            tell("fail", problem)
        return not problem

    # ---- typed commands ----
    def type_command(self):
        text = self.typed.text().strip()
        if not text:
            return
        self.typed.clear()
        self.log.setText(f"Typed: {text}")
        threading.Thread(target=self.run_typed, args=(text,),
                         daemon=True).start()

    def run_typed(self, text):
        def tell(kind, message):
            self.messages.put((TYPED, kind, message))

        try:
            time.sleep(0.3)  # let go of Enter before any keys are pressed
            text = drop_wake_name(text)
            kind, _, rest = text.partition(" ")
            if kind.lower() in ("google", "search") and rest.strip():
                tell("history", {"say": "google", "how": "typed",
                                 "does": "Searched Google"})
                os.startfile("https://www.google.com/search?q="
                             + quote_plus(rest.strip()))
                return
            if kind.lower() in ("spell", "spelling") and rest.strip():
                trace(f"typed spell: {rest!r}")
                tell("history", {"say": "spell", "how": "typed",
                                 "does": "Spelled a word"})
                shown, said = spelling_answer(rest)
                tell("log", shown or "Type a word to spell")
                if shown:
                    speak_windows(said)
                return
            commands = self.build_commands(
                dict(self.settings["commands"]), lambda word: True)
            if kind.lower() == "message":
                tell("history", {"say": "message", "how": "typed",
                                 "does": "Sent a message"})
                self.type_message(text, commands, tell)
                return
            word = next((w for w in typed_forms(text) if w in commands), None)
            if word is None:
                tell("log", f"I don't know \"{text}\"")
                tell("history", {"say": text, "how": "typed", "does": "",
                                 "fail": "Not a command I know"})
                return
            code = commands[word]
            tell("history", {"say": word, "how": "typed",
                             "does": what_it_does(code)})
            if code == "time:":
                tell("log", "It's " + time.strftime("%I:%M %p").lstrip("0"))
            elif code.startswith(("timer:", "alarm:", "cancel:", "silence:")):
                # typing is for being quiet, so show instead of speak
                self.alert_command(code, tell, lambda m: tell("log", m))
            elif code == "unstick:":
                sticky.release()
            elif code in ("stick:", "sleep:", "wake:", "google:"):
                tell("log", "Type \"google something\" to search"
                     if code == "google:" else "That one only works by voice")
            else:
                self.perform(code, tell)
        except Exception as error:
            tell("log", f"That didn't work: {error}")

    def type_message(self, text, commands, tell):
        """ "message lime are you on?" sends exactly what you typed."""
        names = sorted((p for p, c in commands.items() if c.startswith("msg:")),
                       key=len, reverse=True)
        for phrase in names:
            rest = text[len(phrase):]
            if text.lower().startswith(phrase) and rest[:1] in (" ", ":", ","):
                message = rest.lstrip(" :,")
                if not message:
                    break
                if message_chat(search_for(commands[phrase][4:]), message):
                    tell("log", f"Sent: {message}")
                else:
                    tell("log", "Couldn't switch to Discord")
                return
        tell("log", "Type: message, then their name, then your message")

    def next_phrase(self, audio, stop, recognizer):
        """Wait up to 20 seconds for the next thing you say."""
        while not audio.empty():
            audio.get()  # ignore the knock and the read-back
        deadline = time.time() + 20
        while time.time() < deadline and not stop.is_set():
            try:
                data = audio.get(timeout=0.2)
            except queue.Empty:
                continue
            if recognizer.AcceptWaveform(data):
                text = json.loads(recognizer.Result()).get("text", "")
                text = text.replace("[unk]", "").strip()
                if text not in ("", "huh"):
                    return text
        return ""

    def take_message(self, target, audio, stop, tell):
        tell("log", "Say your message now")
        play_chime(self.settings)
        # No word list here, so you can say anything
        text = self.next_phrase(
            audio, stop, KaldiRecognizer(self.model, RATE))
        if not text or text == "cancel":
            tell("log", "Message cancelled")
            return False
        text = text[0].upper() + text[1:]
        tell("log", f"Send or cancel? {text}")
        speak(f"{text}. Send or cancel?", always=True)
        answer = self.next_phrase(audio, stop, KaldiRecognizer(
            self.model, RATE, json.dumps(["send", "cancel", "[unk]"])))
        if answer != "send" or stop.is_set():
            tell("log", "Message cancelled")
            speak("Cancelled", always=True)
            return False
        if not message_chat(search_for(target), text):
            tell("log", "Couldn't switch to Discord")
            return False
        tell("log", f"Sent: {text}")
        return True

    def spell(self, audio, stop, tell):
        trace("spell: started")
        tell("log", "Which word should I spell?")
        play_chime(self.settings)
        text = self.next_phrase(
            audio, stop, KaldiRecognizer(self.model, RATE))
        trace(f"spell: heard {text!r}")
        if not text or text == "cancel" or stop.is_set():
            tell("log", "Spelling cancelled")
            return False
        try:
            shown, said = spelling_answer(text)
            tell("log", shown)
            speak_windows(said)  # Danny crashes on letters
        except Exception as error:
            tell("log", f"Couldn't spell that: {error}")
            return False
        return True

    def google(self, audio, stop, tell):
        tell("log", "What should I search for?")
        play_chime(self.settings)
        text = self.next_phrase(
            audio, stop, KaldiRecognizer(self.model, RATE))
        if not text or text == "cancel" or stop.is_set():
            tell("log", "Search cancelled")
            return False
        tell("log", f"Googled: {text}")
        # Opens in your default browser
        os.startfile("https://www.google.com/search?q=" + quote_plus(text))
        return True

    def closeEvent(self, event):
        if (self.tray and not self.quitting
                and self.settings.get("tray", True)):
            event.ignore()
            self.hide()
            if not self.settings.get("tray_told"):
                self.tray.showMessage(
                    "Hivise is still running", "It's down by the clock. "
                    "Right-click its icon to quit.")
                self.set_option("tray_told", True)
            return
        self.quitting = True
        self.silence()
        self.stop()
        if self.tray:
            self.tray.hide()
        if self.mini:
            self.mini.hide()
        event.accept()
        QTimer.singleShot(0, QApplication.quit)


def dark_title_bar(window):
    try:
        on = ctypes.c_int(1)
        ctypes.windll.dwmapi.DwmSetWindowAttribute(
            wintypes.HWND(int(window.winId())), 20, ctypes.byref(on),
            ctypes.sizeof(on))
    except Exception:
        pass  # only cosmetic


# The app icon, stored as text like the background
APP_ICON = """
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
AAAAAElFTkSuQmCC
"""


def app_icon():
    picture = QPixmap()
    picture.loadFromData(base64.b64decode(APP_ICON))
    return QIcon(picture)


# A white tick, saved to a file because Qt styles can only load files
CHECK_MARK = """
iVBORw0KGgoAAAANSUhEUgAAACAAAAAgCAYAAABzenr0AAABs0lEQVR4Xu2VsUoDURBF50
VtBfULBCvBUsQ++BtWkkoQ/BArRcwv+AeClWBhpWBvY6dWWiQmOTLrTBjCRnbXTQTZC49d
wsveO/fdNyPSoMF/BtACFv6kRiA5cXyfC7xqYAfoKKm5MRY1MxiRWr8G3PONs7m4oVYDi1
bxlZH37HkNrNqesROtmq1opZQGwLmItEVkIDLm6ItIT0Rmcwyh8o5VrEJ0Ke6AZXOmfgGB
vG2En8DQ1iuw7kEs5XiRexwSvwW8BGIVMAJ2jbxcP1DykNxc5ROJf8ix/sDIs2AWRrB0D/
I/MiXxar0uxUlV8qxaJTYLFfv221JwJbNUEx/O3ckvfX+pLuhnDpzaR/UcNckfwLZXVCDx
K5U6XzjTYxPQt1Ap3lyECak38ZOBA44mrpSL2AQ2ak18xES4LoIIbyrPwGNtic+DifAwRh
F6rx36/rvE/wQT4UnvhkwosYZT86GolvgicCfseWuEOt18wmmPr5b4ogg3Q0fpTTiCp8o9
PqDQZFIHUtJRn7XUQ/t/N6X0rgJTSqOiBVVGXkcr1eWmoJADoUfofp9qQ3WlckUNGhi+AC
Qd/Gsv9nJnAAAAAElFTkSuQmCC
"""


def checkbox_style():
    """A white outlined box, with a tick inside when it's on."""
    path = os.path.join(os.path.dirname(SETTINGS_FILE), "check.png")
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(base64.b64decode(CHECK_MARK))
    except OSError:
        pass  # the box still shows, just without the tick
    path = path.replace("\\", "/")
    return f"""
QCheckBox::indicator {{ width: 14px; height: 14px; border: 1px solid white;
    border-radius: 3px; background: rgba(0,0,0,90); }}
QCheckBox::indicator:checked {{ image: url("{path}"); }}
"""


def show_crash(kind, error, trace):
    """With no console, put any error in a box that can be screenshotted."""
    text = "".join(traceback.format_exception(kind, error, trace))
    print(text)
    ctypes.windll.user32.MessageBoxW(None, text[-1500:], "Hivise error", 0x10)


def main():
    sys.excepthook = show_crash
    try:
        os.makedirs(os.path.dirname(SETTINGS_FILE), exist_ok=True)
        open(TRACE_FILE, "w").close()
    except OSError:
        pass
    trace("Hivise started")
    try:  # a hard crash leaves no message, so write it to a file
        os.makedirs(os.path.dirname(SETTINGS_FILE), exist_ok=True)
        faulthandler.enable(open(
            os.path.join(os.path.dirname(SETTINGS_FILE), "crash.log"), "a"))
    except OSError:
        pass
    try:  # so the taskbar shows this icon rather than Python's
        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("Hivise")
    except Exception:
        pass
    app = QApplication(sys.argv)
    app.setWindowIcon(app_icon())
    app.setStyle("Fusion")
    app.setQuitOnLastWindowClosed(False)  # the tray keeps it going
    app.setStyleSheet(STYLE + checkbox_style())
    # Only allow one copy, so commands don't fire twice
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.CreateMutexW(None, False, "HiviseSingleInstance")
    if ctypes.get_last_error() == 183:  # already exists
        QMessageBox.information(None, "Hivise", "Hivise is already running.\n"
                                "Look for its icon down by the clock.")
        return
    window = App()
    dark_title_bar(window)
    window.show()
    app.exec()


if __name__ == "__main__":
    main()
