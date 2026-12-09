# Hivise

A free voice-command app for Windows. Say a wake name, then a command:

> "Hivise, mute"  
> "Hivise, open Rainbow Six"  
> "Hivise, call sleepy shark"  
> "Hivise, lights purple"  
> "Hivise, timer one minute thirty seconds"

Everything runs on your own PC. Speech recognition is offline (Vosk), so nothing
you say is sent anywhere, and there is nothing to pay for.

## What it can do

- **Discord:** mute, deafen, share screen, leave a call, answer a call, call a
  friend or a group chat, and send a message you speak
- **Music:** pause, play, skip, back, and Spotify-only volume ("volume down thirty percent")
- **Games and apps:** open or close Steam games, Epic games and anything in your Start menu
- **Websites:** open sites, and "google" something by voice
- **Lights:** change your RGB colors, flash them, or turn them off (through OpenRGB)
- **Time:** timers and alarms, shown in the window, and "what time is it"
- **Routines:** one phrase opens a set of apps and sites, closes the rest, and can
  turn the lights off
- **Typing:** a box for typing commands when you'd rather be quiet
- **Extras:** spell checker, sleep mode, lock PC, sticky keys, command history,
  themes, mic picker, tray icon and a compact floating orb

You can add your own commands from a drop-down in the window, no coding needed.

## Setup (Windows)

1. Install [Python](https://www.python.org/downloads/) (the build script installs 3.14 for you through `py`).
2. Put `hivise.pyw`, `hivise.ico` and `build hivise.bat` in one folder, for example `C:\Hivise`.
3. Double-click `build hivise.bat`. It installs what Hivise needs and builds `dist\Hivise.exe`.
   The first build downloads the voice and a word list, so it takes a few minutes.
4. Run `dist\Hivise.exe`. The setup checklist shows which keys to set in Discord and OBS.

To send it to a friend, give them only `dist\Hivise.exe`. The first run downloads
the speech model once, so they need internet that time.

## Setting up the other apps

Hivise presses keys, so each app needs a matching keybind:

| Command | Default keys | Where to set it |
| --- | --- | --- |
| mute / unmute | Ctrl+Shift+F9 | Discord → Settings → Keybinds → Toggle Mute |
| deafen | Ctrl+Shift+F10 | Discord → Toggle Deafen |
| share | Ctrl+Shift+F11 | Discord → Toggle Screen Share |
| leave | Ctrl+Shift+F7 | Discord → Disconnect from Voice Channel |
| start / stop recording | Ctrl+Shift+F5 / F6 | OBS → Settings → Hotkeys |
| clip | F8 | Medal or your clip app |

For lights, install [OpenRGB](https://openrgb.org/), open it, and start its SDK Server
(SDK Server tab → Start Server). Hivise talks to it locally.

## Notes

- Your commands, routines and settings are saved per PC in `%APPDATA%\Hivise`.
  Backups from Settings contain your friends' usernames, so don't share them.
- The wake name says "high wise" to the recognizer; pick another name (Jarvis,
  Friday, Boggles) in the window if you like.
- Hivise presses keys and can open and close programs on your PC. Only run
  copies you built yourself or got from someone you trust.
- Don't use "stick keys" in online games with anti-cheat; it can count as a macro.
