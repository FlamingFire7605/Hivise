@echo off
cd /d "%~dp0"
rem Keep the old app as a backup in case the build fails
if exist dist\Hivise.exe move /y dist\Hivise.exe Hivise_old.exe
py install 3.14
py -V:3.14 -m pip install --upgrade vosk sounddevice keyboard pystray pillow pycaw comtypes openrgb-python piper-tts pyside6 pyinstaller
if not exist voices mkdir voices
if not exist voices\en_US-danny-low.onnx py -V:3.14 -m piper.download_voices en_US-danny-low --data-dir voices
rem An English word list, for the spell checker
if not exist voices\words.txt curl -L -o voices\words.txt https://raw.githubusercontent.com/dwyl/english-words/master/words_alpha.txt
rem Use the Hivise icon if the file is here
set ICON=
if exist hivise.ico set ICON=--icon hivise.ico
py -V:3.14 -m PyInstaller --noconfirm --onefile --windowed --name Hivise %ICON% --collect-all vosk --collect-all pycaw --collect-all openrgb --collect-all piper --collect-all onnxruntime --add-data "voices;voices" --hidden-import pystray._win32 hivise.pyw
echo.
if exist dist\Hivise.exe (echo Done! Your app is in the "dist" folder.) else (echo Something went wrong. Your old app is saved as Hivise_old.exe. Copy the text above and send it to Claude.)
pause
