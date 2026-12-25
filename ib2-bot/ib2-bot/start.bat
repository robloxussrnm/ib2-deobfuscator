@echo off
setlocal
cd /d "%~dp0"
title Deobfuscator bot
if not exist "bot.exe" (
  echo bot.exe is missing. Unzip the whole folder first. If it is unzipped, look whether your antivirus moved the file away.
  pause
  exit /b 1
)
bot.exe
echo.
echo The bot has stopped.
pause
