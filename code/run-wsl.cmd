@echo off
setlocal
cd /d "%~dp0" || exit /b 1
wsl.exe --exec python3 -B run.py
set "result=%ERRORLEVEL%"
if /I not "%~1"=="--no-pause" pause
exit /b %result%
