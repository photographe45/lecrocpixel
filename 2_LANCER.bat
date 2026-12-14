@echo off
cd /d "%~dp0"
if not exist venv\Scripts\pythonw.exe (
  echo Lancez d'abord 1_INSTALLER.bat
  pause
  exit /b
)
start "" venv\Scripts\pythonw.exe le_croc_pixel.py
