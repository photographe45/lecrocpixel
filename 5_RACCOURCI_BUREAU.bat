@echo off
chcp 65001 >nul
cd /d "%~dp0"
echo === Le Croc Pixel : raccourci sur le Bureau (version Python) ===
if not exist venv\Scripts\pythonw.exe (
  echo Lancez d'abord 1_INSTALLER.bat, puis relancez ce fichier.
  pause
  exit /b
)
echo Creation de l'icone (logo.png et mascotte.png si presents dans ce dossier)...
venv\Scripts\python.exe le_croc_pixel.py --icone
powershell -NoProfile -Command "$s=(New-Object -ComObject WScript.Shell).CreateShortcut([Environment]::GetFolderPath('Desktop')+'\Le Croc Pixel.lnk'); $s.TargetPath='%~dp0venv\Scripts\pythonw.exe'; $s.Arguments='le_croc_pixel.py'; $s.WorkingDirectory='%~dp0'; $s.IconLocation='%~dp0icone.ico'; $s.Save()"
echo.
echo TERMINE : le raccourci "Le Croc Pixel" est sur votre Bureau.
echo Pour mettre votre logo : deposez logo.png (association) et mascotte.png dans ce dossier,
echo puis relancez ce fichier.
pause
