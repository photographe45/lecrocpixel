@echo off
chcp 65001 >nul
cd /d "%~dp0"
echo === Le Croc Pixel : creation du programme Windows (.exe) ===
echo A faire UNE SEULE FOIS. Ensuite plus besoin de Python pour l'utiliser.
echo.
if not exist venv\Scripts\python.exe (
  echo Lancez d'abord 1_INSTALLER.bat, puis relancez ce fichier.
  pause
  exit /b
)
venv\Scripts\python.exe -m pip install pyinstaller
if errorlevel 1 goto echec

echo.
echo Creation de l'icone (logo.png et mascotte.png si presents dans ce dossier)...
venv\Scripts\python.exe le_croc_pixel.py --icone
set ICO=
if exist icone.ico set ICO=--icon icone.ico
set DATA=
if exist icone_croc.png set DATA=%DATA% --add-data "icone_croc.png;."
if exist logo.png set DATA=%DATA% --add-data "logo.png;."
if exist mascotte.png set DATA=%DATA% --add-data "mascotte.png;."
if exist icone.ico set DATA=%DATA% --add-data "icone.ico;."

echo.
echo Creation du programme avec la recherche IA (plusieurs minutes)...
venv\Scripts\python.exe -m PyInstaller --noconfirm --clean --windowed --name LeCrocPixel %ICO% %DATA% ^
  --collect-all fastembed --collect-all onnxruntime --collect-all rawpy --collect-all tokenizers ^
  --collect-data cv2 --hidden-import py_rust_stemmers le_croc_pixel.py
if not errorlevel 1 goto ok

echo.
echo La version avec IA n'a pas pu etre creee. Creation de la version sans recherche IA...
venv\Scripts\python.exe -m PyInstaller --noconfirm --clean --windowed --name LeCrocPixel %ICO% %DATA% ^
  --collect-all rawpy --collect-data cv2 le_croc_pixel.py
if errorlevel 1 goto echec

:ok
echo.
echo Creation du raccourci sur le Bureau...
powershell -NoProfile -Command "$s=(New-Object -ComObject WScript.Shell).CreateShortcut([Environment]::GetFolderPath('Desktop')+'\Le Croc Pixel.lnk'); $s.TargetPath='%~dp0dist\LeCrocPixel\LeCrocPixel.exe'; $s.WorkingDirectory='%~dp0dist\LeCrocPixel'; $s.IconLocation='%~dp0dist\LeCrocPixel\LeCrocPixel.exe,0'; $s.Save()"
echo.
echo TERMINE !
echo Le programme est ici : dist\LeCrocPixel\LeCrocPixel.exe
echo Un raccourci "Le Croc Pixel" a ete place sur votre Bureau.
echo (Gardez tout le dossier dist\LeCrocPixel : le programme a besoin de ses fichiers.)
echo Astuce : pour changer le logo plus tard, deposez logo.png / mascotte.png a cote de LeCrocPixel.exe.
explorer "%~dp0dist\LeCrocPixel"
pause
exit /b

:echec
echo.
echo ECHEC de la creation du programme. Envoyez-moi les dernieres lignes rouges ci-dessus.
pause
