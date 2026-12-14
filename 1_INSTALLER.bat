@echo off
chcp 65001 >nul
cd /d "%~dp0"
echo === Le Croc Pixel : installation ===
where py >nul 2>nul
if errorlevel 1 goto pas_python

call :detecter
if defined PYV goto python_ok

echo.
echo Python 3.12 n'est pas installe sur cet ordinateur. Installation automatique...
echo (1/2) Via le gestionnaire Python...
py install 3.12
call :detecter
if defined PYV goto python_ok

echo.
echo (2/2) Via winget...
winget install -e --id Python.Python.3.12 --accept-package-agreements --accept-source-agreements
call :detecter
if defined PYV goto python_ok
goto mauvais_python

:python_ok
echo.
echo Version de Python utilisee : %PYV%
if exist venv rmdir /s /q venv
py -%PYV% -m venv venv
if not exist venv\Scripts\python.exe goto mauvais_python
venv\Scripts\python.exe --version
venv\Scripts\python.exe -m pip install --upgrade pip
echo.
echo [1/3] Composants de base + module IA (quelques minutes)...
venv\Scripts\python.exe -m pip install fastembed numpy "pillow<12" rawpy
if errorlevel 1 goto sans_ia
echo.
echo [2/3] Lecture des photos HEIC (optionnel)...
venv\Scripts\python.exe -m pip install pillow-heif "pillow<12"
if errorlevel 1 echo (HEIC non disponible, sans importance pour les NEF, DNG et JPG)
echo.
echo [3/3] Detection des visages et horizon (optionnel)...
venv\Scripts\python.exe -m pip install opencv-python-headless "numpy<2.1" "pillow<12"
if errorlevel 1 echo (Detection des visages non disponible : le reste du tri intelligent fonctionne)
echo.
echo Termine.
echo Installation reussie, y compris la recherche par IA.
echo Lancez maintenant 2_LANCER.bat
pause
exit /b

:sans_ia
echo.
echo ATTENTION : le module IA n'a pas pu s'installer. Installation du tri seul...
venv\Scripts\python.exe -m pip install numpy "pillow<12" rawpy
if errorlevel 1 (
  echo ECHEC de l'installation du tri. Envoyez-moi les dernieres lignes rouges ci-dessus.
  pause
  exit /b
)
echo.
echo Le tri fonctionne (sans la recherche par IA). Lancez 2_LANCER.bat
pause
exit /b

:detecter
set PYV=
for %%V in (3.12 3.13 3.11 3.10) do (
  if not defined PYV (
    py -%%V -c "print('OK_PY')" 2>nul | find "OK_PY" >nul
    if not errorlevel 1 set PYV=%%V
  )
)
exit /b

:mauvais_python
echo.
echo Impossible d'obtenir une version de Python compatible (3.10 a 3.13, la 3.12 est ideale).
echo SOLUTION : fermez cette fenetre, installez Python 3.12 a la main depuis
echo   https://www.python.org/downloads/windows/   (cherchez "Python 3.12")
echo sans rien desinstaller, puis relancez ce fichier.
pause
exit /b

:pas_python
echo Python n'est pas installe.
echo Installez Python 3.12 : https://www.python.org/downloads/windows/ (cochez "Add python.exe to PATH").
echo Puis relancez ce fichier.
pause
