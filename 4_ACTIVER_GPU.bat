@echo off
chcp 65001 >nul
cd /d "%~dp0"
echo === Le Croc Pixel : activation de la carte graphique (GPU) ===
echo Fonctionne avec les cartes NVIDIA, AMD et Intel recentes (Windows 10/11, DirectML).
echo.
if not exist venv\Scripts\python.exe (
  echo Lancez d'abord 1_INSTALLER.bat, puis relancez ce fichier.
  pause
  exit /b
)
venv\Scripts\python.exe -m pip uninstall -y onnxruntime onnxruntime-directml
venv\Scripts\python.exe -m pip install onnxruntime-directml
if errorlevel 1 goto echec
venv\Scripts\python.exe -c "import onnxruntime as o,sys; sys.exit(0 if 'DmlExecutionProvider' in o.get_available_providers() else 1)"
if errorlevel 1 goto echec
echo.
echo TERMINE : la carte graphique sera utilisee pour la recherche IA.
echo (Si vous utilisez le programme .exe, relancez 3_CREER_LE_PROGRAMME.bat pour l'inclure.)
pause
exit /b

:echec
echo.
echo L'activation du GPU n'a pas fonctionne : retour a la version processeur...
venv\Scripts\python.exe -m pip uninstall -y onnxruntime onnxruntime-directml
venv\Scripts\python.exe -m pip install onnxruntime
echo Le programme fonctionne normalement avec le processeur.
echo Si vous voulez de l'aide, envoyez-moi les dernieres lignes rouges ci-dessus.
pause
