@echo off
rem Desktop clock widget - Huici edition
where pythonw >nul 2>nul
if %errorlevel%==0 (
  start "" pythonw "%~dp0desktop_clock.py"
  exit /b
)
where pyw >nul 2>nul
if %errorlevel%==0 (
  start "" pyw "%~dp0desktop_clock.py"
  exit /b
)
echo Python not found. Please install Python 3.10+ and run: pip install PySide6-Essentials
pause
