# -*- coding: utf-8 -*-
"""
FineWallpaper
==================
Animated wallpaper for Windows 11 that displays images, GIFs, videos and
"animated wallpapers" BEHIND desktop icons, with smooth transitions (1.5 s crossfade).

Does NOT use the Windows wallpaper API: the original background is never modified.
The window is embedded into the desktop (Progman / WorkerW).

Architecture (all in a single file)
------------------------------------
  * Config            -> reads/writes config.json next to the program.
  * StillLayer        -> already-scaled still image (with cache) for fast drawing.
  * MediaChannel      -> ONE channel of the hybrid player: can hold an image, GIF, or video.
  * Engine            -> the DUAL-CHANNEL player: two MediaChannels (A/B) alternating,
                         plus crossfade, timers, and random selection.
  * WallpaperCanvas   -> the widget where EVERYTHING is drawn (images, GIFs, videos, transition).
  * WallpaperWindow   -> the window anchored to the desktop (original base).
  * SettingsWindow    -> settings window (no previews or thumbnails).
  * AppController     -> ties everything together: tray, single instance, explorer.exe watchdog.

Categories (five folder sections)
---------------------------------
  1. Wallpapers          (.jpg .jpeg .png .bmp)               } PRIMARY tier (2/3)
  2. Animated Wallpapers (.mp4 .avi .wmv .mov .webm .mkv .m4v) }
  3. GIFs                (.gif .webp)                         }
  4. Images              (.jpg .jpeg .png .bmp)               } SECONDARY tier (1/3)
  5. Videos              (.mp4 .avi .wmv .mov .webm ...)      }

Random selection rule (only categories with at least one folder take part):
  * Primary tier   (Wallpapers + Animated Wallpapers) shares 2/3 of the probability.
  * Secondary tier (GIFs + Images + Videos)           shares 1/3 of the probability.
  * Inside a tier, the categories that have folders split the tier's share equally.
  * If a tier has no folders at all, the other tier takes the whole probability (1).

External dependencies: only PySide6 (the rest is Python's standard library).
"""

import os
import sys
import json
import time
import random
import logging
import ctypes
import threading
import re
import math
from ctypes import wintypes

from PySide6.QtCore import (
    Qt, QUrl, QTimer, QSize, QRect, QRectF, QPointF, QObject, Signal, QEvent,
    QEasingCurve, QVariantAnimation, QAbstractNativeEventFilter, qInstallMessageHandler,
)
from PySide6.QtGui import (
    QAction, QColor, QIcon, QImage, QImageReader, QMovie, QPainter, QPixmap,
    QLinearGradient, QFont, QValidator,
)
from PySide6.QtNetwork import QLocalServer, QLocalSocket
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QGroupBox,
    QListWidget, QListWidgetItem, QPushButton, QLabel, QComboBox, QSlider, QSpinBox, QCheckBox,
    QFileDialog, QMessageBox, QMenu, QSystemTrayIcon,
)
from PySide6.QtMultimedia import QMediaPlayer, QAudioOutput, QVideoSink, QVideoFrame
from PySide6.QtMultimediaWidgets import QVideoWidget

# Used only by blur_qimage() to blur the backdrop shown behind "Fit" images.
from PySide6.QtWidgets import QGraphicsScene, QGraphicsPixmapItem, QGraphicsBlurEffect

# ======================================================================================
# 0. GENERAL CONSTANTS
# ======================================================================================
APP_NAME = "FineWallpaper"
APP_VERSION = "1.8"
SINGLE_INSTANCE_KEY = "FineWallpaper_SingleInstance_v1"

# Supported extensions (lowercase), one set per category.
IMAGE_EXTS = {".jpg", ".jpeg", ".png", ".bmp", ".webp"}
#   * .webp          -> animated WebP, played like a GIF (QMovie, loops, rotates on the timer)
GIF_EXTS = {".gif", ".webp"}
VIDEO_EXTS = {".mp4", ".avi", ".wmv", ".mov", ".webm", ".mkv", ".m4v"}
# NEW: "Animated Wallpapers" category.
#   * .webm/.mkv/.m4v-> modern video containers, played like a video (until the end)
ANIMATED_EXTS = {".mp4", ".avi", ".wmv", ".mov", ".webm", ".mkv", ".m4v"}

# Extensions that are decoded with QMovie (frame-by-frame animation, loops forever).
MOVIE_EXTS = GIF_EXTS | {".webp"}

# The four categories. The ORDER here is the order used everywhere
# (settings window, counters, random selection).
GROUPS = ("wallpapers", "animated", "gifs", "images", "videos")

# Probability tiers. The primary tier gets PRIMARY_WEIGHT; the secondary one the rest.
PRIMARY_GROUPS = ("wallpapers", "animated")
SECONDARY_GROUPS = ("gifs", "images", "videos")
PRIMARY_WEIGHT = 2.0 / 3.0
SECONDARY_WEIGHT = 1.0 / 3.0

# Maps each category to the key that stores its folder list in config.json.
GROUP_CONFIG_KEYS = {
    "wallpapers": "wallpaper_folders",
    "images": "image_folders",
    "gifs": "gif_folders",
    "videos": "video_folders",
    "animated": "animated_folders",
}

# Maps each category to the file extensions that are scanned for it.
GROUP_EXTS = {
    "wallpapers": IMAGE_EXTS,
    "images": IMAGE_EXTS,
    "gifs": GIF_EXTS,
    "videos": VIDEO_EXTS,
    "animated": ANIMATED_EXTS,
}

# Rotation interval (image / GIF / animated WebP), in SECONDS: 10 s .. 1 day, default 10 min.
MIN_INTERVAL_S = 10
MAX_INTERVAL_S = 86400
DEFAULT_INTERVAL_S = 600

# Video sound: volume slider range in percent (0 .. 200). 100 = "normal".
MIN_VOLUME = 0
MAX_VOLUME = 100
DEFAULT_VOLUME = 10

FADE_MS = 1000            # Crossfade duration (1.0 s)
LOAD_TIMEOUT_MS = 15000 # If a file does not deliver its first frame within this time, discard it
MAX_CONSECUTIVE_FAILS = 8 # Consecutive failures before waiting and retrying later

# Texts (quotes, verses, words) shown at the bottom-right with some categories.
TEXT_GROUPS = ("wallpapers", "animated")               # Only these categories show text
TEXT_PREFIXES = ("famous_quotes", "biblical_verses", "motivational_words")
TEXT_COLOR = "#FFD400"                                 # Yellow letters

# Scaling modes
SCALE_FILL, SCALE_FIT, SCALE_STRETCH = "fill", "fit", "stretch"

# Program folder: next to the .py (or next to the .exe if packaged with PyInstaller).
if getattr(sys, "frozen", False):
    APP_DIR = os.path.dirname(os.path.abspath(sys.executable))
else:
    APP_DIR = os.path.dirname(os.path.abspath(__file__))

# 1. Configure log.txt in the same folder where this program resides
LOG_PATH = os.path.join(APP_DIR, "log.txt")
CONFIG_PATH = os.path.join(APP_DIR, "config.json")

_log_handlers = [logging.FileHandler(LOG_PATH, mode="w", encoding="utf-8")]
# With pythonw.exe there is no console (sys.stdout is None): only add the handler if it exists.
if sys.stdout is not None:
    _log_handlers.append(logging.StreamHandler(sys.stdout))

logging.basicConfig(
    level=logging.DEBUG,
    format="%(asctime)s [%(levelname)s] %(message)s",
    handlers=_log_handlers,
)


class StreamToLogger:
    """Redirects stdout and stderr to log.txt."""
    def __init__(self, logger, level):
        self.logger = logger
        self.level = level

    def write(self, buf):
        # Each printed line becomes one log record.
        for line in buf.rstrip().splitlines():
            self.logger.log(self.level, line.rstrip())

    def flush(self):
        # Nothing to flush: the logging handlers take care of it.
        pass


sys.stdout = StreamToLogger(logging.getLogger("STDOUT"), logging.INFO)
sys.stderr = StreamToLogger(logging.getLogger("STDERR"), logging.ERROR)


def handle_exception(exc_type, exc_value, exc_traceback):
    """Any unhandled exception is recorded in log.txt."""
    if issubclass(exc_type, KeyboardInterrupt):
        sys.__excepthook__(exc_type, exc_value, exc_traceback)
        return
    logging.critical("Unhandled exception:", exc_info=(exc_type, exc_value, exc_traceback))


sys.excepthook = handle_exception


def qt_message_handler(mode, context, message):
    """Internal Qt messages (multimedia, etc.) also go to the log."""
    logging.debug(f"[Qt] {message}")


qInstallMessageHandler(qt_message_handler)

# ======================================================================================
# 2. WINDOWS API DEFINITIONS (with use_last_error=True for reliable capture)
# ======================================================================================
user32 = ctypes.WinDLL("user32", use_last_error=True)

# Window style indexes and flags used to turn our window into a desktop child.
GWL_STYLE = -16
GWL_EXSTYLE = -20
WS_CHILD = 0x40000000
WS_POPUP = 0x80000000
WS_VISIBLE = 0x10000000
WS_EX_TRANSPARENT = 0x00000020   # Mouse clicks pass through to the desktop icons
WS_EX_NOACTIVATE = 0x08000000    # Window never takes focus
WS_EX_TOOLWINDOW = 0x00000080    # Hidden from Alt+Tab / taskbar

SWP_NOACTIVATE = 0x0010
SWP_SHOWWINDOW = 0x0040
SWP_FRAMECHANGED = 0x0020

SM_CXVIRTUALSCREEN = 78   # Width of the whole virtual desktop (all monitors)
SM_CYVIRTUALSCREEN = 79   # Height of the whole virtual desktop (all monitors)

# Global emergency hotkey: Ctrl + Alt + Q
WM_HOTKEY = 0x0312
MOD_ALT = 0x0001
MOD_CONTROL = 0x0002
VK_Q = 0x51
HOTKEY_ID = 1

# Declare argument/return types so ctypes passes 64-bit handles correctly.
user32.FindWindowW.argtypes = [wintypes.LPCWSTR, wintypes.LPCWSTR]
user32.FindWindowW.restype = wintypes.HWND
user32.FindWindowExW.argtypes = [wintypes.HWND, wintypes.HWND, wintypes.LPCWSTR, wintypes.LPCWSTR]
user32.FindWindowExW.restype = wintypes.HWND
user32.SetParent.argtypes = [wintypes.HWND, wintypes.HWND]
user32.SetParent.restype = wintypes.HWND
user32.SendMessageTimeoutW.argtypes = [
    wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM,
    wintypes.UINT, wintypes.UINT, ctypes.POINTER(wintypes.ULONG)
]

user32.GetWindowLongPtrW.argtypes = [wintypes.HWND, ctypes.c_int]
user32.GetWindowLongPtrW.restype = ctypes.c_ssize_t
user32.SetWindowLongPtrW.argtypes = [wintypes.HWND, ctypes.c_int, ctypes.c_ssize_t]
user32.SetWindowLongPtrW.restype = ctypes.c_ssize_t
user32.SetWindowPos.argtypes = [
    wintypes.HWND, wintypes.HWND, ctypes.c_int, ctypes.c_int,
    ctypes.c_int, ctypes.c_int, wintypes.UINT
]

# --- Added for FineWallpaper (check whether the window is still alive/attached) ---
user32.IsWindow.argtypes = [wintypes.HWND]
user32.IsWindow.restype = wintypes.BOOL
user32.GetParent.argtypes = [wintypes.HWND]
user32.GetParent.restype = wintypes.HWND
user32.ShowWindow.argtypes = [wintypes.HWND, ctypes.c_int]
user32.ShowWindow.restype = wintypes.BOOL
SW_HIDE = 0
SW_SHOWNA = 8     # Show without activating (never steals focus)
user32.RegisterWindowMessageW.argtypes = [wintypes.LPCWSTR]
user32.RegisterWindowMessageW.restype = wintypes.UINT

# Message broadcast by Windows when explorer.exe (re)creates the taskbar.
WM_TASKBAR_CREATED = user32.RegisterWindowMessageW("TaskbarCreated")


def dump_window_tree(parent_hwnd: int, label: str):
    """Writes to log.txt every child window and its exact Z order (debugging aid)."""
    logging.info(f"--- Window tree inside {label} ({hex(parent_hwnd)}) ---")
    WNDENUMPROC = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
    index = 0

    def enum_cb(hwnd, lparam):
        nonlocal index
        class_buf = ctypes.create_unicode_buffer(256)
        user32.GetClassNameW(hwnd, class_buf, 256)
        rect = wintypes.RECT()
        user32.GetWindowRect(hwnd, ctypes.byref(rect))
        visible = bool(user32.IsWindowVisible(hwnd))
        logging.info(
            f"  [{index}] HWND={hex(hwnd)} | Class='{class_buf.value}' | "
            f"Visible={visible} | Rect=({rect.left},{rect.top},{rect.right},{rect.bottom})"
        )
        index += 1
        return True

    user32.EnumChildWindows(parent_hwnd, WNDENUMPROC(enum_cb), 0)
    logging.info("-----------------------------------------------------------")


def find_desktop_parent():
    """
    Checks whether the Windows desktop is ready to anchor our window.
    Uses the SAME search as the base (SHELLDLL_DefView inside Progman or a child WorkerW).
    Returns (parent_window, shelldll) or None if explorer.exe is not ready yet.
    Used to retry on Windows startup and after restarting explorer.exe.
    """
    progman = user32.FindWindowW("Progman", None)
    if not progman:
        return None

    def _search():
        # Case 1: the icons view lives directly inside Progman.
        shell = user32.FindWindowExW(progman, None, "SHELLDLL_DefView", None)
        if shell:
            return progman, shell
        # Case 2: the icons view lives inside one of the WorkerW windows.
        worker = None
        while True:
            worker = user32.FindWindowExW(progman, worker, "WorkerW", None)
            if not worker:
                return None
            shell = user32.FindWindowExW(worker, None, "SHELLDLL_DefView", None)
            if shell:
                return worker, shell

    found = _search()
    if found is None:
        # Same as the base: ask Progman to create the WorkerW (0x052C) and search again.
        result = wintypes.ULONG()
        user32.SendMessageTimeoutW(progman, 0x052C, 0xD, 0x1, 0x0000, 1000, ctypes.byref(result))
        found = _search()
    return found


# --- Fullscreen / game detection -------------------------------------------------------
shell32 = ctypes.WinDLL("shell32", use_last_error=True)
shell32.SHQueryUserNotificationState.argtypes = [ctypes.POINTER(ctypes.c_int)]
shell32.SHQueryUserNotificationState.restype = ctypes.c_long

user32.GetForegroundWindow.argtypes = []
user32.GetForegroundWindow.restype = wintypes.HWND
user32.GetWindowRect.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.RECT)]
user32.GetWindowRect.restype = wintypes.BOOL
user32.IsWindowVisible.argtypes = [wintypes.HWND]
user32.IsWindowVisible.restype = wintypes.BOOL
user32.IsIconic.argtypes = [wintypes.HWND]
user32.IsIconic.restype = wintypes.BOOL
user32.GetClassNameW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
user32.GetClassNameW.restype = ctypes.c_int
user32.GetWindowThreadProcessId.argtypes = [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)]
user32.GetWindowThreadProcessId.restype = wintypes.DWORD
user32.MonitorFromWindow.argtypes = [wintypes.HWND, wintypes.DWORD]
user32.MonitorFromWindow.restype = wintypes.HANDLE
user32.GetMonitorInfoW.restype = wintypes.BOOL


class MONITORINFO(ctypes.Structure):
    _fields_ = [
        ("cbSize", wintypes.DWORD),
        ("rcMonitor", wintypes.RECT),
        ("rcWork", wintypes.RECT),
        ("dwFlags", wintypes.DWORD),
    ]


user32.GetMonitorInfoW.argtypes = [wintypes.HANDLE, ctypes.POINTER(MONITORINFO)]

MONITOR_DEFAULTTONEAREST = 2
WS_CAPTION = 0x00C00000
# SHQueryUserNotificationState values that mean "something is using the whole screen".
QUNS_BUSY = 2                    # Fullscreen app (not a D3D one)
QUNS_RUNNING_D3D_FULL_SCREEN = 3 # Fullscreen game (Direct3D exclusive)
QUNS_PRESENTATION_MODE = 4       # Presentation mode
_FULLSCREEN_STATES = (QUNS_BUSY, QUNS_RUNNING_D3D_FULL_SCREEN, QUNS_PRESENTATION_MODE)

# Windows that are part of the shell/desktop: never count them as "fullscreen apps".
_IGNORED_CLASSES = {"Progman", "WorkerW", "Shell_TrayWnd", "Shell_SecondaryTrayWnd",
                    "SHELLDLL_DefView", "XamlExplorerHostIslandWindow"}
_OWN_PID = os.getpid()


def is_foreground_fullscreen() -> bool:
    """
    True if ANOTHER program (a game, a fullscreen video, a presentation...) is
    currently covering the whole screen. Two checks, any of them is enough:
      1) Windows' own "user notification state" (exclusive fullscreen / D3D games).
      2) The foreground window has no title bar and covers its entire monitor
         (borderless-windowed games and F11 fullscreen in browsers/players).
    The desktop itself, the taskbar and this program's own windows are ignored.
    """
    try:
        hwnd = user32.GetForegroundWindow()
        if not hwnd:
            return False

        # Ignore this program's windows and the desktop shell.
        pid = wintypes.DWORD()
        user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
        if pid.value == _OWN_PID:
            return False
        cls = ctypes.create_unicode_buffer(256)
        user32.GetClassNameW(hwnd, cls, 256)
        if cls.value in _IGNORED_CLASSES:
            return False

        # Check 1: Windows reports a fullscreen/presentation state.
        state = ctypes.c_int(0)
        if shell32.SHQueryUserNotificationState(ctypes.byref(state)) == 0:
            if state.value in _FULLSCREEN_STATES:
                return True

        # Check 2: borderless window covering the whole monitor.
        if not user32.IsWindowVisible(hwnd) or user32.IsIconic(hwnd):
            return False
        style = user32.GetWindowLongPtrW(hwnd, GWL_STYLE)
        if (style & WS_CAPTION) == WS_CAPTION:
            return False    # Normal window with a title bar (even if maximized)
        rect = wintypes.RECT()
        if not user32.GetWindowRect(hwnd, ctypes.byref(rect)):
            return False
        mon = user32.MonitorFromWindow(hwnd, MONITOR_DEFAULTTONEAREST)
        info = MONITORINFO()
        info.cbSize = ctypes.sizeof(MONITORINFO)
        if not mon or not user32.GetMonitorInfoW(mon, ctypes.byref(info)):
            return False
        m = info.rcMonitor
        return (rect.left <= m.left and rect.top <= m.top
                and rect.right >= m.right and rect.bottom >= m.bottom)
    except Exception:
        logging.exception("Error detecting fullscreen application")
        return False


# ======================================================================================
# 3. NATIVE EVENT FILTERS (global hotkey + explorer.exe restart)
# ======================================================================================
class GlobalHotkeyFilter(QAbstractNativeEventFilter):
    """Global Ctrl+Alt+Q hotkey to exit the program (from the original base)."""
    def __init__(self, on_exit_callback):
        super().__init__()
        self.on_exit_callback = on_exit_callback

    def nativeEventFilter(self, eventType, message):
        if eventType in (b"windows_generic_MSG", "windows_generic_MSG"):
            msg = wintypes.MSG.from_address(int(message))
            if msg.message == WM_HOTKEY and msg.wParam == HOTKEY_ID:
                self.on_exit_callback()
                return True, 0
        return False, 0


class ExplorerRestartFilter(QAbstractNativeEventFilter):
    """
    Detects the "TaskbarCreated" message: Windows sends it when explorer.exe restarts.
    It is only an early notice; the AppController watchdog is the main mechanism.
    """
    def __init__(self, callback):
        super().__init__()
        self.callback = callback

    def nativeEventFilter(self, eventType, message):
        if eventType in (b"windows_generic_MSG", "windows_generic_MSG"):
            msg = wintypes.MSG.from_address(int(message))
            if msg.message == WM_TASKBAR_CREATED:
                self.callback()
        return False, 0


# ======================================================================================
# 4. CONFIGURATION (config.json next to the program)
# ======================================================================================
class Config:
    """Saves and loads configuration in config.json (in the program folder)."""

    def __init__(self):
        self.data = self._defaults()
        self.load()

    @staticmethod
    def _defaults():
        return {
            "wallpaper_folders": [],    # Wallpapers folders (with subfolders)
            "image_folders": [],        # Image folders (with subfolders)
            "gif_folders": [],          # GIF folders (with subfolders)
            "video_folders": [],        # Video folders (with subfolders)
            "animated_folders": [],     # Animated Wallpapers folders (with subfolders)
            "scaling": SCALE_FIT,       # fit (default) | fill | stretch
            "interval_seconds": DEFAULT_INTERVAL_S,  # Rotation: 10 s .. 1 day (86400 s)
            "autostart": True,          # Start with Windows (ON by default)
            "pause_on_fullscreen": True,# Pause while another program runs fullscreen / a game
            "first_run_done": False,    # To know whether the window is shown on startup
            "sound_enabled": False,     # Play the audio of videos (muted by default)
            "volume": DEFAULT_VOLUME,   # Video volume in percent: 0 .. 200
            "texts_enabled": False,      # Show the text at the bottom-right
            "text_files": None,         # Selected text file names (None = all that are found)
        }

    def load(self):
        """Reads config.json (if it exists) on top of the defaults."""
        try:
            if os.path.exists(CONFIG_PATH):
                with open(CONFIG_PATH, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                if isinstance(loaded, dict):
                    # Migrate old configs that stored the interval in minutes.
                    if "interval_seconds" not in loaded and "interval_minutes" in loaded:
                        try:
                            loaded["interval_seconds"] = int(loaded["interval_minutes"]) * 60
                        except (TypeError, ValueError):
                            pass
                    # Older config files without "animated_folders" simply keep the default [].
                    self.data.update(loaded)
        except Exception:
            logging.exception("Could not read config.json; using default values.")
        self._sanitize()

    def _sanitize(self):
        """Fixes invalid values so a damaged config.json does not break the program."""
        d = self.data
        # Every folder list must be a list of strings.
        for key in GROUP_CONFIG_KEYS.values():
            if not isinstance(d.get(key), list):
                d[key] = []
            d[key] = [p for p in d[key] if isinstance(p, str)]
        if d.get("scaling") not in (SCALE_FILL, SCALE_FIT, SCALE_STRETCH):
            d["scaling"] = SCALE_FIT
        try:
            d["interval_seconds"] = max(MIN_INTERVAL_S, min(MAX_INTERVAL_S,
                                        int(d.get("interval_seconds", DEFAULT_INTERVAL_S))))
        except (TypeError, ValueError):
            d["interval_seconds"] = DEFAULT_INTERVAL_S
        d.pop("interval_minutes", None)     # Obsolete key (replaced by interval_seconds)
        d["autostart"] = bool(d.get("autostart", True))
        d["pause_on_fullscreen"] = bool(d.get("pause_on_fullscreen", True))
        d["first_run_done"] = bool(d.get("first_run_done", False))
        d["sound_enabled"] = bool(d.get("sound_enabled", False))
        d["texts_enabled"] = bool(d.get("texts_enabled", True))
        tf = d.get("text_files")
        d["text_files"] = [x for x in tf if isinstance(x, str)] if isinstance(tf, list) else None
        try:
            d["volume"] = max(MIN_VOLUME, min(MAX_VOLUME, int(d.get("volume", DEFAULT_VOLUME))))
        except (TypeError, ValueError):
            d["volume"] = DEFAULT_VOLUME

    def save(self):
        """Atomic write: writes to a temporary file and replaces the original."""
        try:
            tmp = CONFIG_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(self.data, f, indent=2, ensure_ascii=False)
            os.replace(tmp, CONFIG_PATH)
        except Exception:
            logging.exception("Could not save config.json")

    def __getitem__(self, key):
        return self.data[key]

    def __setitem__(self, key, value):
        self.data[key] = value


# ======================================================================================
# 5. AUTOMATIC STARTUP WITH WINDOWS (HKCU\...\Run registry, no admin rights needed)
# ======================================================================================
RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"


def _autostart_command() -> str:
    """Command Windows will run when signing in."""
    if getattr(sys, "frozen", False):
        return f'"{sys.executable}" --autostart'
    exe = sys.executable
    pythonw = os.path.join(os.path.dirname(exe), "pythonw.exe")  # without console window
    if os.path.exists(pythonw):
        exe = pythonw
    return f'"{exe}" "{os.path.abspath(__file__)}" --autostart'


def set_autostart(enabled: bool) -> bool:
    """Enables or disables automatic startup. Returns True if successful."""
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_SET_VALUE) as key:
            if enabled:
                winreg.SetValueEx(key, APP_NAME, 0, winreg.REG_SZ, _autostart_command())
            else:
                try:
                    winreg.DeleteValue(key, APP_NAME)
                except FileNotFoundError:
                    pass  # Already not registered: nothing to do
        logging.info(f"Automatic startup {'enabled' if enabled else 'disabled'}.")
        return True
    except Exception:
        logging.exception("Could not change automatic startup.")
        return False


def is_autostart_enabled() -> bool:
    """True if the Run registry entry for this program exists."""
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_READ) as key:
            winreg.QueryValueEx(key, APP_NAME)
            return True
    except Exception:
        return False


# ======================================================================================
# 6. SCALING UTILITIES
# ======================================================================================
def compute_rects(src_w, src_h, dst_w, dst_h, mode):
    """
    Computes (target_rect, source_rect) according to the scaling mode:
      * Fill   : covers the entire screen, cropping excess (without distortion).
      * Fit    : shows the full image, with black bars if needed.
      * Stretch: fills the entire screen, stretching/distorting the image.
    """
    src_w, src_h = max(1, src_w), max(1, src_h)
    if mode == SCALE_FIT:
        scale = min(dst_w / src_w, dst_h / src_h)
        tw, th = src_w * scale, src_h * scale
        target = QRectF((dst_w - tw) / 2.0, (dst_h - th) / 2.0, tw, th)
        source = QRectF(0, 0, src_w, src_h)
    elif mode == SCALE_STRETCH:
        target = QRectF(0, 0, dst_w, dst_h)
        source = QRectF(0, 0, src_w, src_h)
    else:  # SCALE_FILL
        scale = max(dst_w / src_w, dst_h / src_h)
        vw, vh = dst_w / scale, dst_h / scale          # visible area of the source
        source = QRectF((src_w - vw) / 2.0, (src_h - vh) / 2.0, vw, vh)
        target = QRectF(0, 0, dst_w, dst_h)
    return target, source


# ------------------------------------------------------------------ blur image
def blur_qimage(image: QImage, radius: float = 24.0) -> QImage:
    """Applies a Gaussian-style blur to a QImage and returns the result."""
    if image is None or image.isNull() or radius <= 0:
        return image

    # Premultiplied ARGB is the format Qt's graphics effects work best with.
    src = image.convertToFormat(QImage.Format_ARGB32_Premultiplied)
    scene = QGraphicsScene()
    item = QGraphicsPixmapItem(QPixmap.fromImage(src))

    effect = QGraphicsBlurEffect()
    effect.setBlurRadius(radius)
    effect.setBlurHints(QGraphicsBlurEffect.BlurHint.PerformanceHint)
    item.setGraphicsEffect(effect)
    scene.addItem(item)

    # Render the blurred scene into a new transparent image of the same size.
    result = QImage(src.size(), QImage.Format_ARGB32_Premultiplied)
    result.fill(Qt.transparent)

    painter = QPainter(result)
    scene.render(painter)
    painter.end()
    return result


class StillLayer:
    """
    A still image (or the frozen last frame of a video/GIF) with its version
    already scaled to screen size stored in cache. That way the crossfade only has
    to "paste" one pixmap per frame, without rescaling huge images every time.
    """
    def __init__(self, image: QImage, blur_radius: float = 0.0):
        # Optionally blur the image (used for the "Fit" backdrop).
        self.image = blur_qimage(image, blur_radius) if blur_radius > 0 else image
        self._key = None    # Cache key: (width, height, dpr, mode) of the last render
        self._pix = None    # Cached, already-scaled pixmap

    def pixmap(self, size: QSize, dpr: float, mode: str) -> QPixmap:
        # Reuse the cached pixmap if nothing changed since the last call.
        key = (size.width(), size.height(), round(dpr, 3), mode)
        if key == self._key and self._pix is not None:
            return self._pix

        # Work in physical pixels and assign devicePixelRatio at the end.
        pw = max(1, round(size.width() * dpr))
        ph = max(1, round(size.height() * dpr))
        pix = QPixmap(pw, ph)
        pix.fill(Qt.transparent if mode == SCALE_FIT else Qt.black)

        # Compute where the image goes, crop the visible part and scale it smoothly.
        target, source = compute_rects(self.image.width(), self.image.height(), pw, ph, mode)
        crop = self.image.copy(source.toAlignedRect().intersected(self.image.rect()))
        tsize = QSize(max(1, round(target.width())), max(1, round(target.height())))
        scaled = crop.scaled(tsize, Qt.IgnoreAspectRatio, Qt.SmoothTransformation)

        painter = QPainter(pix)
        painter.drawImage(QPointF(round(target.x()), round(target.y())), scaled)
        painter.end()

        pix.setDevicePixelRatio(dpr)
        self._key, self._pix = key, pix
        return pix


# ======================================================================================
# 7. MEDIA CHANNEL (one "side" of the dual-channel hybrid player)
# ======================================================================================
def kind_for_path(path: str) -> str:
    """
    Returns 'image', 'gif', or 'video' based on the file extension.
    The extension (not the category) decides how a file is played:
      * .gif / .webp          -> 'gif'   (QMovie: loops, rotates on the timer)
      * videos (.mp4 .webm …) -> 'video' (QMediaPlayer: plays once until the end)
      * everything else       -> 'image' (static)
    This way every file in the "Animated Wallpapers" category is played with the
    right decoder, whatever its format.
    """
    ext = os.path.splitext(path)[1].lower()
    if ext in MOVIE_EXTS:
        return "gif"
    if ext in VIDEO_EXTS or ext in ANIMATED_EXTS:
        return "video"
    return "image"


class MediaChannel(QObject):
    """
    One channel of the hybrid player. It can hold:
      * 'image' -> static QImage
      * 'gif'   -> QMovie (each frame is stored in self.image) - also animated WebP
      * 'video' -> QMediaPlayer + QVideoSink (each frame is stored in self.image)
    In all three cases the visible content is ALWAYS `self.image` (a QImage), so
    the Engine draws them identically and can freeze the last frame for crossfades.
    Video audio is muted.
    """
    ready = Signal(object)          # First frame available
    ended = Signal(object)          # Video reached EndOfMedia
    failed = Signal(object, str)    # Error loading/playing
    frame_changed = Signal(object)  # New frame arrived (GIF/video)

    def __init__(self, name: str, parent=None):
        super().__init__(parent)
        self.name = name
        self.kind = None            # 'image' | 'gif' | 'video' | None (empty)
        self.path = None
        self.group = None           # Category the file came from (set by the Engine)
        self.image = None           # Last frame (QImage)
        self.still = None           # StillLayer (only for static images)
        self.movie = None           # QMovie (GIF / animated WebP only)
        self.token = 0              # Incremented on each load to ignore stale signals
        self._ready_emitted = False
        self._gif_frames_seen = 0

        # --- Video part: player outputting to a QVideoSink (not to a widget) ---
        self.player = QMediaPlayer(self)
        self.audio = QAudioOutput(self)
        self.audio.setMuted(True)       # Muted until the Engine applies the user's sound settings
        self.audio.setVolume(0.0)
        self.player.setAudioOutput(self.audio)
        self.sink = QVideoSink(self)
        self.player.setVideoOutput(self.sink)
        self.player.setLoops(1)         # Plays once: when finished -> EndOfMedia

        self.sink.videoFrameChanged.connect(self._on_video_frame)
        self.player.mediaStatusChanged.connect(self._on_status)
        self.player.errorOccurred.connect(self._on_error)

    # ---------------------------------------------------------------- load / unload
    def unload(self):
        """Releases channel content (stops video/GIF and clears the frame)."""
        self.token += 1                 # Invalidates any pending callback of the old content
        self.kind = None
        self.path = None
        self.group = None
        self.image = None
        self.still = None
        self._ready_emitted = False
        if self.movie is not None:
            try:
                self.movie.stop()
            except Exception:
                pass
            self.movie.deleteLater()
            self.movie = None
        try:
            self.player.stop()
            self.player.setSource(QUrl())
        except Exception:
            logging.exception(f"[Channel {self.name}] Error releasing player")

    def load(self, path: str, kind: str):
        """Loads a file into this channel. Emits `ready` once the first frame is available."""
        self.unload()
        token = self.token
        self.path, self.kind = path, kind
        self._ready_emitted = False
        self._gif_frames_seen = 0
        logging.info(f"[Channel {self.name}] Loading {kind}: {path}")

        if kind == "image":
            reader = QImageReader(path)
            reader.setAutoTransform(True)      # Respects EXIF orientation
            img = reader.read()
            if img.isNull():
                self._fail_later(token, f"Could not read image: {reader.errorString()}")
                return
            self.image = img.convertToFormat(QImage.Format_RGB32)
            self.still = StillLayer(self.image)
            QTimer.singleShot(0, lambda: self._emit_ready(token))

        elif kind == "gif":
            # Used for .gif and animated .webp (both decoded by QMovie).
            movie = QMovie(path)
            if not movie.isValid():
                movie.deleteLater()
                self._fail_later(token, "Invalid or unreadable animation (GIF/WebP)")
                return
            self.movie = movie
            movie.frameChanged.connect(lambda _n, t=token: self._on_gif_frame(t))
            movie.finished.connect(lambda t=token: self._on_gif_finished(t))
            movie.start()

        elif kind == "video":
            # Used for .mp4/.avi/.wmv/.mov and also .webm/.mkv/.m4v.
            self.player.setSource(QUrl.fromLocalFile(path))
            self.player.play()                 # First frame arrives through the sink

    def _fail_later(self, token, msg):
        """Emits `failed` on the next event-loop turn (only if the content is still current)."""
        QTimer.singleShot(0, lambda: self.failed.emit(self, msg) if token == self.token else None)

    def _emit_ready(self, token):
        """Emits `ready` once, and only if this content has not been replaced meanwhile."""
        if token == self.token and not self._ready_emitted:
            self._ready_emitted = True
            self.ready.emit(self)

    # ---------------------------------------------------------------- audio
    def set_audio(self, enabled: bool, volume_pct: int):
        """
        Applies the sound settings to this channel's audio output.
        volume_pct is 0..200. NOTE: Qt's QAudioOutput clamps its volume to 0.0..1.0, so
        values above 100 % reach the player as 100 % (the maximum Qt allows).
        """
        vol = max(0.0, volume_pct / 100.0)
        self.audio.setVolume(min(1.0, vol) if enabled else 0.0)
        self.audio.setMuted(not enabled or vol <= 0.0)

    # ---------------------------------------------------------------- pause / resume
    def pause(self):
        if self.kind == "video":
            self.player.pause()
        elif self.kind == "gif" and self.movie is not None:
            self.movie.setPaused(True)

    def resume(self):
        if self.kind == "video":
            self.player.play()
        elif self.kind == "gif" and self.movie is not None:
            self.movie.setPaused(False)

    # ---------------------------------------------------------------- GIF callbacks
    def _on_gif_frame(self, token):
        # Ignore frames from a previous (already unloaded) movie.
        if token != self.token or self.movie is None:
            return
        img = self.movie.currentImage()
        if img.isNull():
            return
        self.image = img
        self._gif_frames_seen += 1
        if not self._ready_emitted:
            self._ready_emitted = True
            self.ready.emit(self)
        self.frame_changed.emit(self)

    def _on_gif_finished(self, token):
        # Loop animated files forever (the Engine timer decides when to switch).
        if token == self.token and self.movie is not None and self._gif_frames_seen > 1:
            QTimer.singleShot(0, lambda: self.movie.start() if token == self.token and self.movie else None)

    # ---------------------------------------------------------------- video callbacks
    def _on_video_frame(self, frame):
        if self.kind != "video" or not frame.isValid():
            return
        img = frame.toImage()
        if img.isNull():
            return
        self.image = img
        if not self._ready_emitted:
            self._ready_emitted = True
            self.ready.emit(self)
        self.frame_changed.emit(self)

    def _on_status(self, status):
        if self.kind == "video" and status == QMediaPlayer.MediaStatus.EndOfMedia:
            logging.info(f"[Channel {self.name}] End of video (EndOfMedia): {self.path}")
            self.ended.emit(self)

    def _on_error(self, error, error_string):
        if self.kind == "video" and error != QMediaPlayer.Error.NoError:
            self.failed.emit(self, f"Video error ({error}): {error_string}")


# ======================================================================================
# 7b. STARTUP SCREENSHOT (replaces the black background shown before the first file loads)
# ======================================================================================
def grab_desktop_screenshot():
    """
    Captures the whole virtual desktop (all monitors) as a QImage.
    Called at the very beginning of the program, BEFORE any of our windows exist and
    before any folder is scanned, so the picture shows exactly what the user was seeing.
    Returns None if the capture fails (the program then simply keeps the old black start).
    """
    try:
        screens = QApplication.screens()
        if not screens:
            return None
        primary = QApplication.primaryScreen()
        vg = primary.virtualGeometry()
        scale = max(s.devicePixelRatio() for s in screens)
        img = QImage(max(1, round(vg.width() * scale)), max(1, round(vg.height() * scale)),
                     QImage.Format_RGB32)
        img.fill(Qt.black)
        painter = QPainter(img)
        painter.setRenderHint(QPainter.SmoothPixmapTransform, True)
        for scr in screens:
            pix = scr.grabWindow(0)
            if pix.isNull():
                continue
            g = scr.geometry()
            target = QRectF((g.x() - vg.x()) * scale, (g.y() - vg.y()) * scale,
                            g.width() * scale, g.height() * scale)
            painter.drawPixmap(target, pix, QRectF(pix.rect()))
        painter.end()
        logging.info(f"Startup screenshot captured ({img.width()}x{img.height()}).")
        return img
    except Exception:
        logging.exception("Could not capture the startup screenshot")
        return None


# ======================================================================================
# 7c. TEXT FILES (Famous_Quotes_*.txt, Biblical_verses_*.txt, Motivational_Words_*.txt)
# ======================================================================================
def find_text_files():
    """Names of the .txt files in the program folder whose name starts with a known prefix."""
    names = []
    try:
        for n in sorted(os.listdir(APP_DIR), key=str.lower):
            norm = n.lower().replace(" ", "_")
            if norm.endswith(".txt") and norm.startswith(TEXT_PREFIXES):
                names.append(n)
    except Exception:
        logging.exception("Could not list the text files")
    return names


def _decode_bytes(raw: bytes) -> str:
    """Decodes a text file whatever its encoding (UTF-8/16/32 with or without BOM, ANSI)."""
    if raw.startswith(b"\xff\xfe\x00\x00") or raw.startswith(b"\x00\x00\xfe\xff"):
        return raw.decode("utf-32", errors="replace")
    if raw.startswith(b"\xff\xfe") or raw.startswith(b"\xfe\xff"):
        return raw.decode("utf-16", errors="replace")          # BOM tells the byte order
    if raw.startswith(b"\xef\xbb\xbf"):
        return raw[3:].decode("utf-8", errors="replace")
    if b"\x00" in raw[:4096]:
        # UTF-16 without BOM: the NUL bytes sit at odd (LE) or even (BE) positions.
        sample = raw[:4096]
        enc = "utf-16-le" if sample[1::2].count(0) >= sample[0::2].count(0) else "utf-16-be"
        return raw.decode(enc, errors="replace")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        return raw.decode("cp1252", errors="replace")


def _fix_mojibake(text: str) -> str:
    """Repairs UTF-8 text that was saved after being misread as ANSI (e.g. 'Ã©' -> 'é')."""
    if any(m in text for m in ("Ã", "Â", "â€")):
        try:
            return text.encode("cp1252").decode("utf-8")
        except (UnicodeEncodeError, UnicodeDecodeError):
            pass
    return text


def read_text_lines(path):
    """Reads every non-empty line of a text file, fixing encoding problems."""
    try:
        with open(path, "rb") as f:
            raw = f.read()
    except Exception:
        logging.exception(f"Could not read {path}")
        return []
    text = _fix_mojibake(_decode_bytes(raw)).replace("\x00", "").replace("\ufeff", "")
    return [ln.strip() for ln in text.splitlines() if ln.strip()]


# ======================================================================================
# 8. ENGINE: DUAL-CHANNEL HYBRID PLAYER + CROSSFADE + RANDOM SELECTION
# ======================================================================================
class Engine(QObject):
    """
    Wallpaper brain.

    * Two channels (A and B). One is ACTIVE (visible) and the other remains FREE to preload
      the next item. When the free one delivers its first frame, the last frame of the
      active one is frozen (snapshot) and a crossfade runs between the snapshot and the
      new content (which is already playing). Then the channels alternate.
    * Everything is drawn with paint() onto ONE widget (WallpaperCanvas).
    """
    now_playing = Signal(str)
    paused_changed = Signal(bool)
    counts_changed = Signal(int, int, int, int, int)   # wallpapers, animated, gifs, images, videos
    _scan_done = Signal(str, list, bool, int)

    def __init__(self, config: Config, parent=None):
        super().__init__(parent)
        self.config = config
        self.mode = config["scaling"]
        self.canvas = None

        # One file list ("pool") per category, filled by the background scanner.
        self.pools = {g: [] for g in GROUPS}
        # Randomly shuffled queues to cycle through ALL items of each category
        # before any item repeats.
        self._queues = {g: [] for g in GROUPS}

        # --- Dual channel ---
        self.channels = [MediaChannel("A", self), MediaChannel("B", self)]
        self.sound_enabled = bool(config["sound_enabled"])
        self.volume = int(config["volume"])
        for ch in self.channels:
            ch.set_audio(self.sound_enabled, self.volume)
            ch.ready.connect(self._on_ready)
            ch.ended.connect(self._on_ended)
            ch.failed.connect(self._on_failed)
            ch.frame_changed.connect(self._on_frame)
        self.active = None       # Channel currently visible
        self.pending = None      # Channel that is preloading the next item
        self.out_layer = None    # Frozen snapshot of the outgoing content (for the crossfade)
        self.backdrop = None     # Blurred backdrop used behind "Fit" content
        self.startup_layer = None    # Desktop screenshot shown until the first file is ready
        self._startup_active = False # True while the screenshot is still part of the picture

        # --- Texts (quotes / verses / words) ---
        self.texts_enabled = bool(config["texts_enabled"])
        self.text_lines = []         # All lines loaded from the selected files
        self._text_queue = []        # Shuffled lines (each one is shown before any repeats)
        self.text_cur = None         # Text of the wallpaper that is on screen
        self.text_out = None         # Text of the outgoing wallpaper (fades out)
        self.reload_texts()

        # --- Crossfade ---
        self.fade = 1.0
        self.anim = QVariantAnimation(self)
        self.anim.setDuration(FADE_MS)
        self.anim.setStartValue(0.0)
        self.anim.setEndValue(1.0)
        self.anim.setEasingCurve(QEasingCurve.InOutSine)
        self.anim.valueChanged.connect(self._on_fade_value)
        self.anim.finished.connect(self._on_fade_finished)

        # --- Timers ---
        # rotate_timer: switches image/GIF/animated-WebP after the configured interval.
        self.rotate_timer = QTimer(self)
        self.rotate_timer.setSingleShot(True)
        self.rotate_timer.timeout.connect(self.next_item)
        # load_timeout: discards a file that never delivers its first frame.
        self.load_timeout = QTimer(self)
        self.load_timeout.setSingleShot(True)
        self.load_timeout.timeout.connect(self._on_load_timeout)

        self.paused = False
        self._remaining_ms = -1
        self._fail_count = 0

        # --- Background folder scanning ---
        # Generation counters: a scan result is ignored if a newer scan was started.
        self._scan_gen = {g: 0 for g in GROUPS}
        # Categories whose very first scan has not finished yet (used at startup).
        self._startup_pending = set(GROUPS)
        self._scan_done.connect(self._on_scan_done)

    # ------------------------------------------------------------------ utilities
    def set_canvas(self, canvas):
        self.canvas = canvas
        self.request_repaint()

    # ------------------------------------------------------------------ texts
    def reload_texts(self):
        """Reads the selected text files again and rebuilds the shuffled queue."""
        names = self.config["text_files"]
        available = find_text_files()
        if names is None:
            names = available
        lines = []
        for n in names:
            if n in available:
                lines.extend(read_text_lines(os.path.join(APP_DIR, n)))
        self.text_lines = lines
        self._text_queue = []
        logging.info(f"Texts loaded: {len(lines)} lines from {len([n for n in names if n in available])} file(s).")

    def _next_text(self):
        """Random line; every line is shown once before any of them repeats."""
        if not self.text_lines:
            return None
        if not self._text_queue:
            q = list(self.text_lines)
            random.shuffle(q)
            if len(q) > 1 and q[-1] == self.text_cur:
                q[0], q[-1] = q[-1], q[0]
            self._text_queue = q
        return self._text_queue.pop()

    def _text_for(self, chan):
        """Text for a channel's content, or None (disabled / GIF / video / no lines)."""
        if (not self.texts_enabled or chan is None or chan.group not in TEXT_GROUPS):
            return None
        return self._next_text()

    def set_texts(self, enabled: bool, reload: bool = False):
        """Applies the checkbox / file selection live and refreshes the current text."""
        self.texts_enabled = bool(enabled)
        if reload:
            self.reload_texts()
        self.text_out = None
        self.text_cur = self._text_for(self.active)
        self.request_repaint()

    def set_startup_screenshot(self, image):
        """Uses a desktop screenshot as the initial background (instead of black)."""
        if image is None or image.isNull():
            return
        self.startup_layer = StillLayer(image)
        self._startup_active = True
        self.request_repaint()

    def _drop_startup(self):
        """The first real content is on screen: the screenshot is no longer needed."""
        self._startup_active = False
        self.startup_layer = None

    def request_repaint(self):
        if self.canvas is not None:
            try:
                self.canvas.refresh()
            except RuntimeError:
                # The C++ widget was deleted (window rebuilt): forget it.
                self.canvas = None

    def set_scaling(self, mode: str):
        self.mode = mode
        self.request_repaint()

    def set_sound(self, enabled: bool, volume: int):
        """Applies the video sound settings (on/off + volume 0..200 %) to both channels, live."""
        self.sound_enabled = bool(enabled)
        self.volume = int(volume)
        for ch in self.channels:
            ch.set_audio(self.sound_enabled, self.volume)

    def set_interval(self, seconds: int):
        """Applies a new rotation interval (resets timer if an image/GIF is active)."""
        if (self.active is not None and self.active.kind != "video"
                and not self.paused and self.rotate_timer.isActive()):
            self.rotate_timer.start(seconds * 1000)

    def _emit_counts(self):
        """Tells the settings window how many files each category currently holds."""
        self.counts_changed.emit(*(len(self.pools[g]) for g in GROUPS))

    def _shuffle_group(self, group: str):
        """Computes/shuffles the random order of all items in a category."""
        items = list(self.pools[group])
        random.shuffle(items)
        current = self.active.path if self.active is not None else None
        if len(items) > 1 and items[-1] == current:
            # The queue is consumed with pop() (from the end): avoid showing the
            # item that is already on screen as the first one of the new cycle.
            items[0], items[-1] = items[-1], items[0]
        self._queues[group] = items
        logging.debug(f"Random order computed for '{group}': {len(items)} items.")

    def _pop_next_from_group(self, group: str):
        """Returns the next random file from the category, ensuring all items are visited."""
        pool = self.pools[group]
        if not pool:
            self._queues[group] = []
            return None
        # Drop queue entries that are no longer in the current pool (removed folders/files).
        pool_set = set(pool)
        self._queues[group] = [p for p in self._queues[group] if p in pool_set]
        # Queue exhausted: start a new random cycle.
        if not self._queues[group]:
            self._shuffle_group(group)
        if not self._queues[group]:
            return None
        return self._queues[group].pop()

    def _selected_groups(self):
        """Categories that have at least one folder configured."""
        return [g for g in GROUPS if bool(self.config[GROUP_CONFIG_KEYS[g]])]

    @staticmethod
    def _group_weights(active):
        """
        Returns {category: probability} for the given active categories.
          * Both tiers present   -> primary tier 2/3, secondary tier 1/3.
          * Only primary present -> primary tier takes 1.
          * Only secondary present -> secondary tier takes 1.
        Inside a tier, the present categories split its share equally.
        """
        prim = [g for g in PRIMARY_GROUPS if g in active]
        sec = [g for g in SECONDARY_GROUPS if g in active]
        if prim and sec:
            tp, ts = PRIMARY_WEIGHT, SECONDARY_WEIGHT
        elif prim:
            tp, ts = 1.0, 0.0
        elif sec:
            tp, ts = 0.0, 1.0
        else:
            return {}
        weights = {g: tp / len(prim) for g in prim}
        weights.update({g: ts / len(sec) for g in sec})
        return weights

    # ------------------------------------------------------------------ folder scanning
    def start_scan(self, group: str, apply_first: bool = False, reshuffle: bool = True):
        """
        Scans (including subfolders) the folders of one category in a background thread.
        If apply_first=True, displays an item from that category immediately upon completion.
        """
        folders = list(self.config[GROUP_CONFIG_KEYS[group]])
        exts = GROUP_EXTS[group]
        self._scan_gen[group] += 1
        gen = self._scan_gen[group]
        threading.Thread(
            target=self._scan_worker, args=(group, folders, exts, apply_first, reshuffle, gen), daemon=True
        ).start()

    def _scan_worker(self, group, folders, exts, apply_first, reshuffle, gen):
        """Runs in a worker thread: walks the folders and collects matching files."""
        files, seen = [], set()
        try:
            for folder in folders:
                if not folder or not os.path.isdir(folder):
                    continue
                for root, _dirs, names in os.walk(folder):
                    for n in names:
                        if os.path.splitext(n)[1].lower() in exts:
                            full = os.path.join(root, n)
                            # Normalize the path so the same file is never added twice
                            # (e.g. when a folder and its subfolder are both configured).
                            norm = os.path.normcase(os.path.abspath(full))
                            if norm not in seen:
                                seen.add(norm)
                                files.append(full)
        except Exception:
            logging.exception(f"Error scanning {group}")
        # Hand the result back to the GUI thread through a signal.
        self._scan_done.emit(group, files, apply_first, gen)

    def _on_scan_done(self, group, files, apply_first, gen):
        """GUI thread: receives the scan result of one category."""
        if gen != self._scan_gen[group]:
            return  # A newer scan of this category is already running: ignore this one
        self.pools[group] = files
        self._shuffle_group(group)
        logging.info(f"Scan of {group}: {len(files)} files")
        self._emit_counts()
        self._startup_pending.discard(group)

        if apply_first:
            self.next_item(forced=group)
        elif not self._startup_pending and self.active is None and self.pending is None:
            # All categories finished their first scan and nothing is showing yet.
            self.next_item()

    # ------------------------------------------------------------------ random selection
    def _choose(self, forced=None):
        """
        Picks the next file. The probability is recalculated EVERY time a file is needed:
          1) Weights come from the categories that have folders (see _group_weights).
          2) A category is drawn with those weights.
          3) If the drawn category has no files yet (e.g. still scanning, or empty
             folders), the weights are recalculated using only categories that do have files.
        Within a category, items are cycled randomly so none repeats before all were shown.
        """
        selected = self._selected_groups()
        if not selected:
            return None

        if forced in selected and self.pools[forced]:
            # A folder was just added to this category: show something from it right away.
            chosen_group = forced
        else:
            weights = self._group_weights(selected)
            chosen_group = random.choices(list(weights), weights=list(weights.values()))[0]
            if not self.pools[chosen_group]:
                available = [g for g in selected if self.pools[g]]
                if not available:
                    return None
                weights = self._group_weights(available)
                chosen_group = random.choices(list(weights), weights=list(weights.values()))[0]
            logging.debug("Weights: " + ", ".join(f"{g}={w:.3f}" for g, w in weights.items())
                          + f" -> {chosen_group}")

        path = self._pop_next_from_group(chosen_group)
        if path is None:
            return None
        return path, kind_for_path(path), chosen_group

    # ------------------------------------------------------------------ next item
    def next_item(self, forced=None):
        """Picks the next random item and preloads it into the free channel."""
        self.finish_fade_now()
        if self.paused:
            self.set_paused(False)
        choice = self._choose(forced)
        if choice is None:
            logging.info("No files to display (empty or unconfigured folders).")
            return
        path, kind, group = choice
        self._begin_load(path, kind, group)

    def _begin_load(self, path, kind, group=None):
        """Loads the chosen file into the channel that is NOT currently active."""
        if self.pending is not None:
            self.pending.unload()
        free = self.channels[1] if self.active is self.channels[0] else self.channels[0]
        self.pending = free
        self.load_timeout.start(LOAD_TIMEOUT_MS)
        free.load(path, kind)
        free.group = group      # (load() clears it, so it is set afterwards)

    # ------------------------------------------------------------------ channel events
    def _on_ready(self, chan):
        """Pending channel now has its first frame: start the crossfade."""
        if chan is not self.pending:
            return
        self.load_timeout.stop()
        self.pending = None
        self._fail_count = 0
        self.finish_fade_now()

        old = self.active
        if old is not None and old.image is not None:
            # Freeze what is on screen now: it becomes the outgoing layer of the crossfade.
            # NOTE: this must happen BEFORE the backdrop is replaced below, because the
            # snapshot is drawn with the OLD backdrop (the one that belongs to the old content).
            composite = self._render_active_snapshot()
            self.out_layer = StillLayer(composite if composite is not None else chan.image.copy())
        else:
            # First item after startup: there is nothing to fade out from.
            self.out_layer = None

        # Blurred copy of the NEW content, used as backdrop behind "Fit" mode.
        # It is created ALWAYS (also for the very first item after startup), so the
        # blurred background is visible from the first image/GIF/video/animation.
        # (blur_radius=28.0 also looks very good; 10.0 is lighter on the CPU.)
        if chan.image is not None and not chan.image.isNull():
            self.backdrop = StillLayer(chan.image.copy(), blur_radius=10.0)
        else:
            self.backdrop = None

        if old is not None:
            old.unload()    # Free the old channel so it can preload the next item

        self.active = chan

        # New text for this wallpaper (None for GIFs, videos or when texts are disabled).
        self.text_out = self.text_cur if old is not None else None
        self.text_cur = self._text_for(chan)

        # Images, GIFs and animated WebP rotate by timer; videos rotate when they end.
        self.rotate_timer.stop()
        if chan.kind != "video" and not self.paused:
            self.rotate_timer.start(self.config["interval_seconds"] * 1000)

        # Start the crossfade.
        self.fade = 0.0
        self.anim.start()
        if self.paused:
            # A file finished loading while paused (e.g. a game is running): keep it frozen.
            chan.pause()
            self.anim.pause()
            self._remaining_ms = -1
        self.request_repaint()

        label = {"image": "Image", "gif": "GIF", "video": "Video"}[chan.kind]
        # Files from the "Animated Wallpapers" category get an explicit label in the UI.
        if os.path.splitext(chan.path)[1].lower() in ANIMATED_EXTS:
            label = "Animated"
        self.now_playing.emit(f"{label}: {os.path.basename(chan.path)}")
        logging.info(f"Showing {label}: {chan.path}")

    def _on_ended(self, chan):
        """A video finished: move on to the next item."""
        if chan is self.active and chan.kind == "video":
            QTimer.singleShot(0, self.next_item)

    def _on_frame(self, chan):
        """A new GIF/video frame arrived: redraw if it belongs to the visible channel."""
        if chan is self.active:
            self.request_repaint()

    def _on_failed(self, chan, msg):
        """A file failed to load/play: remove it from the pools and try another one."""
        if chan is not self.pending and chan is not self.active:
            return
        logging.error(f"[Channel {chan.name}] {msg} | File: {chan.path}")
        bad = chan.path
        # Remove the broken file from every pool and queue so it is not picked again.
        for g in GROUPS:
            if bad in self.pools[g]:
                self.pools[g] = [p for p in self.pools[g] if p != bad]
            if bad in self._queues[g]:
                self._queues[g] = [p for p in self._queues[g] if p != bad]
        self._emit_counts()

        if chan is self.pending:
            self.pending = None
            self.load_timeout.stop()
            chan.unload()
        self._fail_count += 1
        if self._fail_count <= MAX_CONSECUTIVE_FAILS:
            QTimer.singleShot(100, self.next_item)
        else:
            logging.error("Too many consecutive failures: retrying in 30 s.")
            self._fail_count = 0
            self.rotate_timer.start(30000)

    def _on_load_timeout(self):
        """The pending file never produced a frame within LOAD_TIMEOUT_MS."""
        if self.pending is not None:
            self._on_failed(self.pending, "Timed out while loading the file")

    # ------------------------------------------------------------------ crossfade
    def _on_fade_value(self, value):
        self.fade = float(value)
        self.request_repaint()

    def _on_fade_finished(self):
        self.fade = 1.0
        self.out_layer = None   # The outgoing snapshot is no longer needed
        self.text_out = None
        if self.active is not None:
            self._drop_startup()
        self.request_repaint()

    def finish_fade_now(self):
        """Ends any running crossfade immediately."""
        if self.anim.state() != QVariantAnimation.Stopped:
            self.anim.stop()
        self.fade = 1.0
        self.out_layer = None
        self.text_out = None
        if self.active is not None:
            self._drop_startup()

    # ------------------------------------------------------------------ pause / resume
    def set_paused(self, paused: bool):
        if paused == self.paused:
            return
        self.paused = paused
        act = self.active
        if paused:
            # Remember how much time was left so the rotation continues where it stopped.
            self._remaining_ms = self.rotate_timer.remainingTime() if self.rotate_timer.isActive() else -1
            self.rotate_timer.stop()
            if act is not None:
                act.pause()
            if self.anim.state() == QVariantAnimation.Running:
                self.anim.pause()
        else:
            if act is not None:
                act.resume()
            if self.anim.state() == QVariantAnimation.Paused:
                self.anim.resume()
            if act is not None and act.kind != "video":
                ms = self._remaining_ms if self._remaining_ms > 0 else self.config["interval_seconds"] * 1000
                self.rotate_timer.start(ms)
        logging.info("Playback " + ("paused" if paused else "resumed"))
        self.paused_changed.emit(paused)

    def toggle_pause(self):
        self.set_paused(not self.paused)

    # ------------------------------------------------------------------ drawing
    def paint(self, p: QPainter, rect, dpr: float):
        """Draws the outgoing snapshot and the active content (with the current fade)."""
        p.setRenderHint(QPainter.SmoothPixmapTransform, True)
        size = rect.size()

        # 0) Startup screenshot (replaces the black background until the first fade ends).
        if self._startup_active and self.startup_layer is not None:
            p.setOpacity(1.0)
            p.drawPixmap(0, 0, self.startup_layer.pixmap(size, dpr, SCALE_FILL))

        # 1) Outgoing content (fully opaque, the new one fades in on top of it).
        if self.out_layer is not None:
            p.setOpacity(1.0)
            p.drawPixmap(0, 0, self.out_layer.pixmap(size, dpr, self.mode))

        # 2) Active content with opacity = fade.
        act = self.active
        if act is not None and act.image is not None and not act.image.isNull():
            if self.fade >= 1.0 or not self._needs_backdrop():
                p.setOpacity(self.fade)
                self._draw_active(p, size, dpr)
            else:
                # Backdrop + image must fade TOGETHER: compose them in an off-screen
                # buffer first and then blend that buffer with the fade opacity.
                buf = QImage(max(1, round(size.width() * dpr)), max(1, round(size.height() * dpr)),
                             QImage.Format_ARGB32_Premultiplied)
                buf.setDevicePixelRatio(dpr)
                buf.fill(Qt.transparent)
                bp = QPainter(buf)
                bp.setRenderHint(QPainter.SmoothPixmapTransform, True)
                self._draw_active(bp, size, dpr)
                bp.end()
                p.setOpacity(self.fade)
                p.drawImage(0, 0, buf)

        # 3) Texts (bottom-center): the old one fades out while the new one fades in.
        if self.text_out and self.fade < 1.0:
            p.setOpacity(1.0 - self.fade)
            self._draw_text(p, rect, self.text_out)
        if self.text_cur:
            p.setOpacity(self.fade)
            self._draw_text(p, rect, self.text_cur)
        p.setOpacity(1.0)

    def _draw_text(self, p: QPainter, rect, text: str):
        """Yellow text with a thin black outline, centered at the bottom of the primary monitor's work area."""
        try:
            W, H = rect.width(), rect.height()
            # Work area of the primary monitor (excludes the taskbar), in canvas pixels.
            area = QRectF(0, 0, W, H)
            try:
                d = self.canvas.devicePixelRatioF() if self.canvas is not None else 1.0
                ag = QApplication.primaryScreen().availableGeometry()
                wa = QRectF(ag.x() * d, ag.y() * d, ag.width() * d, ag.height() * d).intersected(area)
                if wa.width() > 100 and wa.height() > 100:
                    area = wa
            except Exception:
                pass

            px = max(14, round(area.height() * 0.026))      # Font size relative to the screen
            font = QFont("Segoe UI", 10)
            font.setPixelSize(px)
            font.setWeight(QFont.DemiBold)
            p.setFont(font)

            margin = round(px * 0.8)      # Small gap above the taskbar
            max_w = int(area.width() * 0.70)
            flags = int(Qt.TextWordWrap) | int(Qt.AlignHCenter) | int(Qt.AlignTop)
            bound = p.fontMetrics().boundingRect(QRect(0, 0, max_w, int(area.height())), flags, text)
            box = QRectF(area.center().x() - bound.width() / 2.0,
                         area.bottom() - margin - bound.height(),
                         bound.width() + 2, bound.height() + 2)

            o = max(1, round(px / 14))                      # Thin outline thickness
            p.setPen(QColor(0, 0, 0))
            for dx in range(-o, o + 1):
                for dy in range(-o, o + 1):
                    if dx or dy:
                        p.drawText(box.translated(dx, dy), flags, text)
            p.setPen(QColor(TEXT_COLOR))
            p.drawText(box, flags, text)
        except Exception:
            logging.exception("Error drawing the text")

    def _needs_backdrop(self) -> bool:
        """The blurred backdrop is only needed in 'Fit' mode (to fill the black bars)."""
        act = self.active
        return act is not None and self.mode == SCALE_FIT and self.backdrop is not None

    def _draw_active(self, p: QPainter, size, dpr: float):
        """Draws the active channel's current frame (plus the backdrop in 'Fit' mode)."""
        act = self.active
        if self._needs_backdrop():
            p.drawPixmap(0, 0, self.backdrop.pixmap(size, dpr, SCALE_FILL))
        if act.still is not None:
            # Static image: use the cached, already-scaled pixmap.
            p.drawPixmap(0, 0, act.still.pixmap(size, dpr, self.mode))
            return
        # GIF / animated WebP / video: scale every frame on the fly.
        target, source = compute_rects(
            act.image.width(), act.image.height(), size.width(), size.height(), self.mode
        )
        p.drawImage(target, act.image, source)

    def _render_active_snapshot(self):
        """Renders the current screen content into an image (used as crossfade 'out' layer)."""
        act = self.active
        if (act is None or act.image is None or act.image.isNull()
                or not self._needs_backdrop() or self.canvas is None):
            return None
        try:
            dpr = self.canvas.devicePixelRatioF()
            size = self.canvas.size()
            img = QImage(max(1, round(size.width() * dpr)), max(1, round(size.height() * dpr)),
                         QImage.Format_RGB32)
            img.setDevicePixelRatio(dpr)
            img.fill(Qt.black)
            sp = QPainter(img)
            sp.setRenderHint(QPainter.SmoothPixmapTransform, True)
            self._draw_active(sp, size, dpr)
            sp.end()
            img.setDevicePixelRatio(1.0)
            return img
        except RuntimeError:
            return None

    # ------------------------------------------------------------------ shutdown
    def shutdown(self):
        """Stops timers, animation and both channels."""
        self.rotate_timer.stop()
        self.load_timeout.stop()
        self.anim.stop()
        for ch in self.channels:
            ch.unload()


# ======================================================================================
# 9. CANVAS: THE WIDGET WHERE EVERYTHING IS DRAWN (images, GIFs, videos, transitions)
# ======================================================================================
class WallpaperCanvas(QVideoWidget):
    """
    A QVideoWidget is used (instead of a plain QWidget) because it composites well
    when embedded in the desktop. We render each frame ourselves into a QImage and
    push it to the widget's video sink.
    """
    def __init__(self, engine: Engine, parent=None):
        super().__init__(parent)
        self.engine = engine
        self.setFocusPolicy(Qt.NoFocus)
        self.setAspectRatioMode(Qt.KeepAspectRatioByExpanding)
        self._pending = False       # True while a repaint is already scheduled
        self._frames_sent = 0

    def refresh(self):
        """Schedules a repaint (coalescing many requests into one every ~8 ms)."""
        if not self._pending:
            self._pending = True
            QTimer.singleShot(8, self._render_and_push)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self.refresh()

    def _render_and_push(self):
        """Composes the full frame with Engine.paint() and sends it to the video sink."""
        self._pending = False
        try:
            dpr = self.devicePixelRatioF()
            w = max(2, round(self.width() * dpr))
            h = max(2, round(self.height() * dpr))
            if w < 16 or h < 16:
                return      # Window not sized yet
            img = QImage(w, h, QImage.Format_RGB32)
            p = QPainter(img)
            p.fillRect(img.rect(), Qt.black)
            self.engine.paint(p, QRect(0, 0, w, h), 1.0)
            p.end()
            self.videoSink().setVideoFrame(QVideoFrame(img))
            self._frames_sent += 1
            if self._frames_sent == 1:
                logging.info(f"First frame sent to video widget ({w}x{h}, dpr={dpr}).")
        except RuntimeError:
            pass    # Widget deleted while a repaint was pending
        except Exception:
            logging.exception("Error composing/sending a frame")


# ======================================================================================
# 10. WALLPAPER WINDOW (ORIGINAL BASE: anchoring behind desktop icons)
# ======================================================================================
class WallpaperWindow(QMainWindow):
    def __init__(self, engine: Engine):
        super().__init__()
        self.engine = engine
        self.parent_target = None   # Progman or WorkerW that hosts us
        self.attached = False
        self.started = False
        self.started_at = 0.0

        self.setWindowFlags(Qt.FramelessWindowHint | Qt.Tool)
        self.setStyleSheet("background-color: black;")
        self.setContentsMargins(0, 0, 0, 0)

        self.canvas = WallpaperCanvas(engine, self)
        self.setCentralWidget(self.canvas)
        engine.set_canvas(self.canvas)

    def attach_to_desktop(self):
        """Re-parents this window into the desktop, right behind the icons layer."""
        progman = user32.FindWindowW("Progman", None)
        if not progman:
            logging.error("Progman not found.")
            return False

        dump_window_tree(progman, "Progman BEFORE 0x052C")

        # Ask Progman to spawn the WorkerW window (undocumented message 0x052C).
        result = wintypes.ULONG()
        user32.SendMessageTimeoutW(progman, 0x052C, 0xD, 0x1, 0x0000, 1000, ctypes.byref(result))

        dump_window_tree(progman, "Progman AFTER 0x052C")

        # Find the window that contains the desktop icons (SHELLDLL_DefView).
        shelldll = user32.FindWindowExW(progman, None, "SHELLDLL_DefView", None)
        parent_target = progman

        if not shelldll:
            workerw = None
            while True:
                workerw = user32.FindWindowExW(progman, workerw, "WorkerW", None)
                if not workerw:
                    break
                shelldll = user32.FindWindowExW(workerw, None, "SHELLDLL_DefView", None)
                if shelldll:
                    parent_target = workerw
                    break

        if not shelldll:
            logging.error("SHELLDLL_DefView not found in Progman or child WorkerW windows.")
            return False

        hwnd = int(self.winId())
        width = user32.GetSystemMetrics(SM_CXVIRTUALSCREEN)
        height = user32.GetSystemMetrics(SM_CYVIRTUALSCREEN)
        logging.info(f"Our HWND={hex(hwnd)} | Target Parent={hex(parent_target)} | SHELLDLL={hex(shelldll)}")

        # Turn our popup window into a child window.
        style = user32.GetWindowLongPtrW(hwnd, GWL_STYLE)
        style = (style & ~WS_POPUP) | WS_CHILD | WS_VISIBLE
        user32.SetWindowLongPtrW(hwnd, GWL_STYLE, style)

        # Click-through, never focused, hidden from the taskbar.
        ex_style = user32.GetWindowLongPtrW(hwnd, GWL_EXSTYLE)
        user32.SetWindowLongPtrW(
            hwnd, GWL_EXSTYLE,
            ex_style | WS_EX_TRANSPARENT | WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW
        )

        ctypes.set_last_error(0)
        prev_parent = user32.SetParent(hwnd, parent_target)
        err_parent = ctypes.get_last_error()
        logging.info(f"SetParent executed. Previous parent={prev_parent}, Error={err_parent}")

        # Place us right BEHIND the icons view (z-order: after SHELLDLL_DefView).
        ctypes.set_last_error(0)
        ok_pos = user32.SetWindowPos(
            hwnd,
            shelldll,
            0, 0, width, height,
            SWP_NOACTIVATE | SWP_SHOWWINDOW | SWP_FRAMECHANGED
        )
        err_pos = ctypes.get_last_error()
        logging.info(f"SetWindowPos executed. Result={ok_pos}, Error={err_pos}")

        dump_window_tree(parent_target, "Parent Target FINAL")

        self.parent_target = parent_target
        self.attached = True
        return True

    def is_attached(self) -> bool:
        """True if our window still exists and is still a child of the desktop host."""
        if not (self.started and self.attached and self.parent_target):
            return False
        try:
            hwnd = int(self.winId())
        except RuntimeError:
            return False
        if not user32.IsWindow(hwnd) or not user32.IsWindow(self.parent_target):
            return False
        return user32.GetParent(hwnd) == self.parent_target

    def set_wallpaper_visible(self, visible: bool):
        """
        Light shutdown: hides / shows the native wallpaper window without destroying it.
        Used while another program runs fullscreen (the engine is paused at the same time).
        Content stays loaded, so nothing needs to be reloaded when it comes back.
        """
        if not (self.started and self.attached):
            return
        try:
            hwnd = int(self.winId())
            if not user32.IsWindow(hwnd):
                return
            currently = bool(user32.IsWindowVisible(hwnd))
            if visible == currently:
                return
            user32.ShowWindow(hwnd, SW_SHOWNA if visible else SW_HIDE)
            logging.info("Wallpaper window " + ("shown" if visible else "hidden") + ".")
        except RuntimeError:
            pass    # Window already deleted

    def start(self):
        """Sizes the window to the whole virtual desktop, shows it and anchors it."""
        width = user32.GetSystemMetrics(SM_CXVIRTUALSCREEN)
        height = user32.GetSystemMetrics(SM_CYVIRTUALSCREEN)
        self.setGeometry(0, 0, width, height)

        self.started = True
        self.started_at = time.monotonic()
        self.show()

        # Give Qt a moment to create the native window before re-parenting it.
        QTimer.singleShot(200, self.attach_to_desktop)

    def stop_and_exit(self):
        logging.info("Closing program by hotkey/event...")
        user32.UnregisterHotKey(None, HOTKEY_ID)
        self.close()
        QApplication.quit()


# ======================================================================================
# 11. ICON (generated in code: no external files required)
# ======================================================================================
def make_app_icon() -> QIcon:
    """Draws a purple-to-cyan rounded square with a white 'F' and returns it as an icon."""
    pix = QPixmap(64, 64)
    pix.fill(Qt.transparent)
    p = QPainter(pix)
    p.setRenderHint(QPainter.Antialiasing, True)
    grad = QLinearGradient(0, 0, 64, 64)
    grad.setColorAt(0.0, QColor("#7b5cff"))
    grad.setColorAt(1.0, QColor("#19c3e6"))
    p.setBrush(grad)
    p.setPen(Qt.NoPen)
    p.drawRoundedRect(2, 2, 60, 60, 16, 16)
    p.setPen(QColor("white"))
    font = QFont("Segoe UI", 30, QFont.Bold)
    p.setFont(font)
    p.drawText(pix.rect(), Qt.AlignCenter, "F")
    p.end()
    return QIcon(pix)


# ======================================================================================
# 12. SINGLE INSTANCE (QLocalServer / QLocalSocket)
# ======================================================================================
class SingleInstance(QObject):
    """Makes sure only one copy of the program runs; a second launch wakes up the first."""
    show_requested = Signal()

    def __init__(self, key: str, parent=None):
        super().__init__(parent)
        self.key = key
        self.server = None

    def notify_running(self) -> bool:
        """Tries to contact an already-running instance. Returns True if one answered."""
        sock = QLocalSocket()
        sock.connectToServer(self.key)
        if sock.waitForConnected(500):
            sock.write(b"SHOW")
            sock.flush()
            sock.waitForBytesWritten(500)
            sock.disconnectFromServer()
            return True
        return False

    def listen(self):
        """Starts the local server that later launches will contact."""
        QLocalServer.removeServer(self.key)
        self.server = QLocalServer(self)
        if not self.server.listen(self.key):
            logging.error(f"Could not start single-instance server: {self.server.errorString()}")
            return
        self.server.newConnection.connect(self._on_connection)

    def _on_connection(self):
        """Another instance said hello: ask the controller to show the settings window."""
        while self.server.hasPendingConnections():
            sock = self.server.nextPendingConnection()
            sock.disconnectFromServer()
            sock.deleteLater()
        self.show_requested.emit()


def format_duration(sec: int) -> str:
    """90 -> '1 min 30 s', 86400 -> '1 d'."""
    sec = int(sec)
    d, r = divmod(sec, 86400)
    h, r = divmod(r, 3600)
    m, s_ = divmod(r, 60)
    parts = []
    if d:
        parts.append(f"{d} d")
    if h:
        parts.append(f"{h} h")
    if m:
        parts.append(f"{m} min")
    if s_ or not parts:
        parts.append(f"{s_} s")
    return " ".join(parts)


def parse_duration(text: str):
    """Parses '90', '90 s', '10 min', '1h 30m', '1 d' into seconds (None if invalid)."""
    units = {"d": 86400, "h": 3600, "m": 60, "min": 60, "s": 1}
    matches = re.findall(r"(\d+)\s*(d|h|min|m|s)?", text.strip().lower())
    if not matches:
        return None
    return sum(int(n) * units[u or "s"] for n, u in matches)


def slider_to_seconds(pos: int) -> int:
    """Slider (0..1000) -> seconds on a logarithmic scale, rounded to 'nice' values."""
    sec = MIN_INTERVAL_S * (MAX_INTERVAL_S / MIN_INTERVAL_S) ** (pos / 1000.0)
    step = 5 if sec < 60 else 10 if sec < 600 else 30 if sec < 3600 else 300
    sec = int(round(sec / step) * step)
    return max(MIN_INTERVAL_S, min(MAX_INTERVAL_S, sec))


def seconds_to_slider(sec: int) -> int:
    sec = max(MIN_INTERVAL_S, min(MAX_INTERVAL_S, int(sec)))
    return int(round(1000 * math.log(sec / MIN_INTERVAL_S) / math.log(MAX_INTERVAL_S / MIN_INTERVAL_S)))


class DurationSpinBox(QSpinBox):
    """Spin box in SECONDS that shows/accepts text like '10 min', '1 h 30 min', '45 s', '1 d'."""
    def textFromValue(self, value):
        return format_duration(value)

    def valueFromText(self, text):
        v = parse_duration(text)
        return v if v is not None else self.value()

    def validate(self, text, pos):
        return (QValidator.State.Acceptable, text, pos)


# ======================================================================================
# 13. SETTINGS WINDOW (no previews or thumbnails)
# ======================================================================================
class SettingsWindow(QWidget):
    def __init__(self, ctrl: "AppController"):
        super().__init__()
        self.ctrl = ctrl
        self.setWindowTitle(f"{APP_NAME} - Settings")
        self.setWindowIcon(make_app_icon())
        self.resize(1000, 640)  # Two columns: keeps the window short

        root = QVBoxLayout(self)

        # --- Two columns: Wallpapers + Animated (left) | Images + GIFs + Videos (right) ---
        self.list_wallpapers = QListWidget()
        self.list_animated = QListWidget()
        self.list_images = QListWidget()
        self.list_gifs = QListWidget()
        self.list_videos = QListWidget()

        columns = QHBoxLayout()
        left = QVBoxLayout()
        right = QVBoxLayout()
        left.addWidget(self._folder_group(
            "Wallpapers folders (includes subfolders)", self.list_wallpapers, "wallpapers", 150))
        left.addWidget(self._folder_group(
            "Animated Wallpapers folders (includes subfolders)", self.list_animated, "animated", 150))
        left.addStretch(1)
        right.addWidget(self._folder_group(
            "Image folders (includes subfolders)", self.list_images, "images"))
        right.addWidget(self._folder_group(
            "GIF/Webp folders (includes subfolders)", self.list_gifs, "gifs"))
        right.addWidget(self._folder_group(
            "Video folders (includes subfolders)", self.list_videos, "videos"))
        columns.addLayout(left, 1)
        columns.addLayout(right, 1)
        root.addLayout(columns)

        # Map each category to its list widget (used when refreshing from the config).
        self._lists = {
            "wallpapers": self.list_wallpapers,
            "animated": self.list_animated,
            "gifs": self.list_gifs,
            "images": self.list_images,
            "videos": self.list_videos,
        }

        # --- Display options ---
        opts = QGroupBox("Display")
        ol = QVBoxLayout(opts)

        row = QHBoxLayout()
        row.addWidget(QLabel("Scaling:"))
        self.combo_scale = QComboBox()
        self.combo_scale.addItem("Fit", SCALE_FIT)
        self.combo_scale.addItem("Fill", SCALE_FILL)
        self.combo_scale.addItem("Stretch", SCALE_STRETCH)
        row.addWidget(self.combo_scale, 1)
        ol.addLayout(row)

        row2 = QHBoxLayout()
        row2.addWidget(QLabel("Duration per image/GIF:"))
        self.slider = QSlider(Qt.Horizontal)
        self.slider.setRange(0, 1000)           # Logarithmic scale: 10 s .. 1 day
        self.spin = DurationSpinBox()
        self.spin.setRange(MIN_INTERVAL_S, MAX_INTERVAL_S)
        self.spin.setSingleStep(10)
        self.spin.setKeyboardTracking(False)
        self.spin.setMinimumWidth(110)
        self.spin.setToolTip("Type e.g. 45 s, 10 min, 2 h or 1 d (range: 10 s to 1 day)")
        row2.addWidget(self.slider, 1)
        row2.addWidget(self.spin)
        ol.addLayout(row2)

        self.chk_autostart = QCheckBox("Start automatically with Windows")
        ol.addWidget(self.chk_autostart)
        self.chk_fullscreen = QCheckBox("Pause when another program runs fullscreen or a game is active")
        ol.addWidget(self.chk_fullscreen)

        # --- Sound of videos (checkbox + volume slider 0..200 %) ---
        self.chk_sound = QCheckBox("Enable sound for videos")
        ol.addWidget(self.chk_sound)
        row3 = QHBoxLayout()
        row3.addWidget(QLabel("Volume:"))
        self.vol_slider = QSlider(Qt.Horizontal)
        self.vol_slider.setRange(MIN_VOLUME, MAX_VOLUME)
        self.vol_slider.setSingleStep(1)
        self.vol_slider.setPageStep(10)
        self.vol_label = QLabel("100%")
        self.vol_label.setMinimumWidth(45)
        self.vol_label.setAlignment(Qt.AlignRight | Qt.AlignVCenter)
        row3.addWidget(self.vol_slider, 1)
        row3.addWidget(self.vol_label)
        ol.addLayout(row3)
        bottom = QHBoxLayout()
        bottom.addWidget(opts, 1)
        rightbox = QVBoxLayout()
        bottom.addLayout(rightbox, 1)
        root.addLayout(bottom)

        # --- Texts (quotes / verses / words at the bottom-center) ---
        tbox = QGroupBox("Texts")
        tl = QVBoxLayout(tbox)
        self.chk_texts = QCheckBox("Show texts (bottom-center) on Wallpapers and Animated Wallpapers")
        tl.addWidget(self.chk_texts)
        self.list_texts = QListWidget()
        self.list_texts.setMaximumHeight(90)
        self.list_texts.setToolTip("Text files found next to the program (Famous_Quotes_*.txt, "
                                   "Biblical_verses_*.txt, Motivational_Words_*.txt). Check the ones to use.")
        tl.addWidget(self.list_texts)
        self.lbl_texts_hint = QLabel("")
        self.lbl_texts_hint.setWordWrap(True)
        tl.addWidget(self.lbl_texts_hint)
        rightbox.addWidget(tbox)

        # --- Status (text only, no previews) ---
        self.lbl_now = QLabel("Now playing: -")
        self.lbl_now.setWordWrap(True)
        self.lbl_counts = QLabel("Wallpapers: 0  |  Animated: 0  |  GIF: 0  |  Images: 0  |  Videos: 0")
        self.lbl_counts.setWordWrap(True)
        rightbox.addWidget(self.lbl_now)
        rightbox.addWidget(self.lbl_counts)
        rightbox.addStretch(1)

        # --- Buttons ---
        btns = QHBoxLayout()
        self.btn_next = QPushButton("Next image/GIF/video")
        self.btn_pause = QPushButton("Pause")
        btns.addWidget(self.btn_next)
        btns.addWidget(self.btn_pause)
        root.addLayout(btns)

        btns2 = QHBoxLayout()
        self.btn_hide = QPushButton("Hide to tray")
        self.btn_about = QPushButton("About this software")
        self.btn_exit = QPushButton("Exit")
        btns2.addWidget(self.btn_hide)
        btns2.addWidget(self.btn_about)
        btns2.addWidget(self.btn_exit)
        root.addLayout(btns2)

        # --- Load current values (without firing signals) ---
        self.refresh_from_config()

        # --- Connections ---
        self.combo_scale.currentIndexChanged.connect(self._on_scale_changed)
        self.slider.valueChanged.connect(self._on_slider_changed)
        self.spin.valueChanged.connect(self._on_spin_changed)
        self.chk_autostart.toggled.connect(self._on_autostart_toggled)
        self.chk_fullscreen.toggled.connect(ctrl.set_pause_on_fullscreen)
        self.chk_sound.toggled.connect(self._on_sound_changed)
        self.vol_slider.valueChanged.connect(self._on_sound_changed)
        self.chk_texts.toggled.connect(self._on_texts_changed)
        self.list_texts.itemChanged.connect(self._on_texts_changed)
        self.btn_next.clicked.connect(ctrl.engine.next_item)
        self.btn_pause.clicked.connect(ctrl.engine.toggle_pause)
        self.btn_hide.clicked.connect(self.hide_to_tray)
        self.btn_about.clicked.connect(ctrl.show_about)
        self.btn_exit.clicked.connect(ctrl.quit_app)
        ctrl.engine.now_playing.connect(lambda t: self.lbl_now.setText("Now playing: " + t))
        # The counts signal carries FIVE numbers (wallpapers, animated, gifs, images, videos).
        ctrl.engine.counts_changed.connect(
            lambda w, a, g, i, v: self.lbl_counts.setText(
                f"Wallpapers: {w}  |  Animated: {a}  |  GIF: {g}  |  Images: {i}  |  Videos: {v}"))
        ctrl.engine.paused_changed.connect(
            lambda p: self.btn_pause.setText("Resume" if p else "Pause"))

        # Debounce timer: the interval is applied 600 ms after the user stops moving the slider.
        self._interval_timer = QTimer(self)
        self._interval_timer.setSingleShot(True)
        self._interval_timer.setInterval(600)
        self._interval_timer.timeout.connect(self._apply_interval)

    def _folder_group(self, title, list_widget, group, max_height=75) -> QGroupBox:
        """Builds one folder section: a list plus 'Add folder' / 'Remove selected' buttons."""
        box = QGroupBox(title)
        lay = QVBoxLayout(box)
        list_widget.setMaximumHeight(max_height)
        lay.addWidget(list_widget)
        row = QHBoxLayout()
        b_add = QPushButton("Add folder...")
        b_del = QPushButton("Remove selected")
        row.addWidget(b_add)
        row.addWidget(b_del)
        lay.addLayout(row)
        b_add.clicked.connect(lambda: self._add_folder(group))
        b_del.clicked.connect(lambda: self._remove_folder(group, list_widget))
        return box

    def refresh_from_config(self):
        """Reloads every widget from the current configuration."""
        cfg = self.ctrl.config
        # Refill the four folder lists.
        for group, lst in self._lists.items():
            lst.clear()
            lst.addItems(cfg[GROUP_CONFIG_KEYS[group]])
        # Text files (checkable list) - signals blocked while it is refilled.
        self.chk_texts.blockSignals(True)
        self.list_texts.blockSignals(True)
        self.list_texts.clear()
        available = find_text_files()
        selected = cfg["text_files"]
        for n in available:
            it = QListWidgetItem(n)
            it.setFlags(it.flags() | Qt.ItemIsUserCheckable)
            it.setCheckState(Qt.Checked if (selected is None or n in selected) else Qt.Unchecked)
            self.list_texts.addItem(it)
        self.chk_texts.setChecked(cfg["texts_enabled"])
        self.list_texts.setEnabled(cfg["texts_enabled"])
        self.lbl_texts_hint.setText("" if available else
                                    "No text files found. Place Famous_Quotes_*.txt, Biblical_verses_*.txt "
                                    "or Motivational_Words_*.txt in the program folder.")
        self.list_texts.blockSignals(False)
        self.chk_texts.blockSignals(False)
        # Block signals so setting the values does not trigger the change handlers.
        for w in (self.combo_scale, self.slider, self.spin, self.chk_autostart, self.chk_fullscreen,
                  self.chk_sound, self.vol_slider):
            w.blockSignals(True)
        self.chk_sound.setChecked(cfg["sound_enabled"])
        self.vol_slider.setValue(cfg["volume"])
        self.vol_slider.setEnabled(cfg["sound_enabled"])
        self.vol_label.setText(f"{cfg['volume']}%")
        self.combo_scale.setCurrentIndex(max(0, self.combo_scale.findData(cfg["scaling"])))
        self.slider.setValue(seconds_to_slider(cfg["interval_seconds"]))
        self.spin.setValue(cfg["interval_seconds"])
        self.chk_autostart.setChecked(is_autostart_enabled())
        self.chk_fullscreen.setChecked(cfg["pause_on_fullscreen"])
        for w in (self.combo_scale, self.slider, self.spin, self.chk_autostart, self.chk_fullscreen,
                  self.chk_sound, self.vol_slider):
            w.blockSignals(False)

    def _add_folder(self, group):
        path = QFileDialog.getExistingDirectory(self, "Select a folder")
        if path:
            self.ctrl.add_folder(group, os.path.normpath(path))
            self.refresh_from_config()

    def _remove_folder(self, group, list_widget):
        item = list_widget.currentItem()
        if item is not None:
            self.ctrl.remove_folder(group, item.text())
            self.refresh_from_config()

    def _on_texts_changed(self, *_):
        enabled = self.chk_texts.isChecked()
        self.list_texts.setEnabled(enabled)
        files = [self.list_texts.item(i).text() for i in range(self.list_texts.count())
                 if self.list_texts.item(i).checkState() == Qt.Checked]
        self.ctrl.set_texts(enabled, files)

    def _on_sound_changed(self, *_):
        enabled = self.chk_sound.isChecked()
        volume = self.vol_slider.value()
        self.vol_slider.setEnabled(enabled)
        self.vol_label.setText(f"{volume}%")
        self.ctrl.set_sound(enabled, volume)

    def _on_scale_changed(self):
        self.ctrl.set_scaling(self.combo_scale.currentData())

    def _on_slider_changed(self, pos):
        # The slider drives the spin box (in seconds) without causing a feedback loop.
        self.spin.blockSignals(True)
        self.spin.setValue(slider_to_seconds(pos))
        self.spin.blockSignals(False)
        self._interval_timer.start()

    def _on_spin_changed(self, seconds):
        # The spin box drives the slider position without causing a feedback loop.
        self.slider.blockSignals(True)
        self.slider.setValue(seconds_to_slider(seconds))
        self.slider.blockSignals(False)
        self._interval_timer.start()

    def _apply_interval(self):
        self.ctrl.set_interval(self.spin.value())

    def _on_autostart_toggled(self, checked):
        ok = set_autostart(checked)
        if not ok:
            QMessageBox.warning(self, APP_NAME, "Could not change automatic startup. Check log.txt.")
            # Revert the checkbox silently since the change failed.
            self.chk_autostart.blockSignals(True)
            self.chk_autostart.setChecked(not checked)
            self.chk_autostart.blockSignals(False)
        else:
            self.ctrl.config["autostart"] = checked
            self.ctrl.config.save()

    def show_normal(self):
        self.showNormal()
        self.raise_()
        self.activateWindow()

    def hide_to_tray(self):
        self.setWindowState(Qt.WindowNoState)
        self.hide()

    def changeEvent(self, event):
        # Minimizing sends the window to the tray instead of the taskbar.
        if event.type() == QEvent.WindowStateChange and self.isMinimized():
            QTimer.singleShot(0, self.hide_to_tray)
        super().changeEvent(event)

    def closeEvent(self, event):
        # The X button only hides the window; use "Exit" or Ctrl+Alt+Q to quit.
        event.ignore()
        self.hide_to_tray()


# ======================================================================================
# 14. GENERAL CONTROLLER (tray, explorer.exe watchdog, configuration)
# ======================================================================================
class AppController(QObject):
    def __init__(self, autostart_launch: bool):
        super().__init__()
        self.autostart_launch = autostart_launch
        self.config = Config()
        self.engine = Engine(self.config)
        self.window = None
        self._rebuilds = 0
        self._last_not_ready_log = 0.0
        self._create_window()

        self.settings = SettingsWindow(self)
        self._build_tray()

        self.engine.paused_changed.connect(self._sync_pause_texts)

        # Watchdog: checks every 2 s that the wallpaper window is still anchored.
        self.watchdog = QTimer(self)
        self.watchdog.setInterval(2000)
        self.watchdog.timeout.connect(self._watchdog_tick)

        # Fullscreen watcher: pauses the wallpaper while a game / fullscreen app is in front.
        self._auto_paused = False    # True only when WE paused it (not the user)
        self.fs_timer = QTimer(self)
        self.fs_timer.setInterval(1500)
        self.fs_timer.timeout.connect(self._fullscreen_tick)

    def _fullscreen_tick(self):
        """Pauses while another program is fullscreen; resumes when it is gone."""
        fullscreen = self.config["pause_on_fullscreen"] and is_foreground_fullscreen()
        if fullscreen:
            if not self.engine.paused:
                logging.info("Fullscreen application / game detected: pausing wallpaper.")
                self._auto_paused = True
                self.engine.set_paused(True)
            if self._auto_paused:
                # Light shutdown: also hide the window (checked every tick, so it stays
                # hidden even if the window was rebuilt in the meantime).
                self.window.set_wallpaper_visible(False)
        elif self._auto_paused:
            # Only resume if the pause was ours (a manual pause by the user is respected).
            self._auto_paused = False
            self.window.set_wallpaper_visible(True)
            if self.engine.paused:
                logging.info("Fullscreen application closed: resuming wallpaper.")
                self.engine.set_paused(False)

    def set_pause_on_fullscreen(self, enabled):
        self.config["pause_on_fullscreen"] = bool(enabled)
        self.config.save()
        self._fullscreen_tick()      # Apply immediately (e.g. unchecking resumes playback)

    def set_sound(self, enabled, volume):
        """Applies the sound settings live; the config file is written shortly after."""
        self.config["sound_enabled"] = bool(enabled)
        self.config["volume"] = int(volume)
        self.engine.set_sound(bool(enabled), int(volume))
        # Debounced save: avoids writing config.json on every slider tick.
        if not hasattr(self, "_sound_save_timer"):
            self._sound_save_timer = QTimer(self)
            self._sound_save_timer.setSingleShot(True)
            self._sound_save_timer.setInterval(500)
            self._sound_save_timer.timeout.connect(self.config.save)
        self._sound_save_timer.start()

    def set_texts(self, enabled, files):
        """Applies the texts checkbox / file selection live and saves them."""
        self.config["texts_enabled"] = bool(enabled)
        self.config["text_files"] = list(files)
        self.config.save()
        self.engine.set_texts(bool(enabled), reload=True)

    def _create_window(self):
        self.window = WallpaperWindow(self.engine)

    def _rebuild_window(self):
        """Destroys and recreates the wallpaper window (e.g. after explorer.exe restarts)."""
        logging.warning("Rebuilding wallpaper window...")
        old = self.window
        try:
            old.close()
            old.deleteLater()
        except Exception:
            logging.exception("Error discarding previous window")
        self._create_window()
        self.window.start()

    def _watchdog_tick(self):
        w = self.window
        if w.is_attached():
            # Everything is fine: reset the back-off.
            if self._rebuilds:
                logging.info("Wallpaper anchored again properly.")
            self._rebuilds = 0
            self.watchdog.setInterval(2000)
            return

        # Give a freshly started window time to attach before judging it.
        if w.started and time.monotonic() - w.started_at < 1.5:
            return

        if find_desktop_parent() is None:
            # explorer.exe is not ready (Windows startup or restart): just wait.
            now = time.monotonic()
            if now - self._last_not_ready_log > 30:
                logging.info("Windows desktop not available yet; waiting for explorer.exe...")
                self._last_not_ready_log = now
            return

        if not w.started:
            logging.info("Desktop ready: starting wallpaper.")
            w.start()
        else:
            # Window lost its anchor: rebuild it, with growing delays between attempts.
            self._rebuilds += 1
            self._rebuild_window()
            self.watchdog.setInterval(min(2000 * (self._rebuilds + 1), 30000))

    def on_taskbar_created(self):
        logging.info("Windows sent TaskbarCreated (explorer.exe restarted).")
        QTimer.singleShot(1500, self._watchdog_tick)

    def _build_tray(self):
        """Creates the system tray icon and its context menu."""
        self.tray = QSystemTrayIcon(make_app_icon(), self)
        self.tray.setToolTip(APP_NAME)
        menu = QMenu()
        self.act_show = QAction("Show settings window", menu)
        self.act_next = QAction("Next image/GIF/video", menu)
        self.act_pause = QAction("Pause image/GIF/video", menu)
        self.act_about = QAction("About", menu)
        self.act_exit = QAction("Exit", menu)
        for a in (self.act_show, self.act_next, self.act_pause):
            menu.addAction(a)
        menu.addSeparator()
        menu.addAction(self.act_about)
        menu.addSeparator()
        menu.addAction(self.act_exit)
        self._tray_menu = menu      # Keep a reference so it is not garbage collected
        self.tray.setContextMenu(menu)

        self.act_show.triggered.connect(self.show_settings)
        self.act_next.triggered.connect(self.engine.next_item)
        self.act_pause.triggered.connect(self.engine.toggle_pause)
        self.act_about.triggered.connect(self.show_about)
        self.act_exit.triggered.connect(self.quit_app)
        self.tray.activated.connect(self._on_tray_activated)
        self.tray.show()

    def _on_tray_activated(self, reason):
        # Left click / double click on the tray icon opens the settings window.
        if reason in (QSystemTrayIcon.Trigger, QSystemTrayIcon.DoubleClick):
            self.show_settings()

    def _sync_pause_texts(self, paused):
        if not paused:
            self._auto_paused = False
            self.window.set_wallpaper_visible(True)    # Never leave it hidden while playing
        self.act_pause.setText("Resume image/GIF/video" if paused else "Pause image/GIF/video")

    def show_settings(self):
        self.settings.refresh_from_config()
        self.settings.show_normal()

    def show_about(self):
        QMessageBox.about(
            self.settings if self.settings.isVisible() else None,
            f"About {APP_NAME}",
            f"<b>{APP_NAME}</b> v{APP_VERSION}<br><br>"
            "Animated wallpaper for Windows 11: wallpapers, animated wallpapers, GIFs, images and videos "
            "with crossfade, drawn behind desktop icons.<br>"
            "Does not modify the original Windows wallpaper.<br><br>"
            "Built with Python and PySide6.<br>"
            "Developer: Ronald Danilo Chávez  ronalddanilochavez@outlook.com<br>"
            "Emergency exit hotkey: Ctrl + Alt + Q."
        )

    def add_folder(self, group, path):
        """Adds a folder to a category (ignoring duplicates) and rescans that category."""
        key = GROUP_CONFIG_KEYS[group]
        existing = [os.path.normcase(os.path.normpath(p)) for p in self.config[key]]
        if os.path.normcase(path) in existing:
            return
        self.config[key] = self.config[key] + [path]
        self.config.save()
        logging.info(f"Folder added ({group}): {path}")
        # apply_first=True: show something from the new folder right away.
        self.engine.start_scan(group, apply_first=True, reshuffle=True)

    def remove_folder(self, group, path):
        """Removes a folder from a category and rescans it (without changing the screen)."""
        key = GROUP_CONFIG_KEYS[group]
        self.config[key] = [p for p in self.config[key] if p != path]
        self.config.save()
        logging.info(f"Folder removed ({group}): {path}")
        self.engine.start_scan(group, apply_first=False, reshuffle=True)

    def set_scaling(self, mode):
        self.config["scaling"] = mode
        self.config.save()
        self.engine.set_scaling(mode)

    def set_interval(self, seconds):
        self.config["interval_seconds"] = int(seconds)
        self.config.save()
        self.engine.set_interval(int(seconds))

    def start(self):
        logging.info(f"Starting {APP_NAME} v{APP_VERSION} (Windows autostart: {self.autostart_launch})")

        # Autostart: on the very first run the option is ON by default and the registry
        # entry is written right away. On later runs, if the option is still enabled, the
        # entry is refreshed (so it also self-repairs if it was deleted or the program moved).
        # If the user turned it off in Settings, config["autostart"] is False and it is respected.
        if not self.config["first_run_done"]:
            self.config["autostart"] = True
        if self.config["autostart"]:
            if not set_autostart(True):
                logging.error("Could not write the autostart registry entry.")
            self.config.save()

        # Scan all four categories in the background.
        for g in GROUPS:
            self.engine.start_scan(g, apply_first=False, reshuffle=True)

        # If the desktop is already available, start right away; otherwise the watchdog will.
        if find_desktop_parent() is not None:
            self.window.start()
        self.watchdog.start()
        self.fs_timer.start()

        # First ever run: open the settings window so the user can add folders.
        if not self.config["first_run_done"]:
            self.show_settings()
            self.config["first_run_done"] = True
            self.config.save()

    def quit_app(self):
        logging.info("Exiting FineWallpaper.")
        self.watchdog.stop()
        self.fs_timer.stop()
        self.tray.hide()
        self.engine.shutdown()
        self.window.stop_and_exit()


# ======================================================================================
# 15. ENTRY POINT
# ======================================================================================
def main():
    app = QApplication(sys.argv)
    app.setApplicationName(APP_NAME)
    app.setQuitOnLastWindowClosed(False)    # Keep running in the tray when windows close
    app.setWindowIcon(make_app_icon())

    # Single instance: if another copy is running, wake it up and exit.
    single = SingleInstance(SINGLE_INSTANCE_KEY)
    if single.notify_running():
        logging.info("Another instance is already running; it was asked to show its window.")
        return 0
    single.listen()

    # Take the screenshot FIRST: before the controller, windows, tray or folder scans exist.
    # if blur is not required: screenshot = grab_desktop_screenshot()
    screenshot = blur_qimage(grab_desktop_screenshot(),30.0)

    ctrl = AppController(autostart_launch="--autostart" in sys.argv)
    ctrl.engine.set_startup_screenshot(screenshot)
    single.show_requested.connect(ctrl.show_settings)

    # Global emergency hotkey: Ctrl + Alt + Q.
    if not user32.RegisterHotKey(None, HOTKEY_ID, MOD_CONTROL | MOD_ALT, VK_Q):
        logging.warning("Could not register global hotkey Ctrl + Alt + Q.")

    hotkey_filter = GlobalHotkeyFilter(ctrl.quit_app)
    app.installNativeEventFilter(hotkey_filter)
    explorer_filter = ExplorerRestartFilter(ctrl.on_taskbar_created)
    app.installNativeEventFilter(explorer_filter)

    ctrl.start()
    return app.exec()


if __name__ == "__main__":
    sys.exit(main())
