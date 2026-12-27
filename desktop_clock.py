#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
桌面时钟挂件（DeskSticker）

功能：
  - 时间 / 日期 / 每日一句（佛经名句 + 禅宗公案偈语，每日零点自动更换；单击经文区域换下一句）
  - 右上角原创水墨小沙弥「慧慈」（透明底动图，固定展示）：专注时坐禅，结束时伸懒腰；打卡事项时做对应动作，
    空闲时不时换个表情；双击（或右键菜单）可切换为书法「禅」字
  - 专注倒计时（番茄钟），结束提示音为引磬声
  - 今日事项打卡（默认：读书、听歌、写作、止观、吃饭、喝水、运动、睡觉）；
    「编辑事项」在下半区切换为编辑页：行内改名、⠿ 拖动排序、删除，最多 12 项，
    草稿式修改，「完成」才写入、「取消」无损还原，窗口随事项数量自动变高
  - 点击「统计」查看本周 / 本月执行情况
  - 贴纸样式：无边框、圆角、半透明；左键拖动；右键菜单调透明度 / 主题 / 置顶 / 开机自启等
  - Ctrl + 滚轮 快速调节透明度

依赖：PySide6-Essentials（pip install PySide6-Essentials）
数据文件：settings.json（设置）、habits.json（事项与打卡记录）、quotes.json（每日一句），
          assets/yinqing.wav（引磬提示音）、assets/chan_ink.png（水墨「禅」字）、
          assets/monk_ink/*.gif 与 monk_map.json（「慧慈」动图及动作映射），均与本脚本同目录
"""
from __future__ import annotations

import calendar
import json
import math
import os
import random
import re
import sys
import time
import uuid
from datetime import date, datetime, timedelta
from pathlib import Path

from PySide6.QtCore import (
    QByteArray, QEasingCurve, QEvent, QPoint, QPointF, QRectF, QSize, Qt, QTimer, QVariantAnimation, Signal,
)
from PySide6.QtGui import (
    QBrush, QColor, QCursor, QFont, QFontMetrics, QIcon, QLinearGradient, QMovie, QPainter,
    QPainterPath, QPen, QPixmap, QRadialGradient,
)
from PySide6.QtNetwork import QLocalServer, QLocalSocket
from PySide6.QtWidgets import (
    QApplication, QGraphicsOpacityEffect, QGridLayout, QHBoxLayout, QLabel, QLineEdit, QMenu,
    QPushButton, QSizePolicy, QStackedWidget, QSystemTrayIcon, QVBoxLayout, QWidget,
)

# --------------------------------------------------------------------------- #
# 常量与配色
# --------------------------------------------------------------------------- #
BASE_DIR = Path(__file__).resolve().parent
SETTINGS_PATH = BASE_DIR / "settings.json"
HABITS_PATH = BASE_DIR / "habits.json"
QUOTES_PATH = BASE_DIR / "quotes.json"
SOUND_PATH = BASE_DIR / "assets" / "yinqing.wav"

SHADOW = 14          # 卡片外留白（用于绘制阴影）
PAD = 18             # 卡片内左右边距
WINDOW_W = SHADOW * 2 + PAD * 2 + 296
MAX_HABITS = 12      # 事项数量上限
DISPLAY_MODES = (("full", "完整"), ("compact", "精简"), ("focus", "专注"))
MODE_NAMES = {k for k, _ in DISPLAY_MODES}
MODE_FULL_MIN_H = 420   # 仅完整模式保留原来的最小高度，精简/专注按内容自适应
MAX_WIDGET_H = 16777215

# 慧慈动作映射：事项 id / 名称 -> 动作名
HABIT_POSE_BY_ID = {
    "h_read": "read", "h_english": "listen", "h_write": "write",
    "h_zhiguan": "meditate", "h_eat": "eat", "h_water": "drink",
    "h_sport": "sport", "h_sleep": "doze",
}
HABIT_POSE_BY_NAME = {
    "读书": "read", "阅读": "read",
    "听歌": "listen", "音乐": "listen", "唱歌": "listen", "英语": "listen", "背诵": "listen", "念诵": "listen",
    "写作": "write",
    "止观": "meditate", "冥想": "meditate", "打坐": "meditate", "静坐": "meditate",
    "吃饭": "eat", "用餐": "eat",
    "喝水": "drink", "饮水": "drink",
    "运动": "sport", "锻炼": "sport", "跑步": "sport",
    "睡觉": "doze", "睡眠": "doze", "午睡": "doze",
}
HABIT_KEYWORD_POSES = [
    ("读", "read"), ("阅", "read"), ("诵", "read"), ("经", "read"), ("书", "read"),
    ("听歌", "listen"), ("音乐", "listen"), ("歌", "listen"), ("英语", "listen"), ("英文", "listen"),
    ("念", "listen"), ("背", "listen"), ("唱", "listen"),
    ("写", "write"), ("记", "write"),
    ("止观", "meditate"), ("禅", "meditate"), ("冥想", "meditate"), ("打坐", "meditate"),
    ("静坐", "meditate"), ("正念", "meditate"), ("观", "meditate"),
    ("吃饭", "eat"), ("餐", "eat"), ("食", "eat"),
    ("喝水", "drink"), ("饮", "drink"), ("茶", "drink"), ("水", "drink"),
    ("运动", "sport"), ("跑", "sport"), ("锻炼", "sport"), ("健身", "sport"),
    ("走", "sport"), ("瑜伽", "sport"),
    ("睡", "doze"), ("休息", "doze"), ("卧", "doze"),
]

# 每日一句内置兜底（quotes.json 缺失时使用）
DEFAULT_QUOTES = [
    {"text": "应无所住而生其心", "source": "《金刚经》"},
    {"text": "凡所有相，皆是虚妄", "source": "《金刚经》"},
    {"text": "照见五蕴皆空，度一切苦厄", "source": "《心经》"},
    {"text": "心无挂碍，无挂碍故，无有恐怖", "source": "《心经》"},
    {"text": "随其心净，则佛土净", "source": "《维摩诘经》"},
    {"text": "直心是道场", "source": "《维摩诘经》"},
    {"text": "诸法从本来，常自寂灭相", "source": "《法华经》"},
    {"text": "是法住法位，世间相常住", "source": "《法华经》"},
    {"text": "我说识所缘，唯识所现故", "source": "《解深密经》"},
    {"text": "本来无一物，何处惹尘埃", "source": "《六祖坛经》"},
    {"text": "平常心是道", "source": "禅宗"},
    {"text": "若无闲事挂心头，便是人间好时节", "source": "《无门关》"},
]

DEFAULT_HABITS = [
    ("h_read", "读书"),
    ("h_english", "听歌"),
    ("h_write", "写作"),
    ("h_zhiguan", "止观"),
    ("h_eat", "吃饭"),
    ("h_water", "喝水"),
    ("h_sport", "运动"),
    ("h_sleep", "睡觉"),
]

DEFAULT_SETTINGS = {
    "x": None, "y": None,
    "opacity": 1.0,
    "top": True,
    "theme": "light",
    "focus_minutes": 25,
    "mascot": "monk",      # monk = 慧慈动图；zen = 水墨「禅」字
    "mascot_pack": "huici",  # 形象版本（本仓库仅「慧慈」一套）
    "sound": True,         # 专注结束是否播放引磬
    "display_mode": "full",  # full 完整 / compact 精简（仅上半部分 + 专注）/ focus 仅专注
}

LIGHT = {
    "bg": QColor(255, 255, 255, 251),
    "card_border": QColor(15, 23, 42, 18),
    "text": QColor("#1F2937"),
    "sub": QColor("#6B7280"),
    "faint": QColor("#9CA3AF"),
    "track": QColor("#E5E7EB"),
    "bg2": QColor("#F4F5F7"),
    "bg2_hover": QColor("#EAECF0"),
    "accent": QColor("#2A9D8F"),
    "accent_hover": QColor("#238579"),
    "accent_soft": QColor("#E2F2EF"),
    "on_accent": QColor("#FFFFFF"),
    "future": QColor(15, 23, 42, 16),
    "border": QColor(15, 23, 42, 26),
    "menu_bg": QColor("#FFFFFF"),
    "shadow": QColor(15, 23, 42),
}

DARK = {
    "bg": QColor(26, 30, 37, 249),
    "card_border": QColor(255, 255, 255, 20),
    "text": QColor("#E8EAED"),
    "sub": QColor("#A3A9B3"),
    "faint": QColor("#767D89"),
    "track": QColor("#3A404A"),
    "bg2": QColor("#2B3039"),
    "bg2_hover": QColor("#353B46"),
    "accent": QColor("#4FB6A8"),
    "accent_hover": QColor("#63C7B9"),
    "accent_soft": QColor("#28403D"),
    "on_accent": QColor("#0D1B18"),
    "future": QColor(255, 255, 255, 18),
    "border": QColor(255, 255, 255, 26),
    "menu_bg": QColor("#232830"),
    "shadow": QColor(0, 0, 0),
}

PALETTES = {"light": LIGHT, "dark": DARK}
SINGLE_NAME = "DeskStickerWidget_SingleInstance_v1"


def build_qss(c: dict) -> str:
    text, sub, faint = c["text"].name(), c["sub"].name(), c["faint"].name()
    accent, accent_hover = c["accent"].name(), c["accent_hover"].name()
    accent_soft, on_accent = c["accent_soft"].name(), c["on_accent"].name()
    bg2, track, border = c["bg2"].name(), c["track"].name(), c["border"].name(QColor.HexArgb)
    menu_bg = c["menu_bg"].name()
    return f"""
    QWidget {{ color: {text}; font-family: "Microsoft YaHei UI", "Segoe UI", sans-serif; }}
    QLabel {{ background: transparent; }}
    QLabel#clock {{ font-family: "Segoe UI Light", "Segoe UI", sans-serif; font-size: 52px; color: {text}; }}
    QLabel#secs {{ font-size: 16px; color: {sub}; padding-bottom: 9px; }}
    QLabel#date {{ font-size: 13px; color: {sub}; }}
    QLabel#quote {{ font-family: "KaiTi", "STKaiti", "FangSong", "Microsoft YaHei"; font-size: 16px; color: {text}; border-left: 2px solid {accent}; padding: 2px 0 2px 9px; }}
    QLabel#quotesrc {{ font-size: 12px; color: {faint}; padding-right: 2px; }}
    QLabel#section {{ font-size: 11px; color: {faint}; letter-spacing: 2px; }}
    QLabel#count {{ font-size: 11px; color: {sub}; }}
    QLabel#fstatus {{ font-size: 12px; color: {sub}; }}
    QLabel#hint {{ font-size: 11px; color: {faint}; }}
    QLabel#title {{ font-size: 13px; font-weight: 600; color: {text}; }}
    QLineEdit#habit_edit {{ background: transparent; border: none; padding: 0 2px; color: {text}; font-size: 13px; selection-background-color: {accent_soft}; selection-color: {text}; }}
    QPushButton {{ background: transparent; border: none; font-size: 12px; }}
    QPushButton#primary {{ background: {accent}; color: {on_accent}; border: none; border-radius: 12px; padding: 5px 18px; }}
    QPushButton#primary:hover {{ background: {accent_hover}; }}
    QPushButton#ghost {{ color: {sub}; background: transparent; border: 1px solid {border}; border-radius: 12px; padding: 4px 13px; }}
    QPushButton#ghost:hover {{ background: {bg2}; color: {text}; }}
    QPushButton#link {{ color: {accent}; padding: 2px 2px; }}
    QPushButton#link:hover {{ color: {accent_hover}; }}
    QPushButton#link:disabled {{ color: {faint}; }}
    QPushButton#linkmuted {{ color: {sub}; padding: 2px 2px; }}
    QPushButton#linkmuted:hover {{ color: {text}; }}
    QPushButton#tab {{ color: {sub}; background: {bg2}; border: none; border-radius: 11px; padding: 4px 14px; }}
    QPushButton#tab:hover {{ color: {text}; }}
    QPushButton#tab:checked {{ background: {accent_soft}; color: {accent}; font-weight: 600; }}
    QToolTip {{ background: {menu_bg}; color: {text}; border: 1px solid {border}; padding: 4px 6px; }}
    """


def style_menu(menu: QMenu, c: dict):
    border = c["border"].name(QColor.HexArgb)
    menu.setStyleSheet(f"""
        QMenu {{ background: {c['menu_bg'].name()}; color: {c['text'].name()};
                 border: 1px solid {border}; padding: 5px; }}
        QMenu::item {{ padding: 5px 26px 5px 14px; border-radius: 5px; }}
        QMenu::item:selected {{ background: {c['accent_soft'].name()}; }}
        QMenu::item:disabled {{ color: {c['faint'].name()}; }}
        QMenu::separator {{ height: 1px; background: {border}; margin: 4px 8px; }}
        QMenu::indicator {{ width: 10px; height: 10px; }}
    """)


# --------------------------------------------------------------------------- #
# 小工具：JSON 读写 / 天气接口
# --------------------------------------------------------------------------- #
def _atomic_write_json(path: Path, data):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    os.replace(tmp, path)


def load_settings() -> dict:
    s = dict(DEFAULT_SETTINGS)
    if SETTINGS_PATH.exists():
        try:
            loaded = json.loads(SETTINGS_PATH.read_text(encoding="utf-8"))
            if isinstance(loaded, dict):
                s.update(loaded)
        except Exception:
            pass
    # 旧版天气字段已废弃，顺手清理
    for k in ("lat", "lon", "city", "last_weather"):
        s.pop(k, None)
    if s.get("mascot") not in ("monk", "zen"):
        s["mascot"] = "monk"
    if s.get("mascot_pack") not in MONK_PACKS:
        s["mascot_pack"] = "huici"
    if s.get("display_mode") not in MODE_NAMES:
        s["display_mode"] = "full"
    return s


def save_settings(s: dict):
    try:
        _atomic_write_json(SETTINGS_PATH, s)
    except Exception:
        pass


# --------------------------------------------------------------------------- #
# 每日一句
# --------------------------------------------------------------------------- #
def format_quote_text(text: str) -> str:
    """每日一句排版：偈颂体一句一行，散文体常规连排，末尾统一加句号。

    - 偈颂体：分句均为 4 字或 5 字（或各句等长且 4~7 字、两句短偈各不超过 8 字），
      每句单独一行，去掉句间逗号，末句加「。」。
    - 散文体：保留原文标点连续排，由 QLabel 自动换行，末尾补「。」。
    """
    t = re.sub(r"\s+", "", str(text or "")).strip("，,；;、。！？!? ")
    if not t:
        return ""
    parts = [c for c in re.split(r"[，,；;。！？!?、]", t) if c]
    if not parts:
        return t + "。"
    n = len(parts)
    lens = [len(c) for c in parts]
    verse = n >= 2 and (
        (all(4 <= k <= 7 for k in lens) and (len(set(lens)) == 1 or set(lens) <= {4, 5}))
        or (n == 2 and max(lens) <= 8)
    )
    if verse:
        return "\n".join(parts) + "。"
    return t + "。"


def load_quotes() -> list[dict]:
    quotes: list[dict] = []
    if QUOTES_PATH.exists():
        try:
            data = json.loads(QUOTES_PATH.read_text(encoding="utf-8"))
            items = data.get("quotes") if isinstance(data, dict) else data
            for q in items or []:
                if isinstance(q, dict):
                    text = str(q.get("text") or "").strip()
                    src = str(q.get("source") or "").strip()
                elif isinstance(q, str):
                    text, src = q.strip(), ""
                else:
                    continue
                if text:
                    quotes.append({"text": text, "source": src})
        except Exception:
            quotes = []
    return quotes or [dict(q) for q in DEFAULT_QUOTES]


def play_chime_file() -> bool:
    """播放 assets/yinqing.wav（异步）。返回是否成功发起播放。"""
    try:
        if not SOUND_PATH.exists():
            return False
        import winsound
        winsound.PlaySound(
            str(SOUND_PATH),
            winsound.SND_FILENAME | winsound.SND_ASYNC | winsound.SND_NODEFAULT,
        )
        return True
    except Exception:
        return False


# --------------------------------------------------------------------------- #
# 事项数据
# --------------------------------------------------------------------------- #
class HabitStore:
    """事项清单 + 每日打卡记录（records: {"YYYY-MM-DD": [habit_id, ...]}）"""

    def __init__(self, path: Path):
        self.path = path
        self.habits: list[dict] = []
        self.records: dict[str, set] = {}
        self.load()

    def load(self):
        if self.path.exists():
            try:
                data = json.loads(self.path.read_text(encoding="utf-8"))
                if isinstance(data, dict) and isinstance(data.get("habits"), list):
                    habits = [
                        {"id": str(h["id"]), "name": str(h["name"])[:10]}
                        for h in data["habits"]
                        if isinstance(h, dict) and h.get("id") and h.get("name")
                    ][:MAX_HABITS]
                    records = {k: set(v) for k, v in (data.get("records") or {}).items()}
                    self.habits, self.records = habits, records
                    return
            except Exception:
                pass
        self.habits = [{"id": i, "name": n} for i, n in DEFAULT_HABITS]
        self.records = {}
        self.save()

    def save(self):
        data = {
            "habits": self.habits,
            "records": {k: sorted(v) for k, v in self.records.items() if v},
        }
        try:
            _atomic_write_json(self.path, data)
        except Exception:
            pass

    def done_today(self) -> set:
        return self.records.get(date.today().isoformat(), set())

    def toggle(self, hid: str) -> bool:
        s = self.records.setdefault(date.today().isoformat(), set())
        if hid in s:
            s.discard(hid)
            now = False
        else:
            s.add(hid)
            now = True
        self.save()
        return now

    def apply_edit(self, items: list[dict]):
        """用编辑页草稿整体替换事项列表（改名 / 排序 / 删除 / 新增）。

        改名与排序保留原 id 与历史打卡；被删掉的事项连带清除其打卡记录。
        """
        clean: list[dict] = []
        seen: set[str] = set()
        for it in items:
            hid = str(it.get("id") or "").strip()
            name = str(it.get("name") or "").strip()[:10]
            if not hid or not name or hid in seen:
                continue
            seen.add(hid)
            clean.append({"id": hid, "name": name})
        clean = clean[:MAX_HABITS]
        keep = {h["id"] for h in clean}
        removed = {h["id"] for h in self.habits if h["id"] not in keep}
        self.habits = clean
        if removed:
            for k in list(self.records):
                self.records[k] -= removed
                if not self.records[k]:
                    del self.records[k]
        self.save()


# --------------------------------------------------------------------------- #
# 自绘组件
# --------------------------------------------------------------------------- #
class PageStack(QWidget):
    """主页面 / 统计页的手动切换容器。

    不用 QStackedWidget：后者会用所有页（含隐藏的统计页）的最大尺寸来算窗口
    最小高度，精简 / 专注模式会被统计页撑高。这里用普通 QVBoxLayout + 显隐，
    隐藏页不参与高度计算。
    """

    def __init__(self, parent=None):
        super().__init__(parent)
        self._pages: list[QWidget] = []
        self._index = 0
        self._lay = QVBoxLayout(self)
        self._lay.setContentsMargins(0, 0, 0, 0)
        self._lay.setSpacing(0)

    def addWidget(self, w: QWidget):
        self._lay.addWidget(w)
        self._pages.append(w)
        w.setVisible(len(self._pages) - 1 == self._index)
        self.updateGeometry()

    def setCurrentIndex(self, idx: int):
        if idx < 0 or idx >= len(self._pages) or idx == self._index:
            if 0 <= idx < len(self._pages):
                for i, w in enumerate(self._pages):
                    w.setVisible(i == idx)
            return
        self._index = idx
        for i, w in enumerate(self._pages):
            w.setVisible(i == idx)
        self._lay.invalidate()
        self.updateGeometry()

    def currentIndex(self) -> int:
        return self._index

    def currentWidget(self):
        return self._pages[self._index] if self._pages else None


class HairLine(QWidget):
    def __init__(self, pal, parent=None):
        super().__init__(parent)
        self.pal = pal
        self.setFixedHeight(1)

    def set_pal(self, pal):
        self.pal = pal
        self.update()

    def paintEvent(self, e):
        p = QPainter(self)
        p.fillRect(self.rect(), self.pal["border"])


class ClickableLabel(QLabel):
    """可单击的 QLabel：单击触发 clicked；按住仍可拖动整个挂件窗口，右键照常冒泡给窗口菜单。"""

    clicked = Signal()

    def __init__(self, text: str = "", parent=None):
        super().__init__(text, parent)
        self._press_global: QPoint | None = None
        self._moved = False
        self.setCursor(Qt.PointingHandCursor)

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            win = self.window()
            gp = e.globalPosition().toPoint()
            self._press_global = gp
            self._moved = False
            if hasattr(win, "_drag_offset"):
                win._drag_offset = gp - win.frameGeometry().topLeft()
            e.accept()
        else:
            super().mousePressEvent(e)

    def mouseMoveEvent(self, e):
        if self._press_global is not None and (e.buttons() & Qt.LeftButton):
            win = self.window()
            gp = e.globalPosition().toPoint()
            if (gp - self._press_global).manhattanLength() >= QApplication.startDragDistance():
                self._moved = True
            if self._moved and hasattr(win, "move") and getattr(win, "_drag_offset", None) is not None:
                win.move(gp - win._drag_offset)
            e.accept()
        else:
            super().mouseMoveEvent(e)

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.LeftButton and self._press_global is not None:
            win = self.window()
            moved = self._moved
            self._press_global = None
            self._moved = False
            if hasattr(win, "_drag_offset"):
                win._drag_offset = None
            if moved:
                if hasattr(win, "_save_position"):
                    win._save_position()
            elif self.rect().contains(e.position().toPoint()):
                self.clicked.emit()
            e.accept()
        else:
            super().mouseReleaseEvent(e)


class FocusRing(QWidget):
    clicked = Signal()

    def __init__(self, pal, parent=None):
        super().__init__(parent)
        self.pal = pal
        self.frac = 0.0
        self.text = "25:00"
        self.active = False
        self.setFixedSize(84, 84)
        self.setCursor(Qt.PointingHandCursor)
        self.setToolTip("点击：开始 / 暂停专注")

    def set_pal(self, pal):
        self.pal = pal
        self.update()

    def set_state(self, frac: float, text: str, active: bool):
        self.frac = max(0.0, min(1.0, frac))
        self.text = text
        self.active = active
        self.update()

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.LeftButton and self.rect().contains(e.position().toPoint()):
            self.clicked.emit()

    def paintEvent(self, e):
        p = QPainter(self)
        # 透明命中区：Windows 分层窗口按像素 alpha 判定点击穿透，全透明处会点到桌面。
        # 这里用几乎不可见（alpha=1）的实心圆铺满整个圆形范围，保证圆环内任意位置
        # 都能响应左键开始/暂停、右键菜单和拖动。
        p.save()
        p.setRenderHint(QPainter.Antialiasing, False)
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(0, 0, 0, 1))
        p.drawEllipse(self.rect())
        p.restore()
        p.setRenderHint(QPainter.Antialiasing)
        w = self.width()
        pad = w * 0.06
        rect = QRectF(pad, pad, w - pad * 2, w - pad * 2)
        pen_w = max(3.5, w * 0.0655)
        pen = QPen(self.pal["track"])
        pen.setWidthF(pen_w)
        pen.setCapStyle(Qt.RoundCap)
        p.setPen(pen)
        p.setBrush(Qt.NoBrush)
        p.drawEllipse(rect)
        if self.frac > 0:
            pen = QPen(self.pal["accent"])
            pen.setWidthF(pen_w)
            pen.setCapStyle(Qt.RoundCap)
            p.setPen(pen)
            p.drawArc(rect, 90 * 16, -int(self.frac * 360 * 16))
        f = QFont("Segoe UI")
        f.setPixelSize(max(13, int(round(w * 0.178))))
        p.setFont(f)
        p.setPen(self.pal["text"] if self.active else self.pal["sub"])
        p.drawText(self.rect(), Qt.AlignCenter, self.text)


class HabitChip(QWidget):
    """事项打卡小卡片：点击切换今日完成，双击或右键进入编辑事项。"""

    def __init__(self, habit_id, name, checked, pal, on_toggle, on_edit, parent=None):
        super().__init__(parent)
        self.habit_id = habit_id
        self.name = name
        self.checked = checked
        self.pal = pal
        self._on_toggle = on_toggle
        self._on_edit = on_edit
        self._hover = False
        self._dbl_t = 0.0
        self.setFixedHeight(34)
        self.setCursor(Qt.PointingHandCursor)
        self.setToolTip("点击：标记今天已完成 / 取消\n双击：编辑事项")

    def sizeHint(self):
        return QSize(140, 34)

    def set_pal(self, pal):
        self.pal = pal
        self.update()

    def set_checked(self, checked: bool):
        self.checked = checked
        self.update()

    def enterEvent(self, e):
        self._hover = True
        self.update()

    def leaveEvent(self, e):
        self._hover = False
        self.update()

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.LeftButton and self.rect().contains(e.position().toPoint()):
            # 双击的第一下 release 会被吞掉，避免误打卡；真正的双击在下面显式撤销
            if time.time() - self._dbl_t < 0.35:
                self._dbl_t = 0.0
                return
            self._on_toggle(self.habit_id)

    def mouseDoubleClickEvent(self, e):
        if e.button() == Qt.LeftButton and self.rect().contains(e.position().toPoint()):
            self._dbl_t = time.time()
            self._on_edit(self.habit_id)

    def contextMenuEvent(self, e):
        menu = QMenu(self)
        style_menu(menu, self.pal)
        act = menu.addAction(f"编辑「{self.name}」…")
        act.triggered.connect(lambda: self._on_edit(self.habit_id))
        menu.exec(e.globalPos())

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        pal = self.pal
        r = QRectF(0.5, 0.5, self.width() - 1, self.height() - 1)
        bg = pal["accent_soft"] if self.checked else (pal["bg2_hover"] if self._hover else pal["bg2"])
        p.setPen(Qt.NoPen)
        p.setBrush(bg)
        p.drawRoundedRect(r, 10, 10)

        cx, cy, rad = 16.0, self.height() / 2.0, 7.5
        if self.checked:
            p.setPen(Qt.NoPen)
            p.setBrush(pal["accent"])
            p.drawEllipse(QPointF(cx, cy), rad, rad)
            pen = QPen(pal["on_accent"])
            pen.setWidthF(1.7)
            pen.setCapStyle(Qt.RoundCap)
            pen.setJoinStyle(Qt.RoundJoin)
            p.setPen(pen)
            p.setBrush(Qt.NoBrush)
            path = QPainterPath()
            path.moveTo(cx - 3.4, cy + 0.2)
            path.lineTo(cx - 0.9, cy + 2.8)
            path.lineTo(cx + 3.6, cy - 2.6)
            p.drawPath(path)
        else:
            pen = QPen(pal["accent"] if self._hover else pal["faint"])
            pen.setWidthF(1.5)
            p.setPen(pen)
            p.setBrush(Qt.NoBrush)
            p.drawEllipse(QPointF(cx, cy), rad - 0.5, rad - 0.5)

        f = QFont("Microsoft YaHei UI")
        f.setPixelSize(13)
        p.setFont(f)
        p.setPen(pal["accent"] if self.checked else pal["text"])
        fm = QFontMetrics(f)
        avail = self.width() - 30 - 8
        text = fm.elidedText(self.name, Qt.ElideRight, avail)
        p.drawText(QRectF(29, 0, avail, self.height()), Qt.AlignVCenter | Qt.AlignLeft, text)


# --------------------------------------------------------------------------- #
# 编辑事项：行内改名 + 拖动手柄排序 + 删除（页面内草稿，无系统弹窗）
# --------------------------------------------------------------------------- #
class HabitEditRow(QWidget):
    """编辑页一行：⠿ 拖动排序 · 行内改名（≤10 字）· ✕ 删除。"""

    ROW_H = 36
    HANDLE_W = 30
    DEL_W = 34

    def __init__(self, habit_id, name, pal, edit_list, parent=None):
        super().__init__(parent)
        self.habit_id = habit_id
        self.pal = pal
        self._list = edit_list
        self._hover = False
        self._dragging = False
        self._del_pressed = False
        self.setFixedHeight(self.ROW_H)
        self.setMinimumWidth(120)
        self.setMouseTracking(True)

        self.edit = QLineEdit(name, self)
        self.edit.setObjectName("habit_edit")
        self.edit.setMaxLength(10)
        self.edit.setPlaceholderText("事项名称（最多 10 字）")
        self.edit.setFrame(False)
        self.edit.installEventFilter(self)

    def set_pal(self, pal):
        self.pal = pal
        self.update()

    def eventFilter(self, obj, ev):
        if obj is self.edit and ev.type() in (QEvent.FocusIn, QEvent.FocusOut):
            self.update()
        return super().eventFilter(obj, ev)

    def resizeEvent(self, e):
        super().resizeEvent(e)
        self.edit.setGeometry(self.HANDLE_W - 4, 0,
                              max(40, self.width() - self.HANDLE_W - self.DEL_W), self.height())

    def enterEvent(self, e):
        self._hover = True
        self.update()

    def leaveEvent(self, e):
        self._hover = False
        self.unsetCursor()
        self.update()

    def focus_edit(self):
        self.edit.setFocus(Qt.OtherFocusReason)
        self.edit.deselect()
        self.edit.end(False)

    def mousePressEvent(self, e):
        if e.button() != Qt.LeftButton:
            return
        x = e.position().x()
        if x <= self.HANDLE_W:
            self._dragging = True
            self.setCursor(Qt.ClosedHandCursor)
            self.grabMouse()
            self._list.begin_drag(self)
            e.accept()
        elif x >= self.width() - self.DEL_W:
            self._del_pressed = True
            self.update()
            e.accept()

    def mouseMoveEvent(self, e):
        if self._dragging:
            self._list.drag_to(e.globalPosition().toPoint())
            e.accept()
            return
        x = e.position().x()
        if x <= self.HANDLE_W:
            self.setCursor(Qt.OpenHandCursor)
        else:
            self.unsetCursor()

    def mouseReleaseEvent(self, e):
        if e.button() != Qt.LeftButton:
            return
        if self._dragging:
            self._dragging = False
            self.releaseMouse()
            self.unsetCursor()
            self._list.end_drag(self)
            e.accept()
        elif self._del_pressed:
            self._del_pressed = False
            self.update()
            if e.position().x() >= self.width() - self.DEL_W:
                self._list.remove_row(self)
            e.accept()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        pal = self.pal
        r = QRectF(0.5, 0.5, self.width() - 1, self.height() - 1)
        if self._dragging:
            p.setPen(QPen(pal["accent"], 1.2))
            p.setBrush(pal["accent_soft"])
        elif self._hover or self.edit.hasFocus():
            p.setPen(Qt.NoPen)
            p.setBrush(pal["bg2_hover"])
        else:
            p.setPen(Qt.NoPen)
            p.setBrush(pal["bg2"])
        p.drawRoundedRect(r, 10, 10)

        # 拖动手柄：两列三行小点
        col = pal["accent"] if self._dragging else (pal["sub"] if self._hover else pal["faint"])
        p.setPen(Qt.NoPen)
        p.setBrush(col)
        hx, hy = 13.0, self.height() / 2.0
        for dx in (-2.2, 2.2):
            for dy in (-4.4, 0.0, 4.4):
                p.drawEllipse(QPointF(hx + dx, hy + dy), 1.15, 1.15)

        # 删除 ✕
        cx, cy = self.width() - self.DEL_W / 2.0, self.height() / 2.0
        pen = QPen(pal["accent"] if (self._del_pressed or self._hover) else pal["faint"])
        pen.setWidthF(1.5)
        pen.setCapStyle(Qt.RoundCap)
        p.setPen(pen)
        s = 3.6
        p.drawLine(QPointF(cx - s, cy - s), QPointF(cx + s, cy + s))
        p.drawLine(QPointF(cx + s, cy - s), QPointF(cx - s, cy + s))


class HabitEditList(QWidget):
    """编辑页的单列事项列表：高度随行数增长，支持拖动手柄上下换位。"""

    def __init__(self, pal, on_changed=None, parent=None):
        super().__init__(parent)
        self.pal = pal
        self._on_changed = on_changed
        self.rows: list[HabitEditRow] = []
        self._drag_row: HabitEditRow | None = None
        self.lay = QVBoxLayout(self)
        self.lay.setContentsMargins(0, 0, 0, 0)
        self.lay.setSpacing(6)
        self.lay.setAlignment(Qt.AlignTop)

    def set_pal(self, pal):
        self.pal = pal
        for r in self.rows:
            r.set_pal(pal)

    def set_items(self, items: list[dict]):
        for r in self.rows:
            self.lay.removeWidget(r)
            r.hide()
            r.setParent(None)
            r.deleteLater()
        self.rows = []
        self._drag_row = None
        for it in items:
            self._append(str(it["id"]), str(it.get("name", "")))
        self._relayout()

    def _append(self, hid: str, name: str):
        row = HabitEditRow(hid, name, self.pal, self)
        row.edit.textEdited.connect(self._changed)
        row.show()
        self.rows.append(row)
        self.lay.addWidget(row)
        return row

    def _relayout(self):
        for r in self.rows:
            self.lay.removeWidget(r)
        for i, r in enumerate(self.rows):
            r.setParent(self)
            self.lay.insertWidget(i, r)
            r.show()
        self.updateGeometry()

    def _changed(self, *_):
        if self._on_changed is not None:
            self._on_changed()

    def add_row(self, hid: str, name: str = "") -> HabitEditRow:
        row = self._append(hid, name)
        self._relayout()
        row.focus_edit()
        self._changed()
        return row

    def remove_row(self, row: HabitEditRow):
        if row not in self.rows:
            return
        if self._drag_row is row:
            self._drag_row = None
        self.rows.remove(row)
        self.lay.removeWidget(row)
        row.hide()
        row.setParent(None)
        row.deleteLater()
        self._relayout()
        self._changed()

    # ---- 拖动排序 ----
    def begin_drag(self, row: HabitEditRow):
        if row in self.rows:
            self._drag_row = row
            row.raise_()
            row.update()

    def drag_to(self, global_pos: QPoint):
        row = self._drag_row
        if row is None or row not in self.rows:
            return
        y = self.mapFromGlobal(global_pos).y()
        pitch = HabitEditRow.ROW_H + self.lay.spacing()
        n = len(self.rows)
        idx = int(round((y - HabitEditRow.ROW_H / 2.0) / pitch))
        idx = max(0, min(n - 1, idx))
        cur = self.rows.index(row)
        if idx != cur:
            self.rows.pop(cur)
            self.rows.insert(idx, row)
            self._relayout()

    def end_drag(self, row: HabitEditRow):
        if self._drag_row is row:
            self._drag_row = None
            row.update()
            self._changed()

    def items(self) -> list[dict]:
        return [{"id": r.habit_id, "name": r.edit.text().strip()} for r in self.rows]


# --------------------------------------------------------------------------- #
# 右上角「慧慈」：原创水墨小沙弥动图映射
# --------------------------------------------------------------------------- #
MONK_PACKS = {
    "huici": {"label": "慧慈", "desc": "原创水墨", "dir": BASE_DIR / "assets" / "monk_ink"},
}
MONK_PACK_ORDER = ("huici",)
MONK_DIR = MONK_PACKS["huici"]["dir"]
MONK_MAP_PATH = MONK_DIR / "monk_map.json"


def monk_pack_dir(pack: str) -> Path:
    return MONK_PACKS.get(pack, MONK_PACKS["huici"])["dir"]


def monk_pack_available(pack: str) -> bool:
    if pack not in MONK_PACKS:
        return False
    d = MONK_PACKS[pack]["dir"]
    return (d / "monk_map.json").exists() or any(d.glob("*.gif"))


def available_monk_packs() -> list[str]:
    return [p for p in MONK_PACK_ORDER if monk_pack_available(p)]


def resolve_monk_pack(preferred: str | None = None) -> str:
    """仅一套「慧慈」形象；兼容旧设置中的其他版本名。"""
    avail = available_monk_packs()
    if preferred in avail:
        return str(preferred)
    return avail[0] if avail else "huici"


def monk_pack_label(pack: str) -> str:
    return MONK_PACKS.get(pack, MONK_PACKS["huici"])["label"]


def parse_pack_arg(argv: list[str]) -> str | None:
    """解析命令行 --pack huici|慧慈（也接受 --pack=huici），保留兼容入口。"""
    alias = {"huici": "huici", "慧慈": "huici"}
    want = None
    for i, a in enumerate(argv):
        v = None
        if a == "--pack" and i + 1 < len(argv):
            v = argv[i + 1]
        elif a.startswith("--pack="):
            v = a.split("=", 1)[1]
        if v is not None:
            want = alias.get(v.strip())
    return want


def instance_key(pack: str) -> str:
    """单实例通道：重复启动只唤出已有窗口。"""
    return f"DeskStickerWidget_SingleInstance_v1_{pack if pack in MONK_PACKS else 'huici'}"


def load_monk_map(pack: str = "huici") -> dict:
    """读取指定版本的 monk_map.json：groups = 动作/事项 → 动图列表（首张主选，其余备用）。

    只保留磁盘上真实存在的 GIF；若映射文件缺失，则退化为扫描目录。
    """
    d = monk_pack_dir(pack)
    map_path = d / "monk_map.json"
    groups: dict[str, list[str]] = {}
    if map_path.exists():
        try:
            data = json.loads(map_path.read_text(encoding="utf-8"))
            raw = data.get("groups") if isinstance(data, dict) else None
            if isinstance(raw, dict):
                for g, keys in raw.items():
                    if isinstance(keys, list):
                        ok = [k for k in keys if isinstance(k, str) and (d / f"{k}.gif").exists()]
                        if ok:
                            groups[str(g)] = list(dict.fromkeys(ok))
            amb = data.get("ambient") if isinstance(data, dict) else None
            if isinstance(amb, list):
                ok = [k for k in amb if isinstance(k, str) and (d / f"{k}.gif").exists()]
                if ok:
                    groups["ambient"] = list(dict.fromkeys(groups.get("ambient", []) + ok))
        except Exception:
            groups = {}
    if not groups and d.exists():
        allf = sorted(p.stem for p in d.glob("*.gif"))
        if allf:
            groups = {g: list(allf) for g in ("idle", "meditate", "stretch", "happy", "greet", "ambient")}
    return {"groups": groups}


class MascotWidget(QWidget):
    """右上角「慧慈」（原创水墨小沙弥动图版，固定在右上角）。

    - 平时安静待机（微笑 / 合十 / 歪头），每隔一两分钟换一张待机图或冒一个氛围小动作
    - 专注中：坐禅（盘坐 / 敲木鱼 / 结定印 / 合十 / 嘘…），每隔半分钟到一分钟换一个坐姿
    - 专注结束：伸懒腰（引磬声同时响起）
    - 打卡事项：读书 / 听歌 / 写作 / 止观 / 吃饭 / 喝水 / 运动 / 睡觉 → 对应动图，组内随机轮换
    - 点一下：打招呼 / 换一个表情；双击：在慧慈动图与书法「禅」字之间切换
    - 右键菜单同样可在「慧慈 / 禅字」间切换
    """

    toggle_mode = Signal()   # 双击慧慈区域：请求切换 慧慈动图 ⇄ 禅字

    DUR = {
        "read": 4.6, "listen": 4.4, "write": 4.6, "meditate": 4.2, "eat": 4.4, "drink": 4.0,
        "sport": 4.6, "doze": 5.0, "stretch": 3.6, "happy": 3.0, "greet": 3.0, "ambient": 6.0,
    }
    AMBIENT_EVERY = (55.0, 135.0)     # 空闲时冒出氛围动作的间隔（秒）
    ROTATE_IDLE = (75.0, 170.0)       # 待机图换一张的间隔
    ROTATE_MEDITATE = (34.0, 70.0)    # 专注中换坐姿的间隔

    def __init__(self, pal, mode="monk", pack: str | None = None, parent=None):
        super().__init__(parent)
        self.pal = pal
        self.mode = mode if mode in ("monk", "zen") else "monk"
        self.pack = resolve_monk_pack(pack or "huici")
        self._dir = monk_pack_dir(self.pack)
        self.base_pose = "idle"          # idle / meditate
        self.action = None               # (name, start_time, duration) 临时动作
        self._hover = False
        self._pressed = False
        self._born = time.time()

        self._maps = load_monk_map(self.pack)
        self._movie = None
        self._movie_key = None
        self._movie_loops = 0
        self._base_key = None
        self._cur_key = None
        self._bad: set[str] = set()
        self._prev_frame = 0
        self._loops_done = 0
        self._action_seq = 0
        self._next_ambient = time.time() + random.uniform(30.0, 60.0)
        self._next_idle = time.time() + random.uniform(*self.ROTATE_IDLE)
        self._next_meditate = time.time() + random.uniform(*self.ROTATE_MEDITATE)
        self._glyph_pm = None

        self.setMinimumSize(134, 150)
        self.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
        self.setAttribute(Qt.WA_TranslucentBackground, True)
        self.setMouseTracking(True)
        self.setCursor(Qt.PointingHandCursor)
        self._refresh_tooltip()

        self._timer = QTimer(self)
        self._timer.setInterval(60)
        self._timer.timeout.connect(self._on_tick)
        self._timer.start()

        if self.mode == "monk":
            self._show_base(force=True)

    # ---------------- 外部接口 ----------------
    def _refresh_tooltip(self):
        label = monk_pack_label(self.pack)
        self.setToolTip(f"{label}在陪你：专注时坐禅，打卡时做动作，平时也会时不时换个表情\n"
                        f"点一下：打招呼 / 换表情　双击：切换慧慈 / 禅字")

    def set_pal(self, pal):
        self.pal = pal
        self.update()

    def set_pack(self, pack: str):
        """重新加载形象素材（本仓库仅慧慈一套，保留兼容接口）。"""
        pack = resolve_monk_pack(pack)
        if pack == self.pack:
            return
        self.pack = pack
        self._dir = monk_pack_dir(pack)
        self._maps = load_monk_map(pack)
        self._bad.clear()
        self._action_seq += 1
        self.action = None
        self._stop_movie()
        self._movie_key = None
        self._cur_key = None
        self._base_key = None
        self._loops_done = 0
        self._prev_frame = 0
        now = time.time()
        self._next_ambient = now + random.uniform(30.0, 60.0)
        self._next_idle = now + random.uniform(*self.ROTATE_IDLE)
        self._next_meditate = now + random.uniform(*self.ROTATE_MEDITATE)
        self._refresh_tooltip()
        if self.mode == "monk":
            self._show_base(force=True)
        self.update()

    def set_mode(self, mode: str):
        if mode not in ("monk", "zen") or mode == self.mode:
            return
        self.mode = mode
        if mode == "zen":
            self.action = None
            self._stop_movie()
            self._cur_key = None
        else:
            self.action = None
            self._cur_key = None
            self._show_base(force=True)
        self.update()

    def set_base_pose(self, pose: str):
        if pose not in ("idle", "meditate"):
            pose = "idle"
        if pose == self.base_pose:
            return
        self.base_pose = pose
        if self.mode == "monk":
            self.action = None
            self._base_key = None
            self._show_base(force=True)
            if pose == "meditate":
                self._next_meditate = time.time() + random.uniform(*self.ROTATE_MEDITATE)
        self.update()

    def play(self, name: str, dur: float | None = None, as_action: bool = False):
        if name in ("idle", "meditate") and not as_action:
            self.set_base_pose(name)
            return
        if name == "chant":
            name = "listen"
        if name not in self.DUR and name != "happy":
            name = "happy"
        self._start_action(name, dur)

    def shuffle(self):
        """右键「换一种表情」：随机冒一个氛围小动作。"""
        if self.mode != "monk":
            return
        self.action = None
        keys = self._keys("ambient")
        if keys:
            self._start_action("ambient", key=random.choice(keys), loops=2)

    # ---------------- 动图切换 ----------------
    def _keys(self, group: str) -> list[str]:
        ks = self._maps["groups"].get(group) or []
        return [k for k in ks if k not in self._bad and (self._dir / f"{k}.gif").exists()]

    def _pick(self, group: str, avoid: str | None = None) -> str | None:
        """组内挑一张：一半概率用主选（列表首张），否则在余下备选里随机，并尽量避开当前这张。"""
        ks = self._keys(group)
        if not ks:
            return None
        avoid = self._cur_key if avoid is None else avoid
        if avoid and len(ks) > 1 and avoid in ks:
            ks = [k for k in ks if k != avoid]
        if not ks:
            return None
        if len(ks) > 1 and random.random() < 0.5:
            return ks[0]
        return random.choice(ks)

    def _set_gif(self, key: str, loops: int) -> bool:
        path = self._dir / f"{key}.gif"
        if not path.exists():
            return False
        if self._cur_key == key and self._movie is not None and self._movie_loops == loops:
            return True
        mv = QMovie(str(path), QByteArray(), self)
        mv.setCacheMode(QMovie.CacheAll)
        if not mv.isValid():
            self._bad.add(key)
            return False
        mv.frameChanged.connect(self._on_frame)
        mv.finished.connect(self._on_movie_finished)
        mv.jumpToFrame(0)
        mv.start()
        old = self._movie
        self._movie = mv
        self._movie_key = key
        self._movie_loops = loops
        self._loops_done = 0
        self._prev_frame = mv.currentFrameNumber()
        self._cur_key = key
        if old is not None:
            old.stop()
            old.deleteLater()
        self.update()
        return True

    def _stop_movie(self):
        if self._movie is not None:
            self._movie.stop()
            self._movie.deleteLater()
            self._movie = None
        self._movie_key = None

    def _on_frame(self, *args):
        mv = self._movie
        if mv is None:
            return
        self.update()
        # QMovie 没有循环次数接口（沿用 GIF 自带的循环设置），这里按帧号回绕自己计数
        if self.action is None or self._movie_loops <= 0:
            return
        fc, fn = mv.frameCount(), mv.currentFrameNumber()
        if fc <= 1:
            return
        if self._prev_frame == fc - 1 and fn == 0:
            self._loops_done += 1
            if self._loops_done >= self._movie_loops:
                token = self._action_seq
                QTimer.singleShot(0, lambda tk=token: self._finish_action(tk))
        self._prev_frame = fn

    def _on_movie_finished(self):
        if self.sender() is not self._movie:
            return
        if self.action is not None:
            self._finish_action()

    def _finish_action(self, token=None):
        if token is not None and token != self._action_seq:
            return
        if self.action is None:
            return
        self.action = None
        self._show_base(force=True)

    def _show_base(self, force: bool = False, key: str | None = None):
        if self.mode != "monk":
            return
        group = "meditate" if self.base_pose == "meditate" else "idle"
        home = self._keys(group)
        k = key
        if not k:
            if self._base_key and self._base_key in home:
                k = self._base_key
            else:
                k = self._pick(group)
        if not k:
            k = self._pick("ambient") or self._pick("happy") or self._pick("greet")
        if not k:
            return
        if k in home:
            self._base_key = k
        if force or self._cur_key != k:
            self._set_gif(k, -1)

    def _start_action(self, name: str, dur: float | None = None, key: str | None = None,
                      loops: int | None = None):
        now = time.time()
        d = float(dur or self.DUR.get(name, 3.0))
        self._action_seq += 1
        if self.mode != "monk":
            self.action = (name, now, d)
            self.update()
            return
        k = key or self._pick(name)
        if not k:
            return
        if loops is None:
            loops = 2 if name == "ambient" else 1
        self.action = (name, now, d)
        if not self._set_gif(k, loops):
            self.action = None
            self._show_base(force=True)
        elif self._movie is not None and self._movie.frameCount() <= 1:
            token = self._action_seq
            QTimer.singleShot(int(d * 1000), lambda tk=token: self._finish_action(tk))
        self.update()

    def _on_tick(self):
        now = time.time()
        if self.mode == "zen":
            if self.action is not None:
                _, t0, dur = self.action
                if now - t0 >= dur:
                    self.action = None
                    self.update()
            return
        if self.action is not None:
            _, t0, dur = self.action
            if now - t0 > dur + 4.0:      # 兜底：动图若没触发回绕/finished
                self._finish_action()
            return
        if self._hover or self._pressed:
            return
        if self.base_pose == "meditate":
            if now >= self._next_meditate:
                self._next_meditate = now + random.uniform(*self.ROTATE_MEDITATE)
                k = self._pick("meditate")
                if k and k != self._base_key:
                    self._base_key = k
                    self._set_gif(k, -1)
        else:
            if now >= self._next_idle:
                self._next_idle = now + random.uniform(*self.ROTATE_IDLE)
                k = self._pick("idle")
                if k and k != self._base_key:
                    self._base_key = k
                    self._set_gif(k, -1)
            if now >= self._next_ambient:
                self._next_ambient = now + random.uniform(*self.AMBIENT_EVERY)
                if self._keys("ambient"):
                    self._start_action("ambient")

    # ---------------- 鼠标交互 ----------------
    def _gif_rect(self) -> QRectF:
        w, h = max(1, self.width()), max(1, self.height())
        side = max(64.0, min(w - 4.0, h - 2.0))
        return QRectF((w - side) / 2.0, (h - side) / 2.0 + 1.0, side, side)

    def _hit(self, pos) -> bool:
        if self.mode == "zen":
            w, h = max(1, self.width()), max(1, self.height())
            tw = min(w * 0.58, 88.0)
            th = tw * 1.16
            return QRectF(w / 2.0 - tw / 2.0, h / 2.0 + 2.0 - th / 2.0, tw, th).contains(pos)
        return self._gif_rect().contains(pos)

    def enterEvent(self, e):
        self._hover = True
        self.update()

    def leaveEvent(self, e):
        self._hover = False
        self.update()

    def mousePressEvent(self, e):
        win = self.window()
        if e.button() == Qt.LeftButton:
            if self._hit(e.position()):
                self._pressed = True
                self.update()
            elif hasattr(win, "_drag_offset"):
                win._drag_offset = e.globalPosition().toPoint() - win.frameGeometry().topLeft()
                e.accept()
        elif e.button() == Qt.RightButton:
            if hasattr(win, "_show_menu"):
                win._show_menu(e.globalPosition().toPoint())
            e.accept()

    def mouseMoveEvent(self, e):
        win = self.window()
        if self._pressed:
            self.update()
            return
        if (e.buttons() & Qt.LeftButton) and hasattr(win, "_drag_offset") and win._drag_offset is not None:
            win.move(e.globalPosition().toPoint() - win._drag_offset)
            e.accept()
            return
        inside = self._hit(e.position())
        self.setCursor(Qt.PointingHandCursor if inside else Qt.ArrowCursor)
        self.update()

    def mouseReleaseEvent(self, e):
        win = self.window()
        if e.button() == Qt.LeftButton:
            if self._pressed:
                self._pressed = False
                hit = self._hit(e.position())
                self.update()
                if hit:
                    self.on_click()
            elif getattr(win, "_drag_offset", None) is not None:
                win._drag_offset = None
                if hasattr(win, "_save_position"):
                    win._save_position()

    def on_click(self):
        if self.mode != "monk":
            self._start_action("happy")
            return
        self.action = None
        ks = self._keys("greet")
        if ks:
            self._start_action("greet", key=random.choice(ks), loops=1)
        else:
            self._start_action("happy")

    def mouseDoubleClickEvent(self, e):
        """双击慧慈 / 禅字区域：切换两种形象（与右键菜单等效）。"""
        if e.button() == Qt.LeftButton and self._hit(e.position()):
            self._pressed = False
            self.update()
            self.toggle_mode.emit()
            e.accept()
            return
        super().mouseDoubleClickEvent(e)

    def wheelEvent(self, e):
        win = self.window()
        if hasattr(win, "wheelEvent"):
            win.wheelEvent(e)

    def contextMenuEvent(self, e):
        win = self.window()
        if hasattr(win, "_show_menu"):
            win._show_menu(e.globalPos())

    def hideEvent(self, e):
        self._timer.stop()
        super().hideEvent(e)

    def showEvent(self, e):
        self._timer.start()
        super().showEvent(e)

    # ---------------- 绘制入口 ----------------
    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing, True)
        p.setRenderHint(QPainter.SmoothPixmapTransform, True)
        p.setRenderHint(QPainter.TextAntialiasing, True)
        now = time.time()
        if self.mode == "zen":
            act, u = None, 0.0
            if self.action is not None:
                name, t0, dur = self.action
                u = min(1.0, max(0.0, (now - t0) / max(0.05, dur)))
                act = name
                if u >= 1.0:
                    self.action = None
                    act = None
            self._paint_zen(p, now - self._born, act, u)
            return
        self._paint_monk(p)

    def _paint_monk(self, p):
        pm = self._movie.currentPixmap() if self._movie is not None else QPixmap()
        if pm.isNull():
            return
        rect = self._gif_rect()
        if self._hover:
            g = rect.width() * 0.018
            rect = rect.adjusted(-g, -g, g, g)
        p.save()
        p.drawPixmap(rect, pm, QRectF(pm.rect()))
        p.restore()

    # ================= 书法「禅」字（水墨宣纸小笺） =================
    def _glyph(self) -> QPixmap:
        if self._glyph_pm is None:
            path = BASE_DIR / "assets" / "chan_ink.png"
            self._glyph_pm = QPixmap(str(path)) if path.exists() else QPixmap()
        return self._glyph_pm

    def _paint_zen(self, p, t, act, u):
        w, h = max(1, self.width()), max(1, self.height())
        cx, cy = w / 2.0, h / 2.0 + 2.0
        pulse = 0.5 + 0.5 * math.sin(t * 2 * math.pi / 4.2)
        med = self.base_pose == "meditate"

        tile_w = min(w * 0.62, 94.0)
        tile_h = tile_w * 1.14
        rect = QRectF(-tile_w / 2.0, -tile_h / 2.0, tile_w, tile_h)

        scale = 1.0
        if act in ("happy", "stretch", "sport"):
            scale = 1.0 + 0.085 * math.sin(min(1.0, max(0.0, u)) * math.pi)
        elif act is not None:
            scale = 1.0 + 0.03 * math.sin(min(1.0, u * 4) * math.pi)
        elif self._hover:
            scale = 1.035

        p.save()
        p.translate(cx, cy)
        p.scale(scale, scale)

        # 淡墨晕染（专注打坐时随呼吸一明一暗，像墨在水里散开）
        halo = 0.24 + ((0.10 + 0.16 * pulse) if med else 0.0)
        if act is not None:
            halo += 0.10 * math.sin(min(1.0, max(0.0, u)) * math.pi)
        p.setPen(Qt.NoPen)
        for i, (kx, ky, rr) in enumerate(((0.0, 0.03, 0.72), (0.05, -0.06, 0.62), (-0.06, 0.06, 0.58))):
            rr2 = tile_w * rr * (1.0 + (0.07 * pulse if med else 0.0))
            grad = QRadialGradient(QPointF(tile_w * kx, tile_h * ky), rr2)
            c = QColor("#2A2A2A"); c.setAlpha(int(255 * halo * (0.10 + 0.05 * i)))
            grad.setColorAt(0.0, c)
            c2 = QColor("#2A2A2A"); c2.setAlpha(0)
            grad.setColorAt(1.0, c2)
            p.setBrush(QBrush(grad))
            p.drawEllipse(QPointF(tile_w * kx, tile_h * ky), rr2, rr2)

        # 纸笺投影
        for i in range(5, 0, -1):
            c = QColor(0, 0, 0, 14 - i * 2)
            p.setPen(Qt.NoPen); p.setBrush(c)
            p.drawRoundedRect(rect.adjusted(-i * 0.45, -i * 0.25 + 2.2, i * 0.45, i * 0.65 + 2.2), 12 + i, 12 + i)

        # 宣纸底
        lg = QLinearGradient(rect.topLeft(), rect.bottomRight())
        lg.setColorAt(0.0, QColor("#FCF8EF"))
        lg.setColorAt(0.5, QColor("#F5EEE0"))
        lg.setColorAt(1.0, QColor("#ECE3D1"))
        p.setPen(QPen(QColor("#C8BAA2"), 1.0))
        p.setBrush(QBrush(lg))
        p.drawRoundedRect(rect, 10, 10)

        clip = QPainterPath()
        clip.addRoundedRect(rect, 10, 10)
        p.save()
        p.setClipPath(clip)
        rnd = random.Random(20261227)
        # 纸纤维与淡墨点（确定性随机，避免每帧闪动）
        for _ in range(110):
            sx = rnd.uniform(rect.left(), rect.right())
            sy = rnd.uniform(rect.top(), rect.bottom())
            ln = rnd.uniform(1.2, 4.4)
            ang = rnd.uniform(-0.55, 0.55)
            if rnd.random() < 0.55:
                c = QColor(120, 98, 72, rnd.randint(6, 16))
            else:
                c = QColor(255, 255, 255, rnd.randint(12, 30))
            p.setPen(QPen(c, rnd.uniform(0.4, 0.9)))
            p.drawLine(QPointF(sx, sy), QPointF(sx + ln * math.cos(ang), sy + ln * math.sin(ang)))
        # 纸边做旧
        pg = QRadialGradient(QPointF(0, 0), tile_w * 0.86)
        pg.setColorAt(0.0, QColor(255, 255, 255, 0))
        pg.setColorAt(0.76, QColor(140, 112, 76, 0))
        pg.setColorAt(1.0, QColor(125, 100, 66, 52))
        p.setPen(Qt.NoPen); p.setBrush(QBrush(pg))
        p.drawRoundedRect(rect, 10, 10)
        p.restore()

        # 细墨框（手绘双线感）
        p.setBrush(Qt.NoBrush)
        p.setPen(QPen(QColor(36, 32, 27, 84), 1.0))
        p.drawRoundedRect(rect.adjusted(3.4, 3.4, -3.4, -3.4), 8, 8)

        # 墨字
        pm = self._glyph()
        if not pm.isNull():
            gh = tile_h * 0.78
            gw = gh * pm.width() / pm.height()
            if gw > tile_w * 0.84:
                gw = tile_w * 0.84
                gh = gw * pm.height() / pm.width()
            target = QRectF(-gw / 2.0 - 0.5, -gh / 2.0 - 1.0, gw, gh)
            p.setOpacity(0.95)
            p.drawPixmap(target, pm, QRectF(pm.rect()))
            p.setOpacity(1.0)
        else:
            f = QFont()
            f.setFamilies(["KaiTi", "STKaiti", "FangSong", "Microsoft YaHei"])
            f.setPixelSize(int(tile_h * 0.56))
            p.setFont(f)
            p.setPen(QColor("#1E1C1A"))
            p.drawText(rect, Qt.AlignCenter, "禅")

        # 朱文小印
        seal_w = tile_w * 0.155
        sx0 = rect.right() - seal_w - 6.0
        sy0 = rect.bottom() - seal_w - 8.5
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(166, 50, 40, 206))
        p.drawRoundedRect(QRectF(sx0, sy0, seal_w, seal_w), 1.6, 1.6)
        fs = QFont()
        fs.setFamilies(["KaiTi", "STKaiti", "FangSong", "SimSun"])
        fs.setPixelSize(max(8, int(seal_w * 0.78)))
        fs.setBold(True)
        p.setFont(fs)
        p.setPen(QColor(250, 244, 232, 236))
        p.drawText(QRectF(sx0, sy0 - 0.5, seal_w, seal_w), Qt.AlignCenter, "心")
        p.restore()


class StatsChart(QWidget):
    """周 / 月执行情况：自绘格子。"""

    def __init__(self, pal, parent=None):
        super().__init__(parent)
        self.pal = pal
        self.habits: list[dict] = []
        self.records: dict[str, set] = {}
        self.mode = "week"
        self.setMinimumHeight(300)
        self.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)

    def set_pal(self, pal):
        self.pal = pal
        self.update()

    def set_data(self, habits, records):
        self.habits = list(habits)
        self.records = records
        self.update()

    def set_mode(self, mode: str):
        self.mode = mode
        self.update()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        p.setRenderHint(QPainter.TextAntialiasing)
        pal = self.pal
        w, h = self.width(), self.height()
        today = date.today()
        habits = self.habits
        if not habits:
            f = QFont("Microsoft YaHei UI")
            f.setPixelSize(12)
            p.setFont(f)
            p.setPen(pal["faint"])
            p.drawText(self.rect(), Qt.AlignCenter, "还没有事项，回去添加一个吧")
            return
        rec = self.records
        n = len(habits)

        def done_on(hid, d):
            return hid in rec.get(d.isoformat(), ())

        top, header_h, footer_h = 4, 22, 24

        if self.mode == "week":
            monday = today - timedelta(days=today.weekday())
            days = [monday + timedelta(days=i) for i in range(7)]
            left_w, right_w = 62, 30
            colw = max(1.0, (w - left_w - right_w) / 7.0)
            avail_h = h - top - header_h - footer_h
            row_h = max(20.0, min(40.0, avail_h / n))
            block_y = top + header_h + max(0.0, (avail_h - row_h * n) / 2.0)
            rad = min(8.0, row_h / 2.0 - 5.0)

            # 表头：周一 ~ 周日
            f = QFont("Microsoft YaHei UI")
            f.setPixelSize(11)
            for i, d in enumerate(days):
                cx = left_w + colw * (i + 0.5)
                f.setBold(d == today)
                p.setFont(f)
                p.setPen(pal["accent"] if d == today else pal["faint"])
                p.drawText(QRectF(cx - colw / 2, top, colw, header_h), Qt.AlignCenter, "一二三四五六日"[i])

            # 整体统计
            elapsed_days = sum(1 for d in days if d <= today)
            full_days = sum(
                1 for d in days
                if d <= today and all(done_on(hb["id"], d) for hb in habits)
            )
            done_total = 0

            fn = QFont("Microsoft YaHei UI")
            fn.setPixelSize(12)
            fm = QFontMetrics(fn)
            fc = QFont("Segoe UI")
            fc.setPixelSize(11)
            y0 = block_y
            for i, hb in enumerate(habits):
                cy = y0 + i * row_h + row_h / 2
                p.setFont(fn)
                p.setPen(pal["text"])
                name = fm.elidedText(hb["name"], Qt.ElideRight, left_w - 8)
                p.drawText(QRectF(0, cy - row_h / 2, left_w - 8, row_h), Qt.AlignVCenter | Qt.AlignLeft, name)
                cnt = 0
                for j, d in enumerate(days):
                    cx = left_w + colw * (j + 0.5)
                    if done_on(hb["id"], d):
                        cnt += 1
                        p.setPen(Qt.NoPen)
                        p.setBrush(pal["accent"])
                        p.drawEllipse(QPointF(cx, cy), rad, rad)
                    elif d > today:
                        p.setPen(Qt.NoPen)
                        p.setBrush(pal["future"])
                        p.drawEllipse(QPointF(cx, cy), rad, rad)
                    else:
                        pen = QPen(pal["accent"] if d == today else pal["track"])
                        pen.setWidthF(1.6)
                        p.setPen(pen)
                        p.setBrush(Qt.NoBrush)
                        p.drawEllipse(QPointF(cx, cy), rad - 0.8, rad - 0.8)
                done_total += cnt
                p.setFont(fc)
                p.setPen(pal["accent"] if cnt else pal["faint"])
                p.drawText(QRectF(w - right_w, cy - row_h / 2, right_w, row_h),
                           Qt.AlignVCenter | Qt.AlignRight, str(cnt))

            slots = n * elapsed_days
            rate = done_total / slots if slots else 0.0
            f3 = QFont("Microsoft YaHei UI")
            f3.setPixelSize(11)
            p.setFont(f3)
            p.setPen(pal["sub"])
            p.drawText(QRectF(0, h - footer_h, w, footer_h), Qt.AlignVCenter | Qt.AlignLeft,
                       f"本周完成 {done_total} 次 · 完成率 {rate:.0%}")
            p.drawText(QRectF(0, h - footer_h, w, footer_h), Qt.AlignVCenter | Qt.AlignRight,
                       f"全勤 {full_days} 天")
        else:
            days_in_month = calendar.monthrange(today.year, today.month)[1]
            elapsed = today.day
            row_h = max(30.0, (h - top - header_h - footer_h) / n)

            # 表头
            f = QFont("Microsoft YaHei UI")
            f.setPixelSize(11)
            p.setFont(f)
            p.setPen(pal["faint"])
            p.drawText(QRectF(0, top, w, header_h), Qt.AlignVCenter | Qt.AlignLeft,
                       f"{today.year}年{today.month}月 · 已过 {elapsed} 天")

            gap = 2.0
            sq = (w - gap * (days_in_month - 1)) / days_in_month
            sq = max(4.0, min(9.0, sq))

            fn = QFont("Microsoft YaHei UI")
            fn.setPixelSize(12)
            fm = QFontMetrics(fn)
            fr = QFont("Microsoft YaHei UI")
            fr.setPixelSize(10)
            done_total = 0
            full_days = 0
            for d in range(1, elapsed + 1):
                if all(done_on(hb["id"], date(today.year, today.month, d)) for hb in habits):
                    full_days += 1

            y0 = top + header_h
            for i, hb in enumerate(habits):
                by = y0 + i * row_h
                # 第一行：名称 + 完成天数 / 比例
                p.setFont(fn)
                p.setPen(pal["text"])
                name = fm.elidedText(hb["name"], Qt.ElideRight, 90)
                p.drawText(QRectF(0, by, 100, 22), Qt.AlignVCenter | Qt.AlignLeft, name)

                cnt = 0
                for d in range(1, days_in_month + 1):
                    if d <= elapsed and done_on(hb["id"], date(today.year, today.month, d)):
                        cnt += 1
                done_total += cnt
                pct = cnt / elapsed if elapsed else 0.0
                p.setFont(fr)
                p.setPen(pal["sub"])
                p.drawText(QRectF(0, by, w, 22), Qt.AlignVCenter | Qt.AlignRight,
                           f"{cnt}/{elapsed} 天 · {pct:.0%}")

                # 第二行：每日小方块
                sy = by + 24
                p.setPen(Qt.NoPen)
                for d in range(1, days_in_month + 1):
                    x = (d - 1) * (sq + gap)
                    if d > elapsed:
                        color = pal["future"]
                    elif done_on(hb["id"], date(today.year, today.month, d)):
                        color = pal["accent"]
                    else:
                        color = pal["track"]
                    p.setBrush(color)
                    p.drawRoundedRect(QRectF(x, sy, sq, sq), 2, 2)

            slots = n * elapsed
            rate = done_total / slots if slots else 0.0
            f3 = QFont("Microsoft YaHei UI")
            f3.setPixelSize(11)
            p.setFont(f3)
            p.setPen(pal["sub"])
            p.drawText(QRectF(0, h - footer_h, w, footer_h), Qt.AlignVCenter | Qt.AlignLeft,
                       f"本月完成 {done_total} 次 · 完成率 {rate:.0%}")
            p.drawText(QRectF(0, h - footer_h, w, footer_h), Qt.AlignVCenter | Qt.AlignRight,
                       f"全勤 {full_days} 天")


# --------------------------------------------------------------------------- #
# 开机自启
# --------------------------------------------------------------------------- #
def _startup_vbs_path():
    appdata = os.environ.get("APPDATA")
    if not appdata:
        return None
    return (Path(appdata) / "Microsoft" / "Windows" / "Start Menu" / "Programs"
            / "Startup" / "DesktopClockWidget.vbs")


def is_autostart_enabled() -> bool:
    p = _startup_vbs_path()
    return bool(p and p.exists())


def set_autostart(enabled: bool) -> bool:
    p = _startup_vbs_path()
    if p is None:
        return False
    try:
        if enabled:
            exe = Path(sys.executable)
            runner = exe.with_name("pythonw.exe")
            if not runner.exists():
                runner = exe
            script = Path(__file__).resolve()
            content = (
                'CreateObject("WScript.Shell").Run """' + str(runner) + '"" ""'
                + str(script) + '""", 0, False\r\n'
            )
            p.write_text(content, encoding="utf-16")
        else:
            if p.exists():
                p.unlink()
        return True
    except Exception:
        return False


# --------------------------------------------------------------------------- #
# 主窗口（贴纸）
# --------------------------------------------------------------------------- #
class StickerWindow(QWidget):
    def __init__(self, pack_override: str | None = None):
        super().__init__()
        self.settings = load_settings()
        stored_pack = self.settings.get("mascot_pack", "huici")
        # 命令行 --pack 优先于设置；仅当设置里的版本已不在磁盘上时自动落到可用版本
        self.pack = resolve_monk_pack(pack_override or stored_pack)
        if pack_override is None and stored_pack != self.pack:
            self.settings["mascot_pack"] = self.pack
        save_settings(self.settings)   # 顺带把旧版天气字段 / 旧形象字段清理规范化
        self._server = None
        self._instance_pack = self.pack
        self.store = HabitStore(HABITS_PATH)
        self.theme = self.settings.get("theme", "light")
        if self.theme not in PALETTES:
            self.theme = "light"
        self.pal = PALETTES[self.theme]
        self.display_mode = self.settings.get("display_mode", "full")
        if self.display_mode not in MODE_NAMES:
            self.display_mode = "full"

        self._drag_offset = None
        self._last_day = date.today()
        self.quotes = load_quotes()
        self.quote_offset = 0
        self._really_quit = False
        self.tray = None
        self._tray_menu = None
        self._tray_mode_acts: dict = {}
        self._editing = False
        self._draft: list[dict] = []
        self._last_toggle = None      # (habit_id, timestamp) 用于双击时撤销误打卡
        self._edit_rows_n = -1
        self.chips: list[HabitChip] = []
        self._mode_anim = None
        self._mode_anim_state = None
        self._mode_effects: dict = {}
        self._focus_solo = False
        self._card_alpha = 1.0   # 卡片底色 / 边框 / 阴影不透明度：完整、精简为 1，专注模式为 0

        self.setWindowTitle("桌面时钟挂件")
        self.setAttribute(Qt.WA_TranslucentBackground, True)
        self.setWindowFlags(self._flags(bool(self.settings.get("top", True))))
        self.setFixedWidth(WINDOW_W)

        self._build_ui()
        self._build_tray()
        self._apply_mode(self.display_mode)
        self._update_titles()
        self._apply_theme()
        self._rebuild_habits()
        self._refresh_chart()
        self._update_quote()

        try:
            op = float(self.settings.get("opacity", 1.0) or 1.0)
        except Exception:
            op = 1.0
        self.setWindowOpacity(max(0.3, min(1.0, op)))

        # 专注状态
        try:
            minutes = int(self.settings.get("focus_minutes", 25))
        except Exception:
            minutes = 25
        self.focus_total = minutes * 60
        self.focus_remaining = float(self.focus_total)
        self.focus_running = False
        self.focus_end = 0.0
        self.focus_done = False
        self._update_focus_ui()

        # 定时器
        self.timer = QTimer(self)
        self.timer.setInterval(250)
        self.timer.timeout.connect(self._tick)
        self.timer.start()

        self._tick()
        self._restore_position()

    # ---------------- 窗口标志 / 尺寸 / 位置 ----------------
    @staticmethod
    def _flags(top: bool):
        base = Qt.FramelessWindowHint | Qt.Tool
        return base | (Qt.WindowStaysOnTopHint if top else Qt.WindowStaysOnBottomHint)

    def _min_window_height(self) -> int:
        return MODE_FULL_MIN_H if self.display_mode == "full" else 0

    def _measure_window_height(self, clamp: bool = True) -> int:
        """窗口目标高度 = 根布局上下留白 + 当前各显示区块的自然高度。

        不直接读顶层布局 / QStackedWidget 的 sizeHint：隐藏页与异步 LayoutRequest
        会让刚切换模式时的高度读数滞后；按区块自然高度求和最稳定。
        """
        m = self.layout().contentsMargins()
        total = m.top() + m.bottom()
        for host in (self.top_host, self.focus_host, self.habits_host):
            if not host.isHidden():
                total += self._host_natural_height(host)
        total = int(round(total))
        if clamp:
            total = max(total, self._min_window_height())
        return total

    def _host_natural_height(self, host: QWidget) -> int:
        lay = host.layout()
        if lay is None:
            return 0
        lay.invalidate()
        lay.activate()
        w = max(120, WINDOW_W - 2 * (SHADOW + PAD))
        if lay.hasHeightForWidth():
            return int(round(lay.totalHeightForWidth(w)))
        return int(round(lay.sizeHint().height()))

    def _adjust_height(self):
        if self._mode_anim is not None:
            return
        try:
            self.resize(WINDOW_W, self._measure_window_height())
        except Exception:
            self.adjustSize()

    # ---------------- 显示模式：完整 / 精简 / 专注 ----------------
    def _arrange_focus(self, solo: bool):
        """专注模块排版。

        完整 / 精简：圆环在左，右侧为状态文字与开始/重置按钮（横排）。
        专注模式：只保留原本 84px 的圆环并水平居中，文字与按钮隐藏，窗口宽度不变。
        """
        g = self.focus_grid
        for w in (self.ring, self.lbl_focus, self.focus_buttons):
            g.removeWidget(w)
        for c in range(2):
            g.setColumnStretch(c, 0)
        for r in range(2):
            g.setRowStretch(r, 0)
        self.lbl_focus.setVisible(not solo)
        self.focus_buttons.setVisible(not solo)
        if solo:
            g.setContentsMargins(0, 0, 0, 0)
            g.setHorizontalSpacing(0)
            g.setVerticalSpacing(0)
            g.addWidget(self.ring, 0, 0, Qt.AlignCenter)
            g.setColumnStretch(0, 1)
        else:
            g.setContentsMargins(0, 0, 0, 12)
            g.setHorizontalSpacing(12)
            g.setVerticalSpacing(8)
            g.addWidget(self.ring, 0, 0, 2, 1, Qt.AlignLeft | Qt.AlignVCenter)
            g.addWidget(self.lbl_focus, 0, 1, Qt.AlignLeft | Qt.AlignBottom)
            g.addWidget(self.focus_buttons, 1, 1, Qt.AlignLeft | Qt.AlignTop)
            g.setColumnStretch(1, 1)
            g.setRowStretch(0, 1)
            g.setRowStretch(1, 1)
            self._focus_buttons_layout.setSpacing(8)
        self._focus_solo = solo
        g.invalidate()

    def _apply_mode(self, mode: str):
        if mode not in MODE_NAMES:
            mode = "full"
        self.top_host.setVisible(mode != "focus")
        self.focus_host.setVisible(True)
        self.habits_host.setVisible(mode == "full")
        self._arrange_focus(mode == "focus")
        self._card_alpha = 0.0 if mode == "focus" else 1.0
        self.update()
        for w in (self.top_host, self.focus_host, self.habits_host):
            w.setMaximumHeight(MAX_WIDGET_H)
            if w.graphicsEffect() is not None:
                w.setGraphicsEffect(None)
        self._mode_effects.clear()

    def _clamped_position(self, x: int, y: int, h: int):
        scr = (QApplication.screenAt(QPoint(x + 60, y + 30))
               or QApplication.screenAt(QPoint(x + 60, y + max(1, h) - 30))
               or QApplication.primaryScreen())
        if scr is None:
            return x, y
        g = scr.availableGeometry()
        x = max(g.left(), min(x, g.right() - WINDOW_W + 1))
        y = max(g.top(), min(y, g.bottom() - max(1, h) + 1))
        return int(x), int(y)

    def _clamp_window_position(self):
        x, y = self._clamped_position(self.x(), self.y(), self.height())
        if (x, y) != (self.x(), self.y()):
            self.move(x, y)

    def _discard_edit_for_mode(self):
        """切换模式时若正在编辑事项，静默放弃草稿并回到事项列表（不写盘）。"""
        if not self._editing:
            return
        self._editing = False
        self._edit_rows_n = -1
        self.edit_list.set_items([])
        self.edit_box.hide()
        self.normal_box.show()

    def _sync_mode_checks(self):
        for key, act in self._tray_mode_acts.items():
            act.setChecked(key == self.display_mode)

    def set_display_mode(self, mode: str, animate: bool = True, persist: bool = True):
        if mode not in MODE_NAMES or mode == self.display_mode:
            return
        if self._mode_anim is not None:
            self._finish_mode_animation()
        if self._editing:
            self._discard_edit_for_mode()
        if self.stack.currentIndex() != 0:
            self.show_main()
        old = self.display_mode
        self.display_mode = mode
        if persist:
            self.settings["display_mode"] = mode
            save_settings(self.settings)
        self._sync_mode_checks()
        if animate and self.isVisible():
            self._start_mode_animation(old, mode)
        else:
            self._apply_mode(mode)
            self._adjust_height()
            self._clamp_window_position()
            self._save_position()
            QTimer.singleShot(0, self._deferred_mode_fit)
            QTimer.singleShot(60, self._deferred_mode_fit)

    def _deferred_mode_fit(self):
        """显隐切换后 Qt 的 LayoutRequest 是异步的，下一拍再按真实最小尺寸校正一次。"""
        if self._mode_anim is not None:
            return
        self._adjust_height()
        x, y = self._clamped_position(self.x(), self.y(), self.height())
        if (x, y) != (self.x(), self.y()):
            self.move(x, y)
            self._save_position()

    def _start_mode_animation(self, old_mode: str, new_mode: str):
        hosts = (self.top_host, self.focus_host, self.habits_host)
        start_h = {w: (max(0, w.height()) if w.isVisible() else 0) for w in hosts}
        start_x, start_y = self.x(), self.y()
        start_card = self._card_alpha
        target_card = 0.0 if new_mode == "focus" else 1.0
        old_solo = self._focus_solo
        new_solo = new_mode == "focus"
        focus_changes = old_solo != new_solo

        # 先按目标模式排好，量出各区块自然高度与窗口目标高度
        self._apply_mode(new_mode)
        for w in hosts:
            w.setMaximumHeight(MAX_WIDGET_H)
        self.main_layout.invalidate()
        target_h = {w: (self._host_natural_height(w) if w.isVisible() else 0) for w in hosts}
        target_total = self._measure_window_height(clamp=False)
        tx, ty = self._clamped_position(start_x, start_y, target_total)

        # 回到起始排版，准备逐帧过渡
        self._arrange_focus(old_solo)
        self._card_alpha = start_card
        self.update()
        for w in hosts:
            w.setMaximumHeight(int(start_h[w]))
            w.setVisible(start_h[w] > 0 or target_h[w] > 0)

        self._mode_effects = {}
        for w in hosts:
            sh, th = start_h[w], target_h[w]
            if sh <= 0 and th <= 0:
                continue
            if sh > 0 and th > 0 and w is not self.focus_host:
                continue
            if sh > 0 and th > 0 and w is self.focus_host and not focus_changes:
                continue
            eff = QGraphicsOpacityEffect(w)
            eff.setOpacity(1.0)
            w.setGraphicsEffect(eff)
            self._mode_effects[w] = eff
        for w in hosts:
            if w in self._mode_effects:
                continue
            if w.graphicsEffect() is not None:
                w.setGraphicsEffect(None)

        anim = QVariantAnimation(self)
        anim.setDuration(260)
        anim.setStartValue(0.0)
        anim.setEndValue(1.0)
        anim.setEasingCurve(QEasingCurve.InOutCubic)
        anim.valueChanged.connect(lambda v: self._on_mode_animation(v))
        anim.finished.connect(self._finish_mode_animation)
        self._mode_anim = anim
        self._mode_anim_state = {
            "hosts": hosts, "start": start_h, "target": target_h,
            "start_x": start_x, "start_y": start_y, "target_x": tx, "target_y": ty,
            "start_card": start_card, "target_card": target_card,
            "focus_changes": focus_changes, "swapped": not focus_changes,
            "new_mode": new_mode,
        }
        anim.start()

    def _on_mode_animation(self, v):
        st = self._mode_anim_state
        if st is None:
            return
        p = max(0.0, min(1.0, float(v)))
        if not st["swapped"] and p >= 0.3:
            st["swapped"] = True
            self._arrange_focus(st["new_mode"] == "focus")
        for w in st["hosts"]:
            sh, th = st["start"][w], st["target"][w]
            w.setMaximumHeight(int(round(sh + (th - sh) * p)))
        self._card_alpha = st["start_card"] + (st["target_card"] - st["start_card"]) * p
        self.update()
        for w, eff in self._mode_effects.items():
            sh, th = st["start"][w], st["target"][w]
            if w is self.focus_host and st["focus_changes"]:
                if p < 0.3:
                    eff.setOpacity(max(0.0, 1.0 - 0.92 * (p / 0.3)))
                else:
                    eff.setOpacity(min(1.0, 0.08 + 0.92 * ((p - 0.3) / 0.7)))
            elif sh <= 0:
                eff.setOpacity(p)
            else:
                eff.setOpacity(max(0.0, 1.0 - p))
        h = self.layout().contentsMargins().top() + self.layout().contentsMargins().bottom()
        for w in st["hosts"]:
            if not w.isHidden():
                h += max(0, w.maximumHeight())
        x = st["start_x"] + (st["target_x"] - st["start_x"]) * p
        y = st["start_y"] + (st["target_y"] - st["start_y"]) * p
        self.setGeometry(int(round(x)), int(round(y)), WINDOW_W, max(120, int(round(h))))

    def _finish_mode_animation(self):
        st = self._mode_anim_state
        anim = self._mode_anim
        self._mode_anim = None
        self._mode_anim_state = None
        if anim is not None:
            try:
                anim.stop()
            except Exception:
                pass
            anim.deleteLater()
        for w in list(self._mode_effects):
            try:
                w.setGraphicsEffect(None)
            except Exception:
                pass
        self._mode_effects.clear()
        mode = st["new_mode"] if st is not None else self.display_mode
        self._apply_mode(mode)
        self._adjust_height()
        x, y = self._clamped_position(self.x(), self.y(), self.height())
        if (x, y) != (self.x(), self.y()):
            self.move(x, y)
        self._save_position()
        QTimer.singleShot(0, self._deferred_mode_fit)
        QTimer.singleShot(60, self._deferred_mode_fit)

    def _on_any_screen(self, x: int, y: int) -> bool:
        pt = QPoint(x + 60, y + 60)
        for s in QApplication.screens():
            if s.availableGeometry().contains(pt):
                return True
        return False

    def _restore_position(self):
        self._adjust_height()
        screen = QApplication.primaryScreen()
        x, y = self.settings.get("x"), self.settings.get("y")
        if x is not None and y is not None and self._on_any_screen(int(x), int(y)):
            self.move(int(x), int(y))
        elif screen is not None:
            geo = screen.availableGeometry()
            self.move(geo.right() - self.width() - 36, geo.top() + 48)

    def _save_position(self):
        self.settings["x"] = self.x()
        self.settings["y"] = self.y()
        save_settings(self.settings)

    def _update_titles(self):
        label = monk_pack_label(self.pack)
        self.setWindowTitle(f"桌面时钟挂件 · {label}")
        if self.tray is not None:
            self.tray.setToolTip(f"桌面时钟挂件 · {label}")

    # ---------------- 界面搭建 ----------------
    def _build_ui(self):
        root = QVBoxLayout(self)
        root.setContentsMargins(SHADOW + PAD, SHADOW + 16, SHADOW + PAD, SHADOW + 14)
        root.setSpacing(0)

        self.stack = PageStack(self)
        root.addWidget(self.stack)

        # ===== 主页面 =====
        main = QWidget(self.stack)
        ml = QVBoxLayout(main)
        ml.setContentsMargins(0, 0, 0, 0)
        ml.setSpacing(0)
        self.main_layout = ml

        # ===== 顶部（top_host）：左列（时间 / 日期 / 每日一句） + 右列（慧慈形象区） =====
        self.top_host = QWidget(main)
        self.top_host.setAttribute(Qt.WA_TranslucentBackground, True)
        tl = QVBoxLayout(self.top_host)
        tl.setContentsMargins(0, 0, 0, 8)
        tl.setSpacing(0)

        top = QHBoxLayout()
        top.setContentsMargins(0, 0, 0, 0)
        top.setSpacing(2)

        left_host = QWidget(self.top_host)
        left_host.setFixedWidth(160)
        ll = QVBoxLayout(left_host)
        ll.setContentsMargins(0, 0, 0, 0)
        ll.setSpacing(0)

        # 时间
        row = QHBoxLayout()
        row.setContentsMargins(0, 0, 0, 0)
        row.setSpacing(3)
        self.lbl_time = QLabel("00:00")
        self.lbl_time.setObjectName("clock")
        self.lbl_secs = QLabel("00")
        self.lbl_secs.setObjectName("secs")
        row.addWidget(self.lbl_time, 0, Qt.AlignBottom)
        row.addWidget(self.lbl_secs, 0, Qt.AlignBottom)
        row.addStretch(1)
        ll.addLayout(row)

        self.lbl_date = QLabel("")
        self.lbl_date.setObjectName("date")
        ll.addWidget(self.lbl_date)
        ll.addSpacing(6)

        # 每日一句（经文 / 禅宗语录）：单击换下一句，按住仍可拖动窗口
        self.lbl_quote = ClickableLabel("")
        self.lbl_quote.setObjectName("quote")
        self.lbl_quote.setWordWrap(True)
        self.lbl_quote.setAlignment(Qt.AlignLeft | Qt.AlignTop)
        self.lbl_quote.clicked.connect(self.next_quote)
        ll.addWidget(self.lbl_quote)
        self.lbl_quotesrc = ClickableLabel("")
        self.lbl_quotesrc.setObjectName("quotesrc")
        self.lbl_quotesrc.setAlignment(Qt.AlignRight)
        self.lbl_quotesrc.clicked.connect(self.next_quote)
        ll.addWidget(self.lbl_quotesrc)
        ll.addStretch(1)
        top.addWidget(left_host, 0, Qt.AlignTop)

        # 右上角：慧慈的小天地（做动作 / 切换禅字）
        self.mascot = MascotWidget(self.pal, self.settings.get("mascot", "monk"), self.pack)
        self.mascot.toggle_mode.connect(self._toggle_mascot)
        self.mascot.setMinimumHeight(158)
        self.mascot.setMinimumWidth(132)
        top.addWidget(self.mascot, 1)
        tl.addLayout(top)
        ml.addWidget(self.top_host)

        # ===== 专注区（focus_host）：完整/精简时横排，专注模式时居中放大竖排 =====
        self.focus_host = QWidget(main)
        self.focus_host.setAttribute(Qt.WA_TranslucentBackground, True)
        self.focus_grid = QGridLayout(self.focus_host)
        self.focus_grid.setContentsMargins(0, 0, 0, 12)
        self.focus_grid.setHorizontalSpacing(12)
        self.focus_grid.setVerticalSpacing(8)

        self.ring = FocusRing(self.pal)
        self.ring.clicked.connect(self.toggle_focus)
        self.lbl_focus = QLabel("专注 25 分钟")
        self.lbl_focus.setObjectName("fstatus")
        self.btn_focus = QPushButton("开始")
        self.btn_focus.setObjectName("primary")
        self.btn_focus.setCursor(Qt.PointingHandCursor)
        self.btn_focus.clicked.connect(self.toggle_focus)
        self.btn_reset = QPushButton("重置")
        self.btn_reset.setObjectName("ghost")
        self.btn_reset.setCursor(Qt.PointingHandCursor)
        self.btn_reset.clicked.connect(self.reset_focus)
        self.focus_buttons = QWidget(self.focus_host)
        brow = QHBoxLayout(self.focus_buttons)
        brow.setContentsMargins(0, 0, 0, 0)
        brow.setSpacing(8)
        brow.addWidget(self.btn_focus)
        brow.addWidget(self.btn_reset)
        brow.addStretch(1)
        self._focus_buttons_layout = brow
        self._arrange_focus(False)
        ml.addWidget(self.focus_host)

        # ===== 下半区（habits_host）：分隔线 + 今日事项 / 编辑事项 =====
        self.habits_host = QWidget(main)
        self.habits_host.setAttribute(Qt.WA_TranslucentBackground, True)
        hl = QVBoxLayout(self.habits_host)
        hl.setContentsMargins(0, 0, 0, 0)
        hl.setSpacing(0)

        self.sep = HairLine(self.pal)
        hl.addWidget(self.sep)
        hl.addSpacing(10)

        # ===== 下半区：今日事项（normal_box） / 编辑事项（edit_box）二选一显示 =====
        self.normal_box = QWidget(self.habits_host)
        nl = QVBoxLayout(self.normal_box)
        nl.setContentsMargins(0, 0, 0, 0)
        nl.setSpacing(0)

        # 事项标题
        head = QHBoxLayout()
        head.setContentsMargins(0, 0, 0, 0)
        head.setSpacing(6)
        lbl_sec = QLabel("今日事项")
        lbl_sec.setObjectName("section")
        head.addWidget(lbl_sec)
        self.lbl_count = QLabel("0/0")
        self.lbl_count.setObjectName("count")
        head.addWidget(self.lbl_count)
        head.addStretch(1)
        self.btn_stats = QPushButton("统计 ›")
        self.btn_stats.setObjectName("link")
        self.btn_stats.setCursor(Qt.PointingHandCursor)
        self.btn_stats.clicked.connect(self.show_stats)
        head.addWidget(self.btn_stats)
        nl.addLayout(head)
        nl.addSpacing(8)

        # 事项格子（两列网格，窗口高度随事项数量增长，不再滚动截断）
        self.grid_host = QWidget(self.normal_box)
        self.grid_host.setAttribute(Qt.WA_TranslucentBackground, True)
        self.grid = QGridLayout(self.grid_host)
        self.grid.setContentsMargins(0, 0, 0, 0)
        self.grid.setHorizontalSpacing(7)
        self.grid.setVerticalSpacing(7)
        self.grid.setAlignment(Qt.AlignTop | Qt.AlignLeft)
        nl.addWidget(self.grid_host)
        nl.addSpacing(8)

        addrow = QHBoxLayout()
        addrow.setContentsMargins(0, 0, 0, 0)
        self.btn_add = QPushButton("编辑事项")
        self.btn_add.setObjectName("link")
        self.btn_add.setCursor(Qt.PointingHandCursor)
        self.btn_add.setToolTip("改名 · 拖动排序 · 删除 · 最多 12 项")
        self.btn_add.clicked.connect(lambda: self.open_edit())
        addrow.addWidget(self.btn_add)
        addrow.addStretch(1)
        nl.addLayout(addrow)
        nl.addStretch(1)
        hl.addWidget(self.normal_box)

        # 编辑事项（草稿式：完成写入，取消还原；无任何系统弹窗）
        self.edit_box = QWidget(self.habits_host)
        el = QVBoxLayout(self.edit_box)
        el.setContentsMargins(0, 0, 0, 0)
        el.setSpacing(0)

        ehead = QHBoxLayout()
        ehead.setContentsMargins(0, 0, 0, 0)
        ehead.setSpacing(6)
        lbl_edit = QLabel("编辑事项")
        lbl_edit.setObjectName("section")
        ehead.addWidget(lbl_edit)
        self.lbl_edit_count = QLabel(f"0/{MAX_HABITS}")
        self.lbl_edit_count.setObjectName("count")
        ehead.addWidget(self.lbl_edit_count)
        ehead.addStretch(1)
        self.btn_done = QPushButton("完成 ✓")
        self.btn_done.setObjectName("link")
        self.btn_done.setCursor(Qt.PointingHandCursor)
        self.btn_done.clicked.connect(self.finish_edit)
        ehead.addWidget(self.btn_done)
        el.addLayout(ehead)
        el.addSpacing(8)

        self.edit_list = HabitEditList(self.pal, on_changed=self._on_draft_changed)
        el.addWidget(self.edit_list)
        el.addSpacing(8)

        erow = QHBoxLayout()
        erow.setContentsMargins(0, 0, 0, 0)
        erow.setSpacing(8)
        self.btn_draft_add = QPushButton("＋ 添加事项")
        self.btn_draft_add.setObjectName("link")
        self.btn_draft_add.setCursor(Qt.PointingHandCursor)
        self.btn_draft_add.clicked.connect(self.add_draft_habit)
        erow.addWidget(self.btn_draft_add)
        self.lbl_edit_hint = QLabel("拖动 ⠿ 排序 · 最多 12 项")
        self.lbl_edit_hint.setObjectName("hint")
        erow.addWidget(self.lbl_edit_hint)
        erow.addStretch(1)
        self.btn_cancel = QPushButton("取消")
        self.btn_cancel.setObjectName("linkmuted")
        self.btn_cancel.setCursor(Qt.PointingHandCursor)
        self.btn_cancel.clicked.connect(self.cancel_edit)
        erow.addWidget(self.btn_cancel)
        el.addLayout(erow)
        el.addStretch(1)
        hl.addWidget(self.edit_box)
        self.edit_box.hide()

        ml.addWidget(self.habits_host)
        ml.addStretch(1)
        self.stack.addWidget(main)
        self.page_main = main

        # ===== 统计页面 =====
        stats = QWidget(self.stack)
        sl = QVBoxLayout(stats)
        sl.setContentsMargins(0, 0, 0, 0)
        sl.setSpacing(6)
        srow = QHBoxLayout()
        srow.setContentsMargins(0, 0, 0, 0)
        srow.setSpacing(6)
        self.btn_back = QPushButton("‹ 返回")
        self.btn_back.setObjectName("link")
        self.btn_back.setCursor(Qt.PointingHandCursor)
        self.btn_back.clicked.connect(self.show_main)
        srow.addWidget(self.btn_back)
        srow.addStretch(1)
        self.tab_week = QPushButton("本周")
        self.tab_week.setObjectName("tab")
        self.tab_week.setCheckable(True)
        self.tab_week.setChecked(True)
        self.tab_week.setCursor(Qt.PointingHandCursor)
        self.tab_week.clicked.connect(lambda: self._switch_stats("week"))
        self.tab_month = QPushButton("本月")
        self.tab_month.setObjectName("tab")
        self.tab_month.setCheckable(True)
        self.tab_month.setCursor(Qt.PointingHandCursor)
        self.tab_month.clicked.connect(lambda: self._switch_stats("month"))
        srow.addWidget(self.tab_week)
        srow.addWidget(self.tab_month)
        sl.addLayout(srow)

        self.chart = StatsChart(self.pal)
        self.chart.setMinimumHeight(310)
        sl.addWidget(self.chart, 1)
        self.stack.addWidget(stats)
        self.page_stats = stats

    def _build_tray(self):
        self._tray_icon = self._make_icon()
        self.setWindowIcon(self._tray_icon)
        if not QSystemTrayIcon.isSystemTrayAvailable():
            return
        tray = QSystemTrayIcon(self._tray_icon, self)
        tray.setToolTip(f"桌面时钟挂件 · {monk_pack_label(self.pack)}")
        menu = QMenu()
        style_menu(menu, self.pal)
        act_show = menu.addAction("显示 / 隐藏")
        act_show.triggered.connect(self.toggle_visible)
        sub = menu.addMenu("模式")
        self._tray_mode_acts = {}
        for key, label in DISPLAY_MODES:
            act = sub.addAction(label)
            act.setCheckable(True)
            act.setChecked(key == self.display_mode)
            act.triggered.connect(lambda checked=False, k=key: self.set_display_mode(k))
            self._tray_mode_acts[key] = act
        menu.addSeparator()
        act_quit = menu.addAction("退出")
        act_quit.triggered.connect(self.quit_app)
        tray.setContextMenu(menu)
        tray.activated.connect(self._on_tray_activated)
        tray.show()
        self.tray = tray
        self._tray_menu = menu

    @staticmethod
    def _make_icon() -> QIcon:
        pm = QPixmap(64, 64)
        pm.fill(Qt.transparent)
        p = QPainter(pm)
        p.setRenderHint(QPainter.Antialiasing)
        p.setPen(Qt.NoPen)
        p.setBrush(QColor("#2A9D8F"))
        p.drawRoundedRect(4, 4, 56, 56, 16, 16)
        pen = QPen(QColor("#FFFFFF"))
        pen.setWidthF(4)
        pen.setCapStyle(Qt.RoundCap)
        p.setPen(pen)
        p.setBrush(Qt.NoBrush)
        p.drawEllipse(QRectF(14, 14, 36, 36))
        p.drawLine(QPointF(32, 32), QPointF(32, 22))
        p.drawLine(QPointF(32, 32), QPointF(39, 36))
        p.end()
        return QIcon(pm)

    # ---------------- 主题 ----------------
    def _apply_theme(self):
        pal = PALETTES[self.theme]
        self.pal = pal
        self.setStyleSheet(build_qss(pal))
        self.ring.set_pal(pal)
        self.chart.set_pal(pal)
        self.sep.set_pal(pal)
        self.mascot.set_pal(pal)
        for chip in self.chips:
            chip.set_pal(pal)
        self.edit_list.set_pal(pal)
        if self._tray_menu is not None:
            style_menu(self._tray_menu, pal)
        self.update()

    def set_theme(self, theme: str):
        if theme not in PALETTES:
            return
        self.theme = theme
        self.settings["theme"] = theme
        save_settings(self.settings)
        self._apply_theme()

    # ---------------- 事项 ----------------
    def _rebuild_habits(self):
        while self.grid.count():
            item = self.grid.takeAt(0)
            w = item.widget()
            if w is not None:
                w.deleteLater()
        self.chips = []
        done = self.store.done_today()
        for i, h in enumerate(self.store.habits):
            chip = HabitChip(h["id"], h["name"], h["id"] in done, self.pal,
                             self.toggle_habit, self.edit_habit)
            self.grid.addWidget(chip, i // 2, i % 2)
            self.chips.append(chip)
        self._update_count()
        self._adjust_height()

    def _update_count(self):
        done = self.store.done_today()
        total = len(self.store.habits)
        n = sum(1 for h in self.store.habits if h["id"] in done)
        self.lbl_count.setText(f"{n}/{total}")

    def toggle_habit(self, hid: str):
        now = self.store.toggle(hid)
        self._last_toggle = (hid, time.time())
        for chip in self.chips:
            if chip.habit_id == hid:
                chip.set_checked(now)
                break
        self._update_count()
        self._refresh_chart()
        if now:
            h = next((x for x in self.store.habits if x["id"] == hid), None)
            self.mascot.play(self._pose_for_habit(h), as_action=True)

    @staticmethod
    def _pose_for_habit(h) -> str:
        if not h:
            return "happy"
        pose = HABIT_POSE_BY_ID.get(h.get("id", ""))
        if pose:
            return pose
        name = h.get("name", "")
        if name in HABIT_POSE_BY_NAME:
            return HABIT_POSE_BY_NAME[name]
        for key, val in HABIT_KEYWORD_POSES:
            if key in name:
                return val
        return "happy"

    # ---------------- 编辑事项（页面内草稿，完成才写入） ----------------
    def edit_habit(self, hid: str):
        """双击主页面事项：先撤销双击第一下误触发的打卡，再进入编辑页并聚焦该行。"""
        last = self._last_toggle
        if last and last[0] == hid and time.time() - last[1] < 0.5:
            if hid in self.store.records.get(date.today().isoformat(), set()):
                self.store.toggle(hid)
            for chip in self.chips:
                if chip.habit_id == hid:
                    chip.set_checked(hid in self.store.done_today())
                    break
            self._update_count()
            self._refresh_chart()
        self.open_edit(hid)

    def open_edit(self, focus_hid: str | None = None):
        if self._editing or self.display_mode != "full":
            return
        self._editing = True
        self._draft = [{"id": h["id"], "name": h["name"]} for h in self.store.habits]
        self.edit_list.set_items(self._draft)
        self._edit_rows_n = len(self.edit_list.rows)
        self._on_draft_changed()
        self.normal_box.hide()
        self.edit_box.show()
        self._adjust_height()
        if focus_hid:
            for r in self.edit_list.rows:
                if r.habit_id == focus_hid:
                    QTimer.singleShot(0, r.focus_edit)
                    break

    def _on_draft_changed(self, *_):
        n = len(self.edit_list.rows)
        full = n >= MAX_HABITS
        self.lbl_edit_count.setText(f"{n}/{MAX_HABITS}")
        self.btn_draft_add.setEnabled(not full)
        self.btn_draft_add.setText(f"已达 {MAX_HABITS} 项上限" if full else "＋ 添加事项")
        if full:
            self._set_edit_hint(f"最多 {MAX_HABITS} 项，删一项后可再添加")
        else:
            self._set_edit_hint(f"拖动 ⠿ 排序 · 最多 {MAX_HABITS} 项")
        if n != self._edit_rows_n:
            self._edit_rows_n = n
            self._adjust_height()

    def _set_edit_hint(self, text: str, error: bool = False):
        self.lbl_edit_hint.setText(text)
        self.lbl_edit_hint.setStyleSheet("color: #D07A6F;" if error else "")

    def add_draft_habit(self):
        if len(self.edit_list.rows) >= MAX_HABITS:
            return
        self.edit_list.add_row("h_" + uuid.uuid4().hex[:8], "")

    def finish_edit(self):
        items = self.edit_list.items()
        seen: set[str] = set()
        for row, it in zip(self.edit_list.rows, items):
            name = it["name"]
            if not name:
                self._set_edit_hint("事项名称不能为空", error=True)
                row.focus_edit()
                return
            if name in seen:
                self._set_edit_hint(f"「{name}」重复了，换一个名称吧", error=True)
                row.focus_edit()
                return
            seen.add(name)
        self.store.apply_edit(items)
        self._close_edit()

    def cancel_edit(self):
        if not self._editing:
            return
        self._close_edit()

    def _close_edit(self):
        self._editing = False
        self._edit_rows_n = -1
        self.edit_list.set_items([])
        self.edit_box.hide()
        self.normal_box.show()
        self._rebuild_habits()
        self._refresh_chart()
        self._adjust_height()

    def _refresh_chart(self):
        self.chart.set_data(self.store.habits, self.store.records)

    def show_stats(self):
        if self.display_mode != "full":
            return
        self._refresh_chart()
        self.stack.setCurrentIndex(1)

    def show_main(self):
        self.stack.setCurrentIndex(0)

    def _switch_stats(self, mode: str):
        self.chart.set_mode(mode)
        self.tab_week.setChecked(mode == "week")
        self.tab_month.setChecked(mode == "month")

    # ---------------- 专注 ----------------
    def _update_focus_ui(self):
        total = self.focus_total
        rem = max(0.0, self.focus_remaining)
        frac = 1.0 - rem / total if total else 0.0
        secs = 0 if self.focus_done else int(math.ceil(rem))
        mm, ss = divmod(max(0, secs), 60)
        self.ring.set_state(frac, f"{mm:02d}:{ss:02d}", self.focus_running)
        if self.focus_done:
            self.lbl_focus.setText("专注完成 ✓")
            self.btn_focus.setText("再来一次")
        elif self.focus_running:
            self.lbl_focus.setText("专注中…")
            self.btn_focus.setText("暂停")
        elif self.focus_remaining < total:
            self.lbl_focus.setText("已暂停")
            self.btn_focus.setText("继续")
        else:
            self.lbl_focus.setText(f"专注 {total // 60} 分钟")
            self.btn_focus.setText("开始")

    def toggle_focus(self):
        if self.focus_done:
            self.focus_done = False
            self.focus_remaining = float(self.focus_total)
        if self.focus_running:
            self.focus_remaining = max(0.0, self.focus_end - time.time())
            self.focus_running = False
        else:
            if self.focus_remaining <= 0:
                self.focus_remaining = float(self.focus_total)
            self.focus_end = time.time() + self.focus_remaining
            self.focus_running = True
        self._update_focus_ui()
        self._sync_mascot()

    def reset_focus(self):
        self.focus_running = False
        self.focus_done = False
        self.focus_remaining = float(self.focus_total)
        self._update_focus_ui()
        self._sync_mascot()

    def set_focus_minutes(self, minutes: int):
        self.settings["focus_minutes"] = minutes
        save_settings(self.settings)
        self.focus_total = minutes * 60
        self.reset_focus()

    def _sync_mascot(self):
        self.mascot.set_base_pose("meditate" if self.focus_running else "idle")

    def _on_focus_finished(self):
        self._update_focus_ui()
        self._sync_mascot()
        self.mascot.play("stretch", 3.0)
        self.play_chime()

    def play_chime(self, force: bool = False):
        """播放引磬提示音；force=True 时忽略静音设置（菜单选「引磬」即时试听用）。"""
        if force or bool(self.settings.get("sound", True)):
            play_chime_file()

    # ---------------- 每日一句 ----------------
    def _update_quote(self):
        tip = "点一下：换下一句 · 每日零点自动更换"
        if not self.quotes:
            self.lbl_quote.setText("")
            self.lbl_quotesrc.setText("")
            self._adjust_height()
            QTimer.singleShot(0, self._adjust_height)
            return
        idx = (date.today().toordinal() + self.quote_offset) % len(self.quotes)
        q = self.quotes[idx]
        self.lbl_quote.setText(format_quote_text(q.get("text", "")))
        src = q.get("source", "")
        self.lbl_quotesrc.setText(f"——{src}" if src else "")
        self.lbl_quote.setToolTip(tip)
        self.lbl_quotesrc.setToolTip(tip)
        self._adjust_height()   # 偈颂体行数 / 散文换行会变，窗口高度跟着适配
        # 换句当下 QLabel 的 LayoutRequest 是异步的，下一拍再量一次确保高度跟上
        QTimer.singleShot(0, self._adjust_height)

    def next_quote(self):
        self.quote_offset += 1
        self._update_quote()

    # ---------------- 外观选项 ----------------
    def set_mascot(self, mode: str):
        if mode not in ("monk", "zen"):
            return
        self.settings["mascot"] = mode
        save_settings(self.settings)
        self.mascot.set_mode(mode)

    def _toggle_mascot(self):
        """双击慧慈区域：慧慈动图 ⇄ 禅字（持久化到设置，与右键菜单等效）。"""
        self.set_mascot("zen" if self.mascot.mode == "monk" else "monk")

    def set_mascot_pack(self, pack: str, persist: bool = True, rebind: bool = True) -> bool:
        """切换形象版本（保留兼容接口），立即生效；persist=False 仅本次运行生效。"""
        if pack not in MONK_PACKS or not monk_pack_available(pack):
            return False
        changed = pack != self.pack
        self.pack = pack
        if persist:
            self.settings["mascot_pack"] = pack
            save_settings(self.settings)
        if changed:
            self.mascot.set_pack(pack)
            self._update_titles()
        if rebind and self._instance_pack != pack:
            self._rebind_instance(pack)
        return True

    def _rebind_instance(self, pack: str):
        """把本窗口的单实例通道换到另一版本；若另一版本已有窗口在跑，则维持原通道。"""
        if pack == self._instance_pack:
            return
        probe = QLocalSocket()
        probe.connectToServer(instance_key(pack))
        if probe.waitForConnected(150):
            probe.disconnectFromServer()
            return
        old_pack = self._instance_pack
        if self._server is not None:
            self._server.close()
            QLocalServer.removeServer(instance_key(old_pack))
            self._server = None
        srv = _listen_instance(self, pack)
        if srv is not None:
            self._server = srv
            self._instance_pack = pack
        else:
            srv = _listen_instance(self, old_pack)
            if srv is not None:
                self._server = srv

    def set_sound(self, on: bool):
        self.settings["sound"] = bool(on)
        save_settings(self.settings)

    def _choose_sound(self, on: bool):
        """菜单选择提示音：选「引磬」立即响一声作为试听，选「静音」不响。"""
        self.set_sound(on)
        if on:
            self.play_chime(force=True)

    # ---------------- 主循环 ----------------
    def _tick(self):
        now = datetime.now()
        self.lbl_time.setText(now.strftime("%H:%M"))
        self.lbl_secs.setText(now.strftime("%S"))
        wd = "一二三四五六日"[now.weekday()]
        self.lbl_date.setText(f"{now.month}月{now.day}日 · 星期{wd}")

        today = now.date()
        if today != self._last_day:
            self._last_day = today
            self._rebuild_habits()
            self._refresh_chart()
            self._update_quote()

        if self.focus_running:
            rem = self.focus_end - time.time()
            if rem <= 0:
                self.focus_running = False
                self.focus_done = True
                self.focus_remaining = 0.0
                self._on_focus_finished()
            else:
                self.focus_remaining = rem
                self._update_focus_ui()

    # ---------------- 外观：透明度 / 置顶 / 主题 ----------------
    def set_opacity(self, v: float):
        v = max(0.3, min(1.0, round(float(v), 2)))
        self.settings["opacity"] = v
        save_settings(self.settings)
        self.setWindowOpacity(v)

    def set_always_top(self, on: bool):
        self.settings["top"] = bool(on)
        save_settings(self.settings)
        pos = self.pos()
        self.setWindowFlags(self._flags(bool(on)))
        self.show()
        self.move(pos)
        try:
            self.setWindowOpacity(float(self.settings.get("opacity", 1.0)))
        except Exception:
            pass

    # ---------------- 交互 ----------------
    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self._drag_offset = e.globalPosition().toPoint() - self.frameGeometry().topLeft()
            e.accept()

    def mouseMoveEvent(self, e):
        if self._drag_offset is not None and (e.buttons() & Qt.LeftButton):
            self.move(e.globalPosition().toPoint() - self._drag_offset)
            e.accept()

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.LeftButton and self._drag_offset is not None:
            self._drag_offset = None
            self._save_position()

    def wheelEvent(self, e):
        if e.modifiers() & Qt.ControlModifier:
            step = 0.05 if e.angleDelta().y() > 0 else -0.05
            try:
                cur = float(self.settings.get("opacity", 1.0))
            except Exception:
                cur = 1.0
            self.set_opacity(cur + step)
            e.accept()
        else:
            super().wheelEvent(e)

    def contextMenuEvent(self, e):
        self._show_menu(e.globalPos())

    def _show_menu(self, global_pos):
        menu = self._build_menu()
        menu.exec(global_pos)

    def _build_menu(self) -> QMenu:
        pal = self.pal
        menu = QMenu(self)
        style_menu(menu, pal)

        sub = menu.addMenu("模式")
        for key, label in DISPLAY_MODES:
            act = sub.addAction(label)
            act.setCheckable(True)
            act.setChecked(self.display_mode == key)
            act.triggered.connect(lambda checked=False, k=key: self.set_display_mode(k))

        sub = menu.addMenu("透明度")
        try:
            cur_op = float(self.settings.get("opacity", 1.0))
        except Exception:
            cur_op = 1.0
        for pct in (100, 90, 80, 70, 60, 50, 40, 30):
            act = sub.addAction(f"{pct}%")
            act.setCheckable(True)
            act.setChecked(abs(cur_op - pct / 100) < 0.03)
            act.triggered.connect(lambda checked=False, v=pct / 100: self.set_opacity(v))

        sub = menu.addMenu("主题")
        for key, label in (("light", "浅色"), ("dark", "深色")):
            act = sub.addAction(label)
            act.setCheckable(True)
            act.setChecked(self.theme == key)
            act.triggered.connect(lambda checked=False, k=key: self.set_theme(k))

        sub = menu.addMenu("专注时长")
        for m in (15, 25, 30, 45, 60):
            act = sub.addAction(f"{m} 分钟")
            act.setCheckable(True)
            act.setChecked(int(self.settings.get("focus_minutes", 25)) == m)
            act.triggered.connect(lambda checked=False, v=m: self.set_focus_minutes(v))
        act = menu.addAction("重置专注")
        act.setEnabled(self.display_mode == "focus")
        act.triggered.connect(self.reset_focus)

        menu.addSeparator()
        act = menu.addAction("置顶显示")
        act.setCheckable(True)
        act.setChecked(bool(self.settings.get("top", True)))
        act.triggered.connect(lambda checked: self.set_always_top(checked))

        act = menu.addAction("开机启动")
        act.setCheckable(True)
        act.setChecked(is_autostart_enabled())
        act.triggered.connect(self._toggle_autostart)

        sub = menu.addMenu("卡通形象")
        sub.setEnabled(self.display_mode != "focus")
        for key, label in (("monk", "开启"), ("zen", "关闭")):
            act = sub.addAction(label)
            act.setCheckable(True)
            act.setChecked(self.settings.get("mascot", "monk") == key)
            act.triggered.connect(lambda checked=False, k=key: self.set_mascot(k))

        avail_packs = available_monk_packs()
        if len(avail_packs) > 1:
            sub = menu.addMenu("卡通版本")
            for key in avail_packs:
                info = MONK_PACKS[key]
                act = sub.addAction(f"{info['label']}（{info['desc']}）")
                act.setCheckable(True)
                act.setChecked(self.pack == key)
                act.triggered.connect(lambda checked=False, k=key: self.set_mascot_pack(k))

        sub = menu.addMenu("提示音")
        for val, label in ((True, "引磬"), (False, "静音")):
            act = sub.addAction(label)
            act.setCheckable(True)
            act.setChecked(bool(self.settings.get("sound", True)) == val)
            act.triggered.connect(lambda checked=False, v=val: self._choose_sound(v))

        menu.addSeparator()
        act = menu.addAction("隐藏")
        act.triggered.connect(self.hide)
        act = menu.addAction("退出")
        act.triggered.connect(self.quit_app)
        return menu

    def _toggle_autostart(self, checked: bool):
        if not set_autostart(checked):
            if self.tray is not None:
                self.tray.showMessage("桌面时钟挂件", "设置开机自启失败，请检查权限。",
                                      QSystemTrayIcon.Warning, 3500)
            else:
                print("设置开机自启失败，请检查权限。", file=sys.stderr)

    # ---------------- 托盘 ----------------
    def _on_tray_activated(self, reason):
        if reason in (QSystemTrayIcon.Trigger, QSystemTrayIcon.DoubleClick):
            self.toggle_visible()

    def toggle_visible(self):
        if self.isVisible():
            self.hide()
        else:
            self.show_window()

    def show_window(self):
        self.show()
        self.raise_()

    def quit_app(self):
        self._really_quit = True
        if self.tray is not None:
            self.tray.hide()
        QApplication.quit()

    def closeEvent(self, e):
        if self._really_quit or self.tray is None:
            e.accept()
            QApplication.quit()
        else:
            e.ignore()
            self.hide()

    # ---------------- 绘制 ----------------
    def paintEvent(self, e):
        # 专注模式不画卡片、边框和阴影，只留悬浮的圆环倒计时
        if self._card_alpha <= 0.001:
            return
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        p.setOpacity(self._card_alpha)
        pal = self.pal
        rect = QRectF(self.rect()).adjusted(SHADOW, SHADOW, -SHADOW, -SHADOW)

        # 柔和投影
        for i in range(6, 0, -1):
            c = QColor(pal["shadow"])
            c.setAlpha(max(3, 14 - i * 2))
            p.setPen(Qt.NoPen)
            p.setBrush(c)
            p.drawRoundedRect(rect.adjusted(-i, -i + 2, i, i + 2), 24 + i, 24 + i)

        p.setPen(QPen(pal["card_border"], 1))
        p.setBrush(pal["bg"])
        p.drawRoundedRect(rect, 24, 24)


def _listen_instance(win: "StickerWindow", pack: str):
    """为指定版本监听单实例通道；失败返回 None。

    收到 `show[:pack]` 时唤出窗口；若请求的是另一版本则本次临时切过去（不改设置）。
    """
    name = instance_key(pack)
    QLocalServer.removeServer(name)
    server = QLocalServer()
    if not server.listen(name):
        return None

    def on_new_connection():
        while server.hasPendingConnections():
            sock = server.nextPendingConnection()
            state = {"done": False}

            def on_ready(s=sock, st=state):
                if st["done"]:
                    return
                raw = bytes(s.readAll()).decode("utf-8", "ignore").strip()
                if not raw:
                    return
                st["done"] = True
                req = raw.split(":", 1)[1].strip() if raw.startswith("show:") else None
                if req in MONK_PACKS and monk_pack_available(req) and req != win.pack:
                    win.set_mascot_pack(req, persist=False, rebind=False)
                win.show_window()
                s.disconnectFromServer()

            sock.readyRead.connect(on_ready)
            if sock.bytesAvailable() > 0:
                on_ready(sock)
            sock.disconnected.connect(sock.deleteLater)

    server.newConnection.connect(on_new_connection)
    return server


def main():
    force_pack = parse_pack_arg(sys.argv[1:])
    app = QApplication(sys.argv[:1])
    app.setQuitOnLastWindowClosed(False)
    app.setApplicationName("桌面时钟挂件")

    # 每个版本一个单实例通道：同一版本只唤出已有窗口；两版各开一个窗口互不干扰
    pre = load_settings()
    want = resolve_monk_pack(force_pack or pre.get("mascot_pack"))
    probe = QLocalSocket()
    probe.connectToServer(instance_key(want))
    if probe.waitForConnected(300):
        probe.write(f"show:{want}".encode("utf-8"))
        probe.flush()
        probe.waitForBytesWritten(300)
        probe.disconnectFromServer()
        return

    win = StickerWindow(pack_override=force_pack)
    win._server = _listen_instance(win, win.pack)
    win._instance_pack = win.pack
    win.show()
    QTimer.singleShot(80, win._adjust_height)
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
