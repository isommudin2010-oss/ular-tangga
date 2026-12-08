# -*- coding: utf-8 -*-
"""
ULAR TANGGA EDUKASI - DEEP SEA ADVENTURE  (ULTRA GRAPHICS)
Python 3 + Tkinter.  Pillow bersifat OPSIONAL: bila terpasang (pip install pillow)
tampilan HD + 3D penuh aktif; tanpa Pillow game tetap jalan dengan tampilan sederhana.

Struktur kelas (OOP):
  SoundManager   - efek suara (winsound, hanya Windows; di OS lain senyap)
  QuestionBank   - bank soal Matematika & PJOK + pengacakan tanpa pengulangan
  Player         - data & statistik pemain
  GlowButton     - tombol 3D (hover, klik, kontras teks otomatis)
  OceanCanvas    - latar laut hidup (sinar matahari, rumput laut, gelembung, ikan 3D)
  Board          - papan 100 kotak bertekstur, tangga, belut laut, token, riak & highlight
  DiceView       - dadu 3D yang melambung & berputar
  QuestionPanel  - layar soal A-D dengan timer cincin + bilah
  GameScreen     - alur permainan, panel info, pause/menu, kemenangan
  WinOverlay     - sinar, kembang api, konfeti, statistik
  Menu/Setup/CharacterScreen, SoundDialog, App
"""
import math
import queue
import random
import threading
import tkinter as tk
import tkinter.font as tkfont
from tkinter import messagebox

try:
    import winsound  # hanya ada di Windows
except ImportError:
    winsound = None

try:  # Pillow bersifat opsional: bila ada, grafik dirender HD + 3D
    from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont, ImageOps, ImageTk
    HAS_PIL = hasattr(ImageDraw.ImageDraw, "rounded_rectangle")
except Exception:
    HAS_PIL = False

FONT = "Segoe UI"
EMOJI = "Segoe UI Emoji"

C = dict(bg="#031b34", deep="#052a4d", panel="#0b2f57", panel2="#14487c",
         cyan="#22d3ee", turq="#2dd4bf", purple="#8b5cf6", pink="#f472b6",
         yellow="#facc15", white="#f0f9ff", green="#34d399", red="#f87171",
         orange="#fb923c", mut="#93c5fd")
PLAYER_COLORS = ["#ef4444", "#facc15", "#22c55e", "#a855f7"]

CHARACTERS = [("🐠", "Ikan Badut"), ("🐢", "Penyu Laut"), ("🦈", "Hiu"),
              ("🐙", "Gurita"), ("🐬", "Lumba-lumba"), ("🦀", "Kepiting"),
              ("🪼", "Ubur-ubur"), ("🐳", "Paus")]
LEVELS = {"Mudah": "E", "Sedang": "M", "Sulit": "H", "Campur": None}
# Subjek yang dapat dipilih pemain di menu pengaturan.
#   "Campur"      → Matematika + PJOK (acak tiap giliran)
#   "Matematika"  → hanya Matematika
#   "Penjas"      → hanya PJOK (Penjas Orkes)
SUBJECTS = ["Campur", "Matematika", "Penjas"]
DEFAULT_TIME = 20           # default waktu menjawab setiap soal (detik)


# ======================================================================
#  UTILITAS
# ======================================================================
def lerp_color(c1, c2, t):
    a = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i:i + 2], 16) for i in (1, 3, 5)]
    return "#%02x%02x%02x" % tuple(int(a[i] + (b[i] - a[i]) * t) for i in range(3))


def rounded_points(x1, y1, x2, y2, r):
    return [x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r, x2, y2 - r, x2, y2,
            x2 - r, y2, x1 + r, y2, x1, y2, x1, y2 - r, x1, y1 + r, x1, y1]


def _to_hex(widget, col):
    """Ubah nama warna Tk ('white', dst.) menjadi '#rrggbb'."""
    if isinstance(col, str) and len(col) == 7 and col.startswith("#"):
        return col.lower()
    try:
        r, g, b = widget.winfo_rgb(col)
        return "#%02x%02x%02x" % (r >> 8, g >> 8, b >> 8)
    except Exception:
        return "#ffffff"


def _lin(c):
    c = c / 255.0
    return c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4


def luminance(h):
    r, g, b = [int(h[i:i + 2], 16) for i in (1, 3, 5)]
    return 0.2126 * _lin(r) + 0.7152 * _lin(g) + 0.0722 * _lin(b)


def contrast(a, b):
    la, lb = luminance(a), luminance(b)
    return (max(la, lb) + 0.05) / (min(la, lb) + 0.05)


def best_fg(face, want="#04223f"):
    """Pilih warna teks yang SELALU terbaca di atas warna tombol (kontras minimal 4,5:1)."""
    if contrast(want, face) >= 4.5:
        return want
    dark, light = "#04223f", "#ffffff"
    return dark if contrast(dark, face) >= contrast(light, face) else light


class GlowButton(tk.Canvas):
    """Tombol 3D modern: bayangan, sisi tebal, gradasi + kilau, sudut membulat,
    efek hover (menyala), efek klik (tertekan) dan animasi halus.
    Warna teks dipilih otomatis agar tidak pernah menyatu dengan warna tombol."""
    DEPTH = 5

    def __init__(self, parent, text, command, bg=None, fg="#04223f", size=14, width=None,
                 pady=8, padx=18, sound=True, font=None, anchor="center", wrap=0):
        try:
            self.pbg = _to_hex(parent, parent.cget("bg"))
        except Exception:
            self.pbg = C["panel"]
        super().__init__(parent, bg=self.pbg, highlightthickness=0, bd=0, cursor="hand2")
        self.cmd, self.sound = command, sound
        self.text = text
        self.base = _to_hex(self, bg or C["cyan"])
        self.fg_pref = _to_hex(self, fg)
        self.font = font or (FONT, size, "bold")
        self.pady, self.padx, self.char_w = pady, padx, width
        self.anchor_mode, self.wrap = anchor, wrap
        self.disabled = self.selected = self.pressed = False
        self.locked = self.dim = False
        self.hv = self.hv_t = 0.0
        self._anim = None
        self._fnt = tkfont.Font(font=self.font)
        self._cw = 0
        self.bind("<Enter>", self._enter)
        self.bind("<Leave>", self._leave)
        self.bind("<ButtonPress-1>", self._press)
        self.bind("<ButtonRelease-1>", self._release)
        self.bind("<Configure>", self._on_conf)
        self.fit()

    # ---- ukuran & teks ------------------------------------------------
    def _lines(self):
        if not self.wrap:
            return self.text.split("\n")
        out = []
        for para in self.text.split("\n"):
            cur = ""
            for word in para.split(" "):
                trial = (cur + " " + word) if cur else word
                if cur and self._fnt.measure(trial) > self.wrap:
                    out.append(cur)
                    cur = word
                else:
                    cur = trial
            out.append(cur)
        return out

    def fit(self):
        f = self._fnt
        lines = self._lines()
        lh = f.metrics("linespace")
        tw = max([f.measure(s) for s in lines] or [0])
        if self.char_w:
            tw = max(tw, f.measure("0") * self.char_w)
        self.bw = int(tw + 2 * self.padx + 10)
        self.bh = int(len(lines) * lh + 2 * self.pady + self.DEPTH + 6)
        tk.Canvas.configure(self, width=self.bw, height=self.bh)
        self.draw()

    def set_wrap(self, px):
        self.wrap = px
        self.fit()

    # ---- gambar ---------------------------------------------------------
    def draw(self):
        if not self.winfo_exists():
            return
        self.delete("all")
        w = max(self.bw, self.winfo_width() if self.winfo_width() > 1 else 0)
        h = self.bh
        dp = self.DEPTH
        press = 1.0 if (self.pressed or self.selected) else 0.0
        dy = dp * 0.7 * press
        base = self.base
        if self.disabled:
            base = "#3a4b63"
        elif self.dim:
            base = lerp_color(base, self.pbg, .6)
        hv = 0.0 if (self.disabled or self.locked) else self.hv
        face = lerp_color(base, "#ffffff", .2 * hv)
        top = lerp_color(face, "#ffffff", .3)
        bot = lerp_color(face, "#000000", .16)
        side = lerp_color(base, "#000000", .55)
        r = min(16, h * .3)
        x1, x2, y1 = 3, w - 3, 3
        y2 = h - dp - 3
        if hv > .02 or (self.selected and not self.disabled):
            lit = "#ffffff" if self.selected else lerp_color(base, "#ffffff", .65)
            gl = lerp_color(self.pbg, lit, max(hv, 1.0 if self.selected else 0.0))
            self.create_polygon(rounded_points(x1 - 2, y1 - 2, x2 + 2, y2 + dp + 2, r + 3),
                                smooth=True, fill="", outline=gl, width=2)
        self.create_polygon(rounded_points(x1 + 1, y1 + 5, x2 - 1, y2 + dp + 2, r), smooth=True,
                            fill=lerp_color(self.pbg, "#000000", .5), outline="")
        self.create_polygon(rounded_points(x1, y1 + dp // 2, x2, y2 + dp, r), smooth=True,
                            fill=side, outline=lerp_color(side, "#000000", .4))
        fy1, fy2 = y1 + dy, y2 + dy
        self.create_polygon(rounded_points(x1, fy1, x2, fy2, r), smooth=True, fill=bot,
                            outline=lerp_color(base, "#000000", .5), width=2)
        self.create_polygon(rounded_points(x1 + 2, fy1 + 2, x2 - 2, fy1 + (fy2 - fy1) * .86, r * .9),
                            smooth=True, fill=face, outline="")
        self.create_polygon(rounded_points(x1 + 5, fy1 + 4, x2 - 5, fy1 + (fy2 - fy1) * .46, r * .7),
                            smooth=True, fill=top, outline="")
        self.create_line(x1 + r * .8, fy1 + 3, x2 - r * .8, fy1 + 3,
                         fill=lerp_color(top, "#ffffff", .55), width=2, capstyle="round")
        mid = lerp_color(face, bot, .5)
        fg = "#8ea2bd" if self.disabled else best_fg(mid, self.fg_pref)
        cy = (fy1 + fy2) / 2.0
        txt = "\n".join(self._lines())
        if self.anchor_mode == "w":
            tx, anc, jus = x1 + self.padx, "w", "left"
        else:
            tx, anc, jus = w / 2.0, "center", "center"
        if luminance(fg) > .5 and not self.disabled:    # teks terang -> beri bayangan agar tajam
            self.create_text(tx + 1, cy + 2, text=txt, font=self.font, fill=lerp_color(face, "#000000", .65),
                             anchor=anc, justify=jus)
        self.create_text(tx, cy, text=txt, font=self.font, fill=fg, anchor=anc, justify=jus)

    def _on_conf(self, e):
        if e.width != self._cw:
            self._cw = e.width
            self.draw()

    # ---- animasi & interaksi --------------------------------------------
    def _enter(self, e):
        if self.disabled or self.locked:
            return
        self.hv_t = 1.0
        self._run()

    def _leave(self, e):
        self.hv_t = 0.0
        self.pressed = False
        self._run()

    def _run(self):
        if self._anim is None:
            self._step()

    def _step(self):
        self._anim = None
        if not self.winfo_exists():
            return
        diff = self.hv_t - self.hv
        if abs(diff) < .06:
            self.hv = self.hv_t
            self.draw()
            return
        self.hv += diff * .5
        self.draw()
        self._anim = self.after(18, self._step)

    def _press(self, e):
        if self.disabled or self.locked:
            return
        self.pressed = True
        self.draw()

    def _release(self, e):
        if self.disabled or self.locked:
            return
        was, self.pressed = self.pressed, False
        self.draw()
        if was and 0 <= e.x <= self.winfo_width() and 0 <= e.y <= self.winfo_height():
            if self.sound:
                SOUND.play("click")
            self.cmd()

    def set_mode(self, locked=None, dim=None, selected=None):
        if locked is not None:
            self.locked = locked
            tk.Canvas.configure(self, cursor="arrow" if (locked or self.disabled) else "hand2")
            if locked:
                self.hv = self.hv_t = 0.0
        if dim is not None:
            self.dim = dim
        if selected is not None:
            self.selected = selected
        self.draw()

    # ---- API kompatibel dengan tk.Button ------------------------------------
    def configure(self, cnf=None, **kw):
        if cnf:
            kw.update(cnf)
        fit = redraw = False
        rest = {}
        for key, v in kw.items():
            if key == "text":
                self.text, fit = v, True
            elif key == "state":
                self.disabled = (str(v) == "disabled")
                if self.disabled:
                    self.hv = self.hv_t = 0.0
                tk.Canvas.configure(self, cursor="arrow" if (self.disabled or self.locked) else "hand2")
                redraw = True
            elif key in ("bg", "background"):
                self.base, redraw = _to_hex(self, v), True
            elif key in ("fg", "foreground"):
                self.fg_pref, redraw = _to_hex(self, v), True
            elif key == "relief":
                self.selected, redraw = (v == "sunken"), True
            elif key == "command":
                self.cmd = v
            elif key == "wraplength":
                self.wrap, fit = v, True
            elif key in ("disabledforeground", "activebackground", "activeforeground", "bd", "padx", "pady"):
                pass
            else:
                rest[key] = v
        if rest:
            tk.Canvas.configure(self, **rest)
        if fit:
            self.fit()
        elif redraw:
            self.draw()

    config = configure


def make_button(parent, text, command, bg=None, fg="#04223f", size=14,
                width=None, pady=8, padx=18, hover=True, sound=True, font=None):
    """Membuat tombol 3D (GlowButton). Parameter 'hover' dipertahankan demi kompatibilitas."""
    return GlowButton(parent, text, command, bg=bg, fg=fg, size=size, width=width,
                      pady=pady, padx=padx, sound=sound, font=font)


def draw_chest(cv, cx, cy, w, tags):
    """Menggambar peti harta karun sederhana."""
    h = w * 0.62
    cv.create_rectangle(cx - w / 2, cy - h / 2 + h * 0.25, cx + w / 2, cy + h / 2,
                        fill="#b45309", outline="#451a03", width=2, tags=tags)
    cv.create_rectangle(cx - w / 2, cy - h / 2 - h * 0.05, cx + w / 2, cy - h / 2 + h * 0.3,
                        fill="#d97706", outline="#451a03", width=2, tags=tags)
    cv.create_rectangle(cx - w * 0.07, cy - h / 2 - h * 0.05, cx + w * 0.07, cy + h / 2,
                        fill="#fde047", outline="#854d0e", tags=tags)
    cv.create_oval(cx - w * 0.08, cy - h * 0.02, cx + w * 0.08, cy + h * 0.2,
                   fill="#fef08a", outline="#854d0e", tags=tags)
    cv.create_text(cx, cy - h * 0.85, text="✨", font=(EMOJI, max(8, int(w * 0.45))), tags=tags)


# ======================================================================
#  RENDER HD & 3D (Pillow, opsional) - supersampling 2x agar tepi halus
# ======================================================================
if HAS_PIL:
    RESAMPLE = getattr(Image, "Resampling", Image).LANCZOS

    def rgb(h):
        return tuple(int(h[i:i + 2], 16) for i in (1, 3, 5))

    def bbox(x, y, r):
        return (x - r, y - r, x + r, y + r)

    def load_font(size):
        for name in ("segoeuib.ttf", "arialbd.ttf", "DejaVuSans-Bold.ttf", "LiberationSans-Bold.ttf"):
            try:
                return ImageFont.truetype(name, size)
            except Exception:
                pass
        return ImageFont.load_default()

    def gradient_img(w, h, top, bottom):
        mask = Image.linear_gradient("L").resize((w, h))
        return Image.composite(Image.new("RGB", (w, h), rgb(bottom)),
                               Image.new("RGB", (w, h), rgb(top)), mask)

    def multi_gradient(w, h, stops):
        """Gradasi vertikal dengan banyak titik warna: stops = [(0.0, '#hex'), (1.0, '#hex')]."""
        col = Image.new("RGB", (1, h))
        px = col.load()
        for y in range(h):
            t = y / float(max(1, h - 1))
            for i in range(len(stops) - 1):
                t0, c0 = stops[i]
                t1, c1 = stops[i + 1]
                if t0 <= t <= t1:
                    k = (t - t0) / float(t1 - t0) if t1 > t0 else 0.0
                    px[0, y] = rgb(lerp_color(c0, c1, k))
                    break
        return col.resize((w, h))

    def top_fade(w, h):
        """Mask 'L': terang di atas, gelap di bawah (untuk sinar & kaustik)."""
        return ImageOps.invert(Image.linear_gradient("L")).resize((w, h))

    def light_rays(w, h, strength=1.0, count=7, seed=5):
        """Sinar matahari menembus permukaan: berkas lembut yang memudar ke bawah."""
        lay = Image.new("RGBA", (w, h), (0, 0, 0, 0))
        d = ImageDraw.Draw(lay)
        rng = random.Random(seed)
        for i in range(count):
            x = w * (i + .4 + rng.uniform(-.15, .15)) / count
            wd = w * rng.uniform(.016, .04)
            d.polygon([(x - wd, 0), (x + wd, 0), (x + w * .17 + wd, h), (x - w * .09 - wd, h)],
                      fill=(200, 248, 255, int(46 * strength)))
        lay = lay.filter(ImageFilter.GaussianBlur(max(3, w // 90)))
        lay.putalpha(ImageChops.multiply(lay.getchannel("A"), top_fade(w, h)))
        return lay

    def caustics(w, h, frac=.5, seed=21, gain=.34):
        """Pola cahaya beriak (kaustik) di dekat permukaan air."""
        sw, sh = max(8, w // 4), max(8, int(h * frac) // 4)
        lay = Image.new("L", (sw, sh), 0)
        d = ImageDraw.Draw(lay)
        rng = random.Random(seed)
        for _ in range(int(sw * sh / 150)):
            x, y = rng.randint(0, sw), rng.randint(0, sh)
            rw, rh = rng.randint(4, 16), rng.randint(2, 7)
            d.ellipse((x - rw, y - rh, x + rw, y + rh), outline=rng.randint(110, 230), width=1)
        lay = lay.filter(ImageFilter.GaussianBlur(1.1)).resize((w, sh * 4), RESAMPLE)
        a = ImageChops.multiply(lay, top_fade(w, sh * 4)).point(lambda v: int(v * gain))
        out = Image.new("RGBA", (w, sh * 4), (210, 252, 255, 0))
        out.putalpha(a)
        return out

    def vignette(w, h, strength=.8):
        """Tepi gambar sedikit digelapkan agar fokus ke tengah."""
        try:
            vg = Image.radial_gradient("L").resize((w, h))
            vg = vg.point(lambda v: int(max(0, v - 120) * strength))
            dark = Image.new("RGBA", (w, h), (2, 5, 22, 0))
            dark.putalpha(vg)
            return dark
        except Exception:
            return Image.new("RGBA", (w, h), (0, 0, 0, 0))

    OCEAN_STOPS = [(0.0, "#22b8d6"), (.16, "#0e86b8"), (.42, "#0a4b8a"), (.72, "#0b2a69"), (1.0, "#190d48")]
    BOARD_STOPS = [(0.0, "#0e86b8"), (.45, "#08407a"), (1.0, "#170c45")]

    def line_pts(a, b, n):
        return [(a[0] + (b[0] - a[0]) * i / n, a[1] + (b[1] - a[1]) * i / n) for i in range(n + 1)]

    def tube(d, pts, radii, color, outline, ol, mode="color", spots=None):
        """Tabung 3D: bayangan, tepi gelap tebal, badan, bintik, kilau kiri-atas + sisi samping."""
        if mode == "shadow":
            for (x, y), r in zip(pts, radii):
                d.ellipse(bbox(x + ol, y + ol * 1.6, r + ol * 1.1), fill=(0, 0, 0, 190))
            return
        for (x, y), r in zip(pts, radii):
            d.ellipse(bbox(x, y, r + ol * 1.4), fill=rgb(outline))
        dark = rgb(lerp_color(color, "#000000", .45))
        for (x, y), r in zip(pts, radii):
            d.ellipse(bbox(x + ol * .4, y + ol * .4, r + ol * .4), fill=dark)
        for (x, y), r in zip(pts, radii):
            d.ellipse(bbox(x, y, r), fill=rgb(color))
        if spots:
            for i in range(3, len(pts), 7):
                (x, y), r = pts[i], radii[i]
                d.ellipse(bbox(x - r * .1, y - r * .1, r * .32), fill=rgb(spots))
        mid = rgb(lerp_color(color, "#ffffff", .35))
        for (x, y), r in zip(pts, radii):
            d.ellipse(bbox(x - r * .22, y - r * .22, r * .62), fill=mid)
        hi = rgb(lerp_color(color, "#ffffff", .7))
        for (x, y), r in zip(pts, radii):
            d.ellipse(bbox(x - r * .4, y - r * .4, r * .28), fill=hi)

    def pil_ladder(d, p0, p1, cell, mode):
        dx, dy = p1[0] - p0[0], p1[1] - p0[1]
        L = math.hypot(dx, dy)
        nx, ny = -dy / L, dx / L
        off, w = cell * .17, cell * .045
        n = max(10, int(L / (w * 1.1)))
        for s in (-1, 1):
            a = (p0[0] + nx * off * s, p0[1] + ny * off * s)
            b = (p1[0] + nx * off * s, p1[1] + ny * off * s)
            pts = line_pts(a, b, n)
            tube(d, pts, [w] * len(pts), "#22c55e", "#052e16", cell * .02, mode)
        rungs = max(2, int(L / (cell * .38)))
        for i in range(1, rungs):
            t = i / float(rungs)
            cx, cy = p0[0] + dx * t, p0[1] + dy * t
            pts = line_pts((cx - nx * off, cy - ny * off), (cx + nx * off, cy + ny * off), 10)
            tube(d, pts, [cell * .032] * len(pts), "#fb7185", "#4c0519", cell * .012, mode)

    def pil_eel(d, head, tail, cell, color, mode):
        x1, y1 = head
        x2, y2 = tail
        dx, dy = x2 - x1, y2 - y1
        L = math.hypot(dx, dy)
        nx, ny = -dy / L, dx / L
        N = max(40, int(L / (cell * .05)))
        amp, waves = cell * .28, max(1.5, L / (cell * 2.2))
        pts, rad = [], []
        for i in range(N + 1):
            t = i / float(N)
            off = amp * math.sin(t * 2 * math.pi * waves) * min(1, 3 * t, 3 * (1 - t))
            pts.append((x1 + dx * t + nx * off, y1 + dy * t + ny * off))
            rad.append(cell * .095 * (1 - t) + cell * .03 * t)
        ol = cell * .018
        tube(d, pts, rad, color, "#1e1b4b", ol, mode, spots=lerp_color(color, "#ffffff", .6))
        hx, hy, r = pts[0][0], pts[0][1], rad[0] * 1.25
        tube(d, [(hx, hy)], [r], color, "#1e1b4b", ol, mode)
        if mode == "color":
            for s in (-1, 1):
                ex, ey = hx + nx * r * .5 * s, hy + ny * r * .5 * s
                d.ellipse(bbox(ex, ey, r * .3), fill=(255, 255, 255))
                d.ellipse(bbox(ex, ey, r * .14), fill=(10, 10, 30))

    def pil_chest(d, x, y, w, mode="color"):
        h = w * .75
        r = max(2, int(w * .1))
        if mode == "shadow":
            d.rounded_rectangle((x - w / 2, y - h / 2, x + w / 2, y + h / 2), radius=r, fill=(0, 0, 0, 150))
            return
        ow = max(2, int(w * .04))
        ol = rgb("#3b1d06")
        for i in range(4):   # koin emas
            cx = x + (i - 1.5) * w * .2
            d.ellipse(bbox(cx, y - h * .5, w * .11), fill=rgb("#facc15"), outline=rgb("#a16207"))
        d.rounded_rectangle((x - w / 2, y - h * .05, x + w / 2, y + h / 2), radius=r,
                            fill=rgb("#a14a0a"), outline=ol, width=ow)
        d.rounded_rectangle((x - w / 2, y - h / 2, x + w / 2, y + h * .08), radius=r,
                            fill=rgb("#d97706"), outline=ol, width=ow)
        d.line([(x - w * .38, y - h * .38), (x + w * .38, y - h * .38)], fill=rgb("#fcd34d"), width=ow)
        d.rectangle((x - w * .07, y - h / 2, x + w * .07, y + h / 2), fill=rgb("#fde047"), outline=rgb("#854d0e"))
        d.ellipse(bbox(x, y + h * .04, w * .09), fill=rgb("#fef08a"), outline=rgb("#854d0e"))

    def render_board_image(S, ladders, snakes, eel_colors, tile_color):
        SS = 3
        W = S * SS
        cell = W / 10.0

        def center(n):
            i = n - 1
            row, col = i // 10, i % 10
            if row % 2:
                col = 9 - col
            return col * cell + cell / 2, (9 - row) * cell + cell / 2

        img = multi_gradient(W, W, BOARD_STOPS).convert("RGBA")
        img.alpha_composite(caustics(W, W, .5, gain=.22), (0, 0))
        img = Image.alpha_composite(img, light_rays(W, W, .8))
        gap = max(2, int(cell * .035))
        tw = int(cell) - 2 * gap
        rad = int(tw * .2)
        # bayangan lembut di bawah kotak
        sh = Image.new("RGBA", (W, W), (0, 0, 0, 0))
        sd = ImageDraw.Draw(sh)
        off = cell * .07
        for n in range(1, 101):
            x, y = center(n)
            sd.rounded_rectangle((x - tw / 2 + off, y - tw / 2 + off * 1.6, x + tw / 2 + off, y + tw / 2 + off * 1.6),
                                 radius=rad, fill=(0, 0, 0, 180))
        img = Image.alpha_composite(img, sh.filter(ImageFilter.GaussianBlur(cell * .06)))
        # kotak 3D bertekstur pasir / batu karang (gradasi + kilau + tepi terang atas/kiri, gelap bawah/kanan)
        mask = Image.new("L", (tw, tw), 0)
        ImageDraw.Draw(mask).rounded_rectangle((0, 0, tw - 1, tw - 1), radius=rad, fill=255)
        cache = {}
        bw = max(2, int(tw * .035))
        for n in range(1, 101):
            col = tile_color(n)
            rim = "L" if n in ladders else "S" if n in snakes else "G" if n in (1, 100) else "N"
            key = (col, n % 3, rim)
            if key not in cache:
                t = gradient_img(tw, tw, lerp_color(col, "#ffffff", .35), lerp_color(col, "#000000", .5)).convert("RGBA")
                ov = Image.new("RGBA", (tw, tw), (0, 0, 0, 0))
                gm = int(tw * .07)
                ImageDraw.Draw(ov).rounded_rectangle((gm, gm, tw - gm, int(tw * .46)), radius=int(rad * .8),
                                                     fill=(255, 255, 255, 62))
                t = Image.alpha_composite(t, ov)
                # tekstur butiran pasir + riak pasir + bintik batu karang
                rng = random.Random(sum(map(ord, col)) * 7 + n % 3)
                tex = Image.new("RGBA", (tw, tw), (0, 0, 0, 0))
                tdr = ImageDraw.Draw(tex)
                for _ in range(int(tw * tw / 85)):
                    x, y = rng.randint(bw, tw - bw - 1), rng.randint(bw, tw - bw - 1)
                    r = max(1, int(tw * rng.choice([.005, .008, .012])))
                    fc = (255, 255, 255, rng.randint(16, 48)) if rng.random() < .5 else (0, 8, 30, rng.randint(24, 58))
                    tdr.ellipse((x - r, y - r, x + r, y + r), fill=fc)
                for k in range(3):
                    yy = int(tw * (.56 + .13 * k))
                    tdr.arc((int(tw * .08) + k * int(tw * .05), yy - tw // 9, int(tw * .92) - k * int(tw * .05), yy + tw // 9),
                            200, 340, fill=(255, 255, 255, 36), width=max(1, int(tw * .012)))
                t = Image.alpha_composite(t, tex)
                td = ImageDraw.Draw(t)
                td.rounded_rectangle((0, 0, tw - 1, tw - 1), radius=rad,
                                     outline=rgb(lerp_color(col, "#000000", .65)), width=bw)
                light = rgb(lerp_color(col, "#ffffff", .75))
                td.line([(rad, bw), (tw - rad, bw)], fill=light, width=bw)
                td.line([(bw, rad), (bw, tw - rad)], fill=light, width=bw)
                dark = rgb(lerp_color(col, "#000000", .55))
                td.line([(rad, tw - bw), (tw - rad, tw - bw)], fill=dark, width=bw)
                td.line([(tw - bw, rad), (tw - bw, tw - rad)], fill=dark, width=bw)
                if rim != "N":   # bingkai penanda: hijau=kaki tangga, magenta=kepala belut, emas=start/finish
                    rc = {"L": "#86efac", "S": "#f0abfc", "G": "#fde047"}[rim]
                    inset = bw * 2
                    td.rounded_rectangle((inset, inset, tw - 1 - inset, tw - 1 - inset), radius=int(rad * .8),
                                         outline=rgb(lerp_color(col, rc, .75)), width=max(1, bw))
                cache[key] = t
            x, y = center(n)
            img.paste(cache[key], (int(x - tw / 2), int(y - tw / 2)), mask)
        # cahaya hangat di sekitar harta karun & tanda start
        glow = Image.new("RGBA", (W, W), (0, 0, 0, 0))
        gd = ImageDraw.Draw(glow)
        cx, cy = center(100)
        gd.ellipse(bbox(cx, cy, cell * .5), fill=(255, 215, 90, 130))
        sx, sy = center(1)
        gd.ellipse(bbox(sx, sy, cell * .42), fill=(80, 255, 160, 70))
        img = Image.alpha_composite(img, glow.filter(ImageFilter.GaussianBlur(cell * .16)))
        # tangga, belut, peti (+ bayangan)
        shadow = Image.new("RGBA", (W, W), (0, 0, 0, 0))
        deco = Image.new("RGBA", (W, W), (0, 0, 0, 0))
        for layer, mode in ((shadow, "shadow"), (deco, "color")):
            d = ImageDraw.Draw(layer)
            for a, b in ladders.items():
                pil_ladder(d, center(a), center(b), cell, mode)
            for i, (a, b) in enumerate(snakes.items()):
                pil_eel(d, center(a), center(b), cell, eel_colors[i % len(eel_colors)], mode)
            cx, cy = center(100)
            pil_chest(d, cx, cy + cell * .08, cell * .55, mode)
        moved = Image.new("RGBA", (W, W), (0, 0, 0, 0))
        moved.paste(shadow, (int(cell * .05), int(cell * .08)))
        img = Image.alpha_composite(img, moved.filter(ImageFilter.GaussianBlur(cell * .035)))
        img = Image.alpha_composite(img, deco)
        img = Image.alpha_composite(img, vignette(W, W, .45))
        # angka (tajam, bertepi gelap agar kontras tinggi) & START
        d = ImageDraw.Draw(img)
        f = load_font(int(cell * .22))
        for n in range(1, 101):
            x, y = center(n)
            tx, ty = x - tw / 2 + cell * .07, y - tw / 2 + cell * .03
            try:
                d.text((tx + SS, ty + SS * 1.5), str(n), font=f, fill=(0, 0, 0, 150))
                d.text((tx, ty), str(n), font=f, fill=(244, 251, 255, 255),
                       stroke_width=max(1, SS - 1), stroke_fill=(3, 22, 52, 255))
            except Exception:
                d.text((tx + SS, ty + SS), str(n), font=f, fill=(0, 0, 0, 170))
                d.text((tx, ty), str(n), font=f, fill=(235, 248, 255, 255))
        x, y = center(1)
        try:
            d.text((x, y + cell * .3), "START", font=load_font(int(cell * .15)), fill=rgb(C["yellow"]), anchor="mm",
                   stroke_width=max(1, SS - 1), stroke_fill=(3, 22, 52, 255))
        except Exception:
            d.text((x - cell * .25, y + cell * .22), "START", fill=rgb(C["yellow"]))
        return img.convert("RGB").resize((S, S), RESAMPLE)

    def render_ocean_bg(W, H, seabed=True, chest=False, weeds=True, bake_rays=True):
        img = multi_gradient(W, H, OCEAN_STOPS).convert("RGBA")
        if H > 120:
            img.alpha_composite(caustics(W, H, .5), (0, 0))
        if bake_rays:
            img = Image.alpha_composite(img, light_rays(W, H))
        if seabed and H > 150:
            SS = 3
            sh = int(min(H * .3, 260))
            rng = random.Random(11)
            # karang jauh: siluet berlapis memberi kedalaman seperti dunia 3D
            far = Image.new("RGBA", (W, H), (0, 0, 0, 0))
            fd = ImageDraw.Draw(far)
            base = H - sh * .55
            for colr, hmin, hmax in (((74, 62, 160, 85), .10, .26), ((44, 42, 126, 120), .06, .17)):
                for k in range(max(4, W // 170)):
                    x, wd = rng.randint(-60, W), rng.randint(90, 240)
                    hh = rng.randint(int(H * hmin), int(H * hmax))
                    pts = [(x, base + 80)]
                    for j in range(11):
                        pts.append((x + wd * j / 10.0, base - hh * math.sin(math.pi * j / 10.0) * rng.uniform(.65, 1)))
                    pts.append((x + wd, base + 80))
                    fd.polygon(pts, fill=colr)
            far = far.filter(ImageFilter.GaussianBlur(3 + H // 300))
            img = Image.alpha_composite(img, far)

            def ground(xr):
                return sh - 54 - 12 * math.sin(xr / float(W) * 40 * .8) - 7 * math.sin(xr / float(W) * 40 * .35)

            SW, SH = W * SS, sh * SS
            strip = Image.new("RGBA", (SW, SH), (0, 0, 0, 0))
            poly = [(0, SH)] + [(W * SS * i / 200.0, ground(W * i / 200.0) * SS) for i in range(201)] + [(SW, SH)]
            sand = gradient_img(SW, SH, "#3d93a6", "#0b3552").convert("RGBA")
            gmask = Image.new("L", (SW, SH), 0)
            ImageDraw.Draw(gmask).polygon(poly, fill=255)
            strip.paste(sand, (0, 0), gmask)
            # butiran pasir & riak
            spk = Image.new("RGBA", (SW, SH), (0, 0, 0, 0))
            sd = ImageDraw.Draw(spk)
            for _ in range(int(W * .9)):
                xr = rng.randint(0, W)
                y = rng.randint(int(ground(xr) * SS) + 2, SH - 1)
                r = rng.choice([1, 1, 2]) * SS * .5
                fc = (255, 255, 255, rng.randint(14, 44)) if rng.random() < .55 else (0, 10, 30, rng.randint(24, 60))
                sd.ellipse((xr * SS - r, y - r, xr * SS + r, y + r), fill=fc)
            for k in range(max(4, W // 90)):
                xr = rng.randint(0, W)
                y0 = int(ground(xr) * SS) + rng.randint(8 * SS, 18 * SS)
                if y0 < SH - 4 * SS:
                    sd.arc((xr * SS - 40 * SS, y0 - 5 * SS, xr * SS + 40 * SS, y0 + 5 * SS), 190, 350,
                           fill=(255, 255, 255, 34), width=SS)
            strip = Image.alpha_composite(strip, spk)
            d = ImageDraw.Draw(strip)
            # batu-batu bulat 3D
            for k in range(max(4, W // 110)):
                xr = rng.randint(10, W - 10)
                r = rng.randint(7, 18) * SS
                yy = ground(xr) * SS + rng.randint(2, 10) * SS
                tube(d, [(xr * SS, yy)], [r], rng.choice(["#4a6a88", "#3f5f7d", "#56748f"]), "#07182b", 1.5 * SS)
            if weeds:
                for k in range(max(5, W // 60)):
                    x, hh, n = rng.randint(0, W) * SS, rng.randint(50, int(sh * .9)) * SS, 18
                    path = [(x + math.sin(j * .7 + k) * 10 * SS * j / 10.0, (sh - 14) * SS - hh * j / float(n))
                            for j in range(n + 1)]
                    rad = [6 * SS * (1 - .6 * j / float(n)) for j in range(n + 1)]
                    tube(d, path, rad, rng.choice(["#15803d", "#16a34a", "#0f766e"]), "#052e16", 1.5 * SS)
            for k in range(max(3, W // 130)):
                x = rng.randint(0, W) * SS
                col = rng.choice(["#f472b6", "#fb7185", "#a78bfa", "#fb923c"])
                base_pt = (x, (sh - 12) * SS)
                for dxx in (-26, -9, 9, 26):
                    tip = (x + dxx * 1.4 * SS, base_pt[1] - rng.randint(30, 70) * SS)
                    path = line_pts(base_pt, tip, 14)
                    dk = lerp_color(col, "#000000", .6)
                    tube(d, path, [5 * SS] * 15, col, dk, 1.5 * SS)
                    tube(d, [tip], [8 * SS], col, dk, 1.5 * SS)
            if chest:
                pil_chest(d, W * .84 * SS, (sh - 30) * SS, 80 * SS)
            strip = strip.resize((W, sh), RESAMPLE)
            img.alpha_composite(strip, (0, H - sh))
        img = Image.alpha_composite(img, vignette(W, H, .7))
        return img.convert("RGB")

    # ------------------------------------------------------------------
    #  SPRITE KARTUN 3D (RGBA) - ikan, ubur-ubur, penyu, hiu, rumput laut, bola token
    # ------------------------------------------------------------------
    def blob(d, cx, cy, rx, ry, color, outline, ol):
        """Badan membulat 3D: tepi gelap, sisi bayangan, badan, sorot cahaya kiri-atas."""
        d.ellipse((cx - rx - ol, cy - ry - ol, cx + rx + ol, cy + ry + ol), fill=rgb(outline))
        d.ellipse((cx - rx, cy - ry, cx + rx, cy + ry), fill=rgb(lerp_color(color, "#000000", .35)))
        d.ellipse((cx - rx * .95, cy - ry * .93, cx + rx * .9, cy + ry * .78), fill=rgb(color))
        d.ellipse((cx - rx * .7, cy - ry * .8, cx + rx * .35, cy + ry * .1), fill=rgb(lerp_color(color, "#ffffff", .3)))
        d.ellipse((cx - rx * .55, cy - ry * .72, cx - rx * .05, cy - ry * .3), fill=rgb(lerp_color(color, "#ffffff", .65)))

    def clip_layer(im, layer, cx, cy, rx, ry):
        m = Image.new("L", im.size, 0)
        ImageDraw.Draw(m).ellipse((cx - rx, cy - ry, cx + rx, cy + ry), fill=255)
        layer.putalpha(ImageChops.multiply(layer.getchannel("A"), m))
        return Image.alpha_composite(im, layer)

    def draw_eye(d, ex, ey, er):
        d.ellipse(bbox(ex, ey, er), fill=(255, 255, 255))
        d.ellipse(bbox(ex - er * .15, ey, er * .58), fill=(15, 20, 40))
        d.ellipse(bbox(ex - er * .32, ey - er * .26, er * .2), fill=(255, 255, 255))

    def sprite_fish(color, accent, phase, stripes=False, w=160, h=100):
        S = 3
        im = Image.new("RGBA", (w * S, h * S), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        cx, cy = w * .46 * S, h * .52 * S
        rx, ry = w * .30 * S, h * .29 * S
        dark = lerp_color(color, "#000000", .55)
        sw = math.sin(phase) * h * .17 * S
        fin = rgb(accent)
        d.polygon([(cx - rx * .2, cy - ry * .8), (cx + rx * .3, cy - ry * 1.6), (cx + rx * .85, cy - ry * .6)],
                  fill=fin, outline=rgb(dark))
        d.polygon([(cx - rx * .1, cy + ry * .8), (cx + rx * .3, cy + ry * 1.4), (cx + rx * .6, cy + ry * .7)],
                  fill=fin, outline=rgb(dark))
        tx = cx + rx * .8
        d.polygon([(tx, cy - ry * .25), (tx + w * .2 * S, cy - ry * 1.3 + sw), (tx + w * .14 * S, cy + sw * .6),
                   (tx + w * .2 * S, cy + ry * 1.3 + sw), (tx, cy + ry * .25)], fill=fin, outline=rgb(dark))
        blob(d, cx, cy, rx, ry, color, dark, 2.2 * S)
        if stripes:
            lay = Image.new("RGBA", im.size, (0, 0, 0, 0))
            ld = ImageDraw.Draw(lay)
            for off in (-.2, .38):
                ld.rectangle((cx + rx * off - rx * .1, 0, cx + rx * off + rx * .1, h * S), fill=rgb(accent) + (255,))
            im = clip_layer(im, lay, cx, cy, rx, ry)
            d = ImageDraw.Draw(im)
        draw_eye(d, cx - rx * .55, cy - ry * .15, ry * .36)
        d.arc((cx - rx * 1.02, cy, cx - rx * .7, cy + ry * .38), 20, 120, fill=rgb(dark), width=int(1.6 * S))
        fx, fy = cx - rx * .05, cy + ry * .2
        d.polygon([(fx, fy), (fx + rx * .5, fy + ry * .5 + sw * .15), (fx + rx * .55, fy - ry * .05)],
                  fill=rgb(lerp_color(accent, "#ffffff", .2)), outline=rgb(dark))
        return im.resize((w, h), RESAMPLE)

    def sprite_jelly(color, phase, w=120, h=170):
        S = 3
        im = Image.new("RGBA", (w * S, h * S), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        k = math.sin(phase)
        bw, bh = w * (.36 + .045 * k) * S, h * (.30 - .03 * k) * S
        cx, cy = w * .5 * S, h * .32 * S
        tl = lerp_color(color, "#ffffff", .4)
        for j in range(6):
            x0 = cx + (j - 2.5) * bw * .36
            pts, rad = [], []
            for i in range(19):
                t = i / 18.0
                pts.append((x0 + math.sin(phase + t * 5 + j) * w * .05 * S * t, cy + bh * .08 + t * h * .52 * S))
                rad.append((2.8 - 1.9 * t) * S)
            tube(d, pts, rad, tl, color, 1.0 * S)
        bell = [(cx + bw * math.cos(a / 20.0 * math.pi + math.pi), cy + bh * math.sin(a / 20.0 * math.pi + math.pi))
                for a in range(21)]
        for i in range(8):   # tepi lonceng bergelombang
            bell.append((cx + bw - (i + .5) * (2 * bw / 8.0), cy + bh * .12 + (3 if i % 2 else -2) * S))
        glow = Image.new("RGBA", im.size, (0, 0, 0, 0))
        ImageDraw.Draw(glow).polygon(bell, fill=rgb(lerp_color(color, "#ffffff", .2)) + (150,))
        im = Image.alpha_composite(glow.filter(ImageFilter.GaussianBlur(7 * S)), im)
        d = ImageDraw.Draw(im)
        d.polygon(bell, fill=rgb(lerp_color(color, "#000000", .3)))
        inner = [(cx + (x - cx) * .93, cy + (y - cy) * .9 - bh * .02) for x, y in bell]
        d.polygon(inner, fill=rgb(color))
        inner2 = [(cx + (x - cx) * .7 - bw * .1, cy + (y - cy) * .6 - bh * .12) for x, y in bell[:21]]
        d.polygon(inner2, fill=rgb(lerp_color(color, "#ffffff", .4)))
        for sx, sy in ((.3, -.45), (.52, -.2), (.12, -.15)):
            d.ellipse(bbox(cx + bw * sx, cy + bh * sy, 3 * S), fill=(255, 255, 255))
        d.ellipse(bbox(cx - bw * .45, cy - bh * .5, bh * .13), fill=(255, 255, 255))
        return im.resize((w, h), RESAMPLE)

    def sprite_turtle(phase, w=170, h=120):
        S = 3
        im = Image.new("RGBA", (w * S, h * S), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        cx, cy = w * .54 * S, h * .45 * S
        rx, ry = w * .28 * S, h * .27 * S
        sw = math.sin(phase)
        skin, dk = "#a3e635", "#14532d"

        def flipper(x, y, length, deg, wid):
            a = math.radians(deg)
            ca, sa = math.cos(a), math.sin(a)
            pa, pb = -sa, ca
            pts = [(x + pa * wid, y + pb * wid), (x + ca * length * .6 + pa * wid * 1.2, y + sa * length * .6 + pb * wid * 1.2),
                   (x + ca * length, y + sa * length), (x + ca * length * .6 - pa * wid * 1.2, y + sa * length * .6 - pb * wid * 1.2),
                   (x - pa * wid, y - pb * wid)]
            d.polygon(pts, fill=rgb(skin), outline=rgb(dk))

        flipper(cx - rx * .55, cy + ry * .6, w * .2 * S, 80 + 22 * sw, h * .045 * S)       # sirip jauh
        flipper(cx + rx * .6, cy + ry * .65, w * .13 * S, 70 - 16 * sw, h * .035 * S)
        d.polygon([(cx + rx * .95, cy + ry * .1), (cx + rx * 1.35, cy + ry * .3), (cx + rx * .95, cy + ry * .4)],
                  fill=rgb(skin), outline=rgb(dk))
        blob(d, cx - rx * 1.22, cy - ry * .05, rx * .42, ry * .45, skin, dk, 2.0 * S)
        draw_eye(d, cx - rx * 1.38, cy - ry * .15, ry * .17)
        blob(d, cx, cy, rx, ry, "#16a34a", "#052e16", 2.4 * S)
        hexc = rgb("#0f5f2c")
        for hx, hy in ((0, 0), (-.5, .1), (.5, .1), (-.2, -.5), (.25, -.5)):
            px, py, hr = cx + rx * hx, cy + ry * hy, ry * .3
            d.polygon([(px + hr * math.cos(math.radians(60 * i)), py + hr * .9 * math.sin(math.radians(60 * i)))
                       for i in range(6)], outline=hexc)
        flipper(cx - rx * .35, cy + ry * .75, w * .24 * S, 118 + 26 * sw, h * .05 * S)      # sirip depan
        flipper(cx + rx * .5, cy + ry * .78, w * .15 * S, 65 - 18 * sw, h * .04 * S)
        return im.resize((w, h), RESAMPLE)

    def sprite_shark(phase, w=230, h=110):
        S = 3
        im = Image.new("RGBA", (w * S, h * S), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        cx, cy = w * .46 * S, h * .52 * S
        rx, ry = w * .32 * S, h * .19 * S
        body, dk = "#64748b", "#1e293b"
        sw = math.sin(phase) * h * .15 * S
        tx = cx + rx * .85
        d.polygon([(tx, cy - ry * .35), (tx + w * .15 * S, cy - ry * 2.3 + sw), (tx + w * .11 * S, cy + sw * .5),
                   (tx + w * .12 * S, cy + ry * 1.2 + sw), (tx, cy + ry * .35)], fill=rgb("#566174"), outline=rgb(dk))
        d.polygon([(cx - rx * .1, cy - ry * .8), (cx + rx * .15, cy - ry * 2.4), (cx + rx * .6, cy - ry * .8)],
                  fill=rgb("#566174"), outline=rgb(dk))
        d.polygon([(cx - rx * .85, cy - ry * .55), (cx - rx * 1.4, cy + ry * .15), (cx - rx * .8, cy + ry * .6)],
                  fill=rgb(body), outline=rgb(dk))
        blob(d, cx, cy, rx, ry, body, dk, 2.2 * S)
        lay = Image.new("RGBA", im.size, (0, 0, 0, 0))
        ImageDraw.Draw(lay).ellipse((cx - rx * 1.1, cy + ry * .15, cx + rx * 1.1, cy + ry * 1.6), fill=(226, 232, 240, 255))
        im = clip_layer(im, lay, cx, cy, rx, ry)
        d = ImageDraw.Draw(im)
        d.polygon([(cx - rx * .3, cy + ry * .6), (cx + rx * .1, cy + ry * 1.9 + sw * .1), (cx + rx * .35, cy + ry * .6)],
                  fill=rgb("#566174"), outline=rgb(dk))
        for g in range(3):
            gx = cx - rx * .35 + g * rx * .12
            d.arc((gx - rx * .05, cy - ry * .4, gx + rx * .1, cy + ry * .35), 250, 110, fill=rgb(dk), width=int(1.4 * S))
        draw_eye(d, cx - rx * .8, cy - ry * .2, ry * .22)
        d.arc((cx - rx * 1.25, cy + ry * .05, cx - rx * .7, cy + ry * .6), 20, 90, fill=rgb(dk), width=int(1.6 * S))
        return im.resize((w, h), RESAMPLE)

    def sprite_weed(hh, phase, color="#16a34a"):
        S = 2
        w = max(24, int(hh * .6))
        im = Image.new("RGBA", (w * S, hh * S), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        dark = lerp_color(color, "#000000", .65)
        for j in range(3):
            x0 = w * S * (.28 + .22 * j)
            ht = hh * S * (.95 - .13 * ((j * 2) % 3))
            pts, rad = [], []
            for i in range(41):
                t = i / 40.0
                pts.append((x0 + math.sin(phase + t * 2.6 + j * 1.4) * w * S * .13 * t * 1.5, hh * S - 4 * S - ht * t))
                rad.append((5.6 - 4.3 * t) * S)
            tube(d, pts, rad, color, dark, 1.2 * S)
        return im.resize((w, hh), RESAMPLE)

    def sprite_orb(r, color):
        """Bola token 3D bercahaya: cincin warna pemain + bidang terang agar emoji kontras."""
        S = 4
        pad = int(r * .3)
        size = int(r * 2 + pad * 2)
        im = Image.new("RGBA", (size * S, size * S), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        c, R = size * S / 2.0, r * S
        d.ellipse(bbox(c, c, R + 2.2 * S), fill=(255, 255, 255, 255))
        d.ellipse(bbox(c, c, R), fill=rgb(lerp_color(color, "#000000", .5)))
        d.ellipse(bbox(c - R * .04, c - R * .06, R * .93), fill=rgb(color))
        d.ellipse(bbox(c - R * .14, c - R * .2, R * .66), fill=rgb(lerp_color(color, "#ffffff", .45)))
        d.ellipse(bbox(c, c + R * .02, R * .68), fill=rgb(lerp_color(color, "#ffffff", .86)))
        d.ellipse(bbox(c - R * .5, c - R * .58, R * .17), fill=(255, 255, 255, 215))
        return im.resize((size, size), RESAMPLE)

    FISH_STYLES = [("#fb923c", "#fff7ed", True), ("#38bdf8", "#facc15", False), ("#facc15", "#f97316", False),
                   ("#a78bfa", "#f0abfc", False), ("#34d399", "#064e3b", True)]
    JELLY_STYLES = ["#f0abfc", "#67e8f9", "#fda4af"]
    SPRITE_KINDS = ([("fish", i) for i in range(len(FISH_STYLES))] * 2 + [("jelly", i) for i in range(len(JELLY_STYLES))]
                    + [("turtle", 0), ("shark", 0)])

    def make_sprite_frames(kind, variant, n=8):
        out = []
        for i in range(n):
            ph = 2 * math.pi * i / n
            if kind == "fish":
                c, a, st = FISH_STYLES[variant]
                out.append(sprite_fish(c, a, ph, st))
            elif kind == "jelly":
                out.append(sprite_jelly(JELLY_STYLES[variant], ph))
            elif kind == "turtle":
                out.append(sprite_turtle(ph))
            else:
                out.append(sprite_shark(ph))
        return out


# ======================================================================
#  SUARA
# ======================================================================
SOUNDS = {
    "click": [(900, 25)],
    "tick": [(600, 20)],
    "dice": [(500, 30), (700, 30), (600, 30), (800, 40)],
    "step": [(660, 20)],
    "correct": [(784, 90), (988, 90), (1319, 170)],
    "wrong": [(300, 170), (220, 280)],
    "ladder": [(523, 70), (659, 70), (784, 70), (1047, 130)],
    "snake": [(784, 70), (659, 70), (523, 70), (392, 150)],
    "win": [(523, 120), (659, 120), (784, 120), (1047, 260), (784, 110), (1047, 380)],
}


class SoundManager:
    """Memutar nada lewat thread khusus agar GUI tidak macet."""

    def __init__(self):
        self.enabled = True
        self.ok = winsound is not None
        self.q = queue.Queue()
        if self.ok:
            threading.Thread(target=self._worker, daemon=True).start()

    def _worker(self):
        while True:
            seq = self.q.get()
            for freq, dur in seq:
                if not self.enabled:
                    break
                try:
                    winsound.Beep(int(freq), int(dur))
                except Exception:
                    break

    def play(self, name, force=False):
        if not self.ok or not (self.enabled or force):
            return
        limit = 1 if name in ("step", "tick", "click") else 4
        if self.q.qsize() < limit:
            self.q.put(SOUNDS[name])


SOUND = SoundManager()


# ======================================================================
#  BANK SOAL   (tingkat, soal, jawaban benar, [3 jawaban salah])
#  E = Easy, M = Medium, H = Hard, P = PJOK
# ======================================================================
MATH = [
    ("E", "25 + 38 = ?", "63", ["53", "73", "62"]),
    ("E", "90 − 47 = ?", "43", ["53", "47", "37"]),
    ("E", "6 × 7 = ?", "42", ["48", "36", "49"]),
    ("E", "56 ÷ 8 = ?", "7", ["6", "8", "9"]),
    ("E", "120 + 235 = ?", "355", ["345", "365", "455"]),
    ("E", "8 × 9 = ?", "72", ["63", "81", "64"]),
    ("E", "100 − 64 = ?", "36", ["46", "34", "44"]),
    ("E", "45 ÷ 5 = ?", "9", ["8", "7", "10"]),
    ("E", "Berapakah 1/2 dari 20?", "10", ["5", "20", "40"]),
    ("E", "Bangun datar yang memiliki 3 sisi disebut ...", "Segitiga", ["Persegi", "Lingkaran", "Trapesium"]),
    ("E", "Berapa banyak sisi pada bangun datar persegi?", "4", ["3", "5", "6"]),
    ("E", "15 + 27 + 8 = ?", "50", ["52", "48", "60"]),
    ("E", "9 × 5 = ?", "45", ["54", "40", "35"]),
    ("E", "Manakah yang merupakan bilangan genap?", "12", ["7", "15", "21"]),
    ("E", "1/4 + 1/4 = ?", "1/2", ["1/8", "1/4", "2/3"]),
    ("E", "10% dari 50 adalah ...", "5", ["10", "15", "0,5"]),
    ("E", "Keliling persegi dengan sisi 5 cm adalah ...", "20 cm", ["10 cm", "25 cm", "15 cm"]),
    ("E", "3 × 12 = ?", "36", ["33", "34", "42"]),
    ("E", "Berapakah 4 × 6 = ?", "24", ["28", "20", "26"]),
    ("E", "100 + 200 + 300 = ?", "600", ["500", "700", "650"]),
    ("E", "72 ÷ 9 = ?", "8", ["7", "9", "6"]),
    ("E", "Bilangan yang lebih besar dari 50 dan kurang dari 53 adalah ...", "51", ["49", "55", "60"]),
    ("E", "Berapakah 5 lusin butir telur?", "60", ["50", "55", "65"]),
    ("E", "Bangun datar yang keempat sisinya sama panjang adalah ...", "Persegi", ["Segitiga", "Trapesium", "Jajargenjang"]),
    ("E", "9 + 9 + 9 = ?", "27", ["24", "30", "18"]),
    ("E", "15 × 2 = ?", "30", ["25", "35", "20"]),
    ("E", "Berapakah hasil 1 + 2 + 3 + 4 + 5 = ?", "15", ["10", "20", "12"]),
    ("E", "Jam menunjukkan pukul 07.00. 3 jam kemudian pukul ...", "10.00", ["09.00", "11.00", "08.00"]),
    ("E", "Panjang pensil 12 cm, dipotong menjadi 3 bagian sama panjang. Tiap bagian ...", "4 cm", ["3 cm", "6 cm", "9 cm"]),
    ("E", "7 × 8 = ?", "56", ["48", "64", "54"]),
    ("E", "Berapakah 1 jam + 30 menit = ... menit?", "90 menit", ["60 menit", "120 menit", "70 menit"]),
    ("E", "5 × 5 + 5 = ?", "30", ["25", "35", "20"]),
    ("E", "Bilangan yang merupakan kelipatan 4 adalah ...", "16", ["10", "14", "18"]),
    ("E", "Berapakah sisi pada kubus?", "6", ["4", "8", "12"]),
    ("E", "Rina punya 20 permen, diberi 10 lagi. Total permen Rina ...", "30", ["25", "35", "40"]),
    ("M", "144 ÷ 12 = ?", "12", ["11", "14", "13"]),
    ("M", "25 × 14 = ?", "350", ["300", "375", "325"]),
    ("M", "3/4 + 1/4 = ?", "1", ["3/8", "1/2", "2"]),
    ("M", "20% dari 150 adalah ...", "30", ["20", "25", "35"]),
    ("M", "Luas persegi panjang dengan panjang 12 cm dan lebar 5 cm adalah ...", "60 cm²", ["34 cm²", "17 cm²", "65 cm²"]),
    ("M", "Keliling persegi panjang dengan panjang 9 cm dan lebar 6 cm adalah ...", "30 cm", ["15 cm", "54 cm", "36 cm"]),
    ("M", "1/2 + 1/3 = ?", "5/6", ["2/5", "3/5", "1/6"]),
    ("M", "500 − 237 = ?", "263", ["273", "253", "363"]),
    ("M", "18 × 15 = ?", "270", ["260", "280", "250"]),
    ("M", "Hasil dari (8 + 4) × 3 adalah ...", "36", ["20", "32", "24"]),
    ("M", "75% dari 200 adalah ...", "150", ["125", "175", "100"]),
    ("M", "Luas segitiga dengan alas 10 cm dan tinggi 6 cm adalah ...", "30 cm²", ["60 cm²", "16 cm²", "36 cm²"]),
    ("M", "2.400 ÷ 8 = ?", "300", ["30", "320", "350"]),
    ("M", "0,5 + 0,25 = ?", "0,75", ["0,30", "0,55", "0,70"]),
    ("M", "FPB dari 12 dan 18 adalah ...", "6", ["3", "9", "36"]),
    ("M", "KPK dari 4 dan 6 adalah ...", "12", ["24", "10", "2"]),
    ("M", "Hasil dari 7² adalah ...", "49", ["14", "21", "56"]),
    ("M", "3/5 dari 40 adalah ...", "24", ["12", "16", "32"]),
    ("M", "125 × 8 = ?", "1000", ["900", "1100", "100"]),
    ("M", "Hasil dari 2³ adalah ...", "8", ["6", "9", "16"]),
    ("M", "Sudut yang besarnya 90° disebut sudut ...", "Siku-siku", ["Lancip", "Tumpul", "Refleks"]),
    ("M", "Volume kubus dengan rusuk 4 cm adalah ...", "64 cm³", ["16 cm³", "32 cm³", "48 cm³"]),
    ("M", "Bilangan prima antara 10 dan 20 adalah 11, 13, 17, dan ...", "19", ["15", "18", "21"]),
    ("M", "1 jam 45 menit = ... menit", "105 menit", ["100 menit", "85 menit", "115 menit"]),
    ("M", "Rata-rata dari 6, 8, 10, dan 12 adalah ...", "9", ["8", "10", "11"]),
    ("M", "25% dari 80 adalah ...", "20", ["15", "25", "10"]),
    ("M", "Hasil dari 6 + 4 × 3 adalah ...", "18", ["30", "12", "22"]),
    ("M", "Jari-jari lingkaran 7 cm, kelilingnya (π = 22/7) adalah ...", "44 cm", ["22 cm", "154 cm", "88 cm"]),
    ("M", "Hasil dari 1.000 − 387 = ?", "613", ["623", "513", "713"]),
    ("H", "15 × 24 − 120 = ?", "240", ["360", "220", "200"]),
    ("H", "Luas lingkaran berjari-jari 7 cm (π = 22/7) adalah ...", "154 cm²", ["44 cm²", "308 cm²", "49 cm²"]),
    ("H", "Keliling lingkaran berdiameter 14 cm (π = 22/7) adalah ...", "44 cm", ["88 cm", "154 cm", "22 cm"]),
    ("H", "2/3 × 9/4 = ?", "3/2", ["6/7", "1/2", "11/12"]),
    ("H", "5/6 − 1/3 = ?", "1/2", ["4/3", "1/3", "2/3"]),
    ("H", "Harga 5 buku Rp37.500. Harga 1 buku adalah ...", "Rp7.500", ["Rp7.000", "Rp8.500", "Rp6.500"]),
    ("H", "35% dari 240 adalah ...", "84", ["72", "96", "80"]),
    ("H", "Luas jajargenjang dengan alas 14 cm dan tinggi 9 cm adalah ...", "126 cm²", ["63 cm²", "46 cm²", "140 cm²"]),
    ("H", "Luas trapesium dengan sisi sejajar 8 cm dan 12 cm, tinggi 5 cm adalah ...", "50 cm²", ["100 cm²", "40 cm²", "60 cm²"]),
    ("H", "12 + 6 × 4 − 10 ÷ 2 = ?", "31", ["67", "41", "26"]),
    ("H", "-8 + 15 = ?", "7", ["-7", "23", "-23"]),
    ("H", "Akar kuadrat dari 144 (√144) adalah ...", "12", ["14", "72", "11"]),
    ("H", "0,4 × 0,5 = ?", "0,2", ["2", "0,02", "0,9"]),
    ("H", "Motor melaju 60 km/jam selama 2,5 jam. Jarak tempuhnya ...", "150 km", ["120 km", "130 km", "180 km"]),
    ("H", "Harga Rp250.000 didiskon 20%. Uang yang harus dibayar ...", "Rp200.000", ["Rp230.000", "Rp50.000", "Rp150.000"]),
    ("H", "2⁵ = ?", "32", ["10", "25", "64"]),
    ("H", "Volume balok dengan panjang 10 cm, lebar 5 cm, dan tinggi 4 cm adalah ...", "200 cm³", ["100 cm³", "50 cm³", "19 cm³"]),
    ("H", "Hasil dari 3 × (4 + 5)² = ?", "243", ["81", "27", "108"]),
    ("H", "Luas permukaan kubus dengan rusuk 6 cm adalah ...", "216 cm²", ["36 cm²", "72 cm²", "196 cm²"]),
    ("H", "Jika x + 5 = 12, maka nilai x adalah ...", "7", ["5", "8", "17"]),
    ("H", "Hasil dari 0,25 × 0,4 = ?", "0,1", ["0,65", "0,01", "1"]),
    ("H", "Sebuah motor menempuh 180 km dalam 3 jam. Kecepatan rata-ratanya ...", "60 km/jam", ["54 km/jam", "75 km/jam", "45 km/jam"]),
    ("H", "Sisi sebuah persegi diperbesar 3 kali. Luasnya menjadi ... kali semula.", "9", ["3", "6", "27"]),
    ("H", "Volume tabung berjari-jari 7 cm dan tinggi 10 cm (π = 22/7) adalah ...", "1540 cm³", ["220 cm³", "770 cm³", "440 cm³"]),
    ("H", "Hasil dari −5 × −4 = ?", "20", ["−20", "9", "−9"]),
    ("H", "5! (5 faktorial) = ?", "120", ["25", "60", "100"]),
    ("H", "KPK dari 6, 8, dan 12 adalah ...", "24", ["12", "48", "72"]),
    ("H", "FPB dari 24 dan 36 adalah ...", "12", ["6", "8", "4"]),
    ("H", "Hasil dari (1/2 + 1/4) ÷ 1/8 = ?", "6", ["2", "3/8", "8"]),
    ("H", "Sebuah barang dibeli Rp80.000, dijual Rp100.000. Keuntungan adalah ...", "25%", ["20%", "30%", "Rp20.000"]),
    ("E", "5 + 7 = ?", "12", ["10", "11", "13"]),
    ("E", "9 − 4 = ?", "5", ["4", "6", "3"]),
    ("E", "4 × 4 = ?", "16", ["12", "20", "14"]),
    ("E", "20 ÷ 5 = ?", "4", ["3", "5", "6"]),
    ("E", "13 + 6 = ?", "19", ["17", "18", "20"]),
    ("E", "15 − 8 = ?", "7", ["6", "8", "9"]),
    ("E", "3 × 9 = ?", "27", ["24", "28", "21"]),
    ("E", "27 ÷ 3 = ?", "9", ["8", "7", "6"]),
    ("E", "11 + 11 = ?", "22", ["20", "21", "24"]),
    ("E", "30 − 12 = ?", "18", ["16", "20", "22"]),
    ("E", "6 × 6 = ?", "36", ["30", "42", "32"]),
    ("E", "48 ÷ 6 = ?", "8", ["7", "9", "6"]),
    ("E", "Hasil 7 + 8 = ?", "15", ["13", "14", "16"]),
    ("E", "20 + 30 + 40 = ?", "90", ["80", "100", "70"]),
    ("E", "100 − 25 = ?", "75", ["65", "85", "70"]),
    ("E", "5 × 10 = ?", "50", ["40", "60", "45"]),
    ("E", "Manakah bilangan ganjil?", "7", ["4", "8", "10"]),
    ("E", "10 × 10 = ?", "100", ["90", "110", "101"]),
    ("E", "1 jam = ... menit", "60 menit", ["30 menit", "100 menit", "50 menit"]),
    ("E", "1 minggu = ... hari", "7 hari", ["5 hari", "6 hari", "10 hari"]),
    ("E", "1 tahun = ... bulan", "12 bulan", ["10 bulan", "11 bulan", "13 bulan"]),
    ("E", "Lima belas ditulis angka ...", "15", ["50", "25", "105"]),
    ("E", "Tiga puluh enam ditulis angka ...", "36", ["26", "46", "63"]),
    ("E", "Hasil 4 + 5 + 6 = ?", "15", ["12", "13", "16"]),
    ("E", "Sebuah kantong berisi 12 permen. Dimakan 5. Sisanya ...", "7", ["6", "8", "5"]),
    ("E", "Setengah dari 18 adalah ...", "9", ["6", "12", "8"]),
    ("E", "Seperempat dari 16 adalah ...", "4", ["2", "8", "6"]),
    ("E", "Pukul 09.00 ditambah 2 jam menjadi pukul ...", "11.00", ["10.00", "12.00", "07.00"]),
    ("E", "Panjang meja 2 meter = ... cm", "200 cm", ["100 cm", "20 cm", "2000 cm"]),
    ("E", "Bangun datar tak memiliki sudut adalah ...", "Lingkaran", ["Persegi", "Segitiga", "Trapesium"]),
    ("E", "10 + 0 = ?", "10", ["0", "1", "11"]),
    ("E", "Bilangan antara 25 dan 28 adalah ...", "26 dan 27", ["24 dan 29", "29 dan 30", "30 saja"]),
    ("E", "Angka 5 pada 548 berada di nilai tempat ...", "Ratusan", ["Puluhan", "Satuan", "Ribuan"]),
    ("E", "1 lusin = ... buah", "12 buah", ["10 buah", "6 buah", "15 buah"]),
    ("E", "Hasil 5 × 5 − 5 = ?", "20", ["15", "25", "10"]),
    ("E", "Sebuah segitiga memiliki jumlah sudut ...", "180°", ["90°", "270°", "360°"]),
    ("M", "Hasil dari 7 × 8 + 4 = ?", "60", ["52", "56", "44"]),
    ("M", "1/3 + 1/6 = ?", "1/2", ["1/9", "2/9", "1/3"]),
    ("M", "5/8 dari 64 adalah ...", "40", ["32", "48", "8"]),
    ("M", "Sudut yang besarnya lebih dari 90° namun kurang dari 180° disebut sudut ...", "Tumpul", ["Lancip", "Siku-siku", "Refleks"]),
    ("M", "Hasil dari 2 × 9 − 6 = ?", "12", ["15", "21", "6"]),
    ("M", "Volume kubus berusuk 5 cm adalah ...", "125 cm³", ["25 cm³", "75 cm³", "150 cm³"]),
    ("M", "Hasil 240 ÷ 6 = ?", "40", ["30", "50", "60"]),
    ("M", "Keliling persegi panjang p=8 cm, l=3 cm adalah ...", "22 cm", ["11 cm", "24 cm", "11 cm²"]),
    ("M", "Luas lingkaran dengan jari-jari 14 cm (π = 22/7) adalah ...", "616 cm²", ["88 cm²", "154 cm²", "308 cm²"]),
    ("M", "Hasil dari 3² × 4 = ?", "36", ["12", "24", "18"]),
    ("M", "Sudut pada segitiga sama sisi adalah ...", "60°", ["45°", "90°", "30°"]),
    ("M", "Hasil dari (15 + 5) ÷ 4 = ?", "5", ["10", "4", "3"]),
    ("M", "Hasil dari 7 × 12 = ?", "84", ["74", "88", "78"]),
    ("M", "45% dari 200 adalah ...", "90", ["80", "100", "85"]),
    ("M", "Sisa dari 17 ÷ 5 adalah ...", "2", ["1", "3", "0"]),
    ("M", "Hasil dari 5⁴ = ?", "625", ["125", "25", "100"]),
    ("M", "Bilangan prima pertama adalah ...", "2", ["1", "3", "5"]),
    ("M", "Sudut yang besarnya 180° disebut sudut ...", "Lurus", ["Siku-siku", "Tumpul", "Refleks"]),
    ("M", "Hasil dari 12 × 12 = ?", "144", ["124", "164", "112"]),
    ("M", "Hasil dari 1000 ÷ 25 = ?", "40", ["25", "50", "100"]),
    ("M", "Hasil dari 6 + 2 × 5 = ?", "16", ["40", "60", "20"]),
    ("M", "Hasil dari 4² + 3² = ?", "25", ["12", "49", "7"]),
    ("M", "Hasil dari 1,5 × 6 = ?", "9", ["6", "7,5", "8"]),
    ("M", "Hasil dari 2,4 ÷ 0,6 = ?", "4", ["3", "5", "2"]),
    ("M", "Hasil dari 9/2 ÷ 3/4 = ?", "6", ["2/3", "3/8", "8/3"]),
    ("M", "Hasil dari 0,75 + 0,25 = ?", "1", ["1,5", "0,5", "0,8"]),
    ("H", "Hasil dari √81 + √36 = ?", "15", ["9", "27", "12"]),
    ("H", "Hasil dari (3 + 5) × (8 − 4) = ?", "32", ["40", "12", "24"]),
    ("H", "Luas trapesium dengan sisi sejajar 10 cm dan 14 cm, tinggi 6 cm adalah ...", "72 cm²", ["144 cm²", "60 cm²", "84 cm²"]),
    ("H", "Hasil dari 4! / 2! = ?", "12", ["2", "8", "6"]),
    ("H", "Hasil dari 5² × 2³ = ?", "200", ["100", "50", "1000"]),
    ("H", "Hasil dari log₁₀ 1000 = ?", "3", ["2", "10", "100"]),
    ("H", "Hasil dari 12² − 5² = ?", "119", ["144", "169", "95"]),
    ("H", "Jika 3x + 9 = 27, maka nilai x adalah ...", "6", ["5", "9", "12"]),
    ("H", "Hasil dari 0,4 × 0,4 + 0,2 = ?", "0,36", ["0,18", "0,22", "0,2"]),
    ("H", "Hasil dari 25% + 0,5 = ?", "0,75", ["0,3", "0,5", "0,25"]),
    ("H", "Keliling lingkaran dengan jari-jari 21 cm (π = 22/7) adalah ...", "132 cm", ["66 cm", "264 cm", "44 cm"]),
    ("H", "Hasil dari (2/3) ÷ (4/9) = ?", "3/2", ["8/27", "1/2", "2/3"]),
    ("H", "Sebuah kerucut berjari-jari 7 cm dan tinggi 24 cm. Volumenya (π = 22/7) ...", "1232 cm³", ["616 cm³", "308 cm³", "462 cm³"]),
    ("H", "Hasil dari 5⁰ = ?", "1", ["0", "5", "10"]),
    ("H", "Hasil dari √(144 ÷ 4) = ?", "6", ["3", "9", "12"]),
    ("H", "Hasil dari 7 × 7 + 7 × 7 = ?", "98", ["49", "196", "77"]),
    ("H", "Volume prisma segitiga sisi 6 cm tinggi 10 cm adalah ...", "180 cm³", ["60 cm³", "120 cm³", "90 cm³"]),
    ("H", "Hasil dari sin 30° = ?", "0,5", ["0,866", "1", "0,707"]),
    ("H", "Hasil dari cos 60° = ?", "0,5", ["0,866", "1", "0,707"]),
    ("H", "Hasil dari tan 45° = ?", "1", ["0,5", "1,732", "0,866"]),
    ("H", "Hasil dari 12 × 12 × 12 = ?", "1728", ["144", "36", "172"]),
    ("H", "Hasil dari 2/5 + 3/10 = ?", "7/10", ["5/15", "1/2", "1/3"]),
    ("H", "Hasil dari 1,2 × 1,2 = ?", "1,44", ["1,4", "2,4", "1,2"]),
    ("H", "Sebuah tabung berjari-jari 14 cm dan tinggi 5 cm (π = 22/7). Volumenya ...", "3080 cm³", ["440 cm³", "616 cm³", "1540 cm³"]),
]

PJOK = [
    ("P", "Berapa jumlah pemain sepak bola dalam satu tim yang berada di lapangan?", "11 orang", ["9 orang", "10 orang", "12 orang"]),
    ("P", "Berapa jumlah pemain bola voli dalam satu tim yang berada di lapangan?", "6 orang", ["5 orang", "7 orang", "11 orang"]),
    ("P", "Berapa jumlah pemain bola basket dalam satu tim yang berada di lapangan?", "5 orang", ["6 orang", "7 orang", "11 orang"]),
    ("P", "Alat yang digunakan untuk memukul kok pada permainan bulu tangkis adalah ...", "Raket", ["Bat", "Stik", "Pemukul kasti"]),
    ("P", "Tembakan biasa di dalam garis tiga angka pada bola basket bernilai ...", "2 poin", ["1 poin", "3 poin", "4 poin"]),
    ("P", "Lemparan bebas (free throw) pada bola basket bernilai ...", "1 poin", ["2 poin", "3 poin", "4 poin"]),
    ("P", "Pemain sepak bola yang boleh memegang bola dengan tangan di area penalti adalah ...", "Penjaga gawang", ["Penyerang", "Bek", "Gelandang"]),
    ("P", "Servis bola voli dilakukan dari ...", "Belakang garis akhir lapangan", ["Garis tengah", "Garis serang", "Samping net"]),
    ("P", "Lari jarak pendek disebut juga ...", "Sprint", ["Maraton", "Estafet", "Lari gawang"]),
    ("P", "Pada lari estafet, benda yang diserahkan antar pelari adalah ...", "Tongkat (baton)", ["Bola", "Bendera", "Tali"]),
    ("P", "Pada lompat jauh, pelompat bertumpu pada ...", "Papan tumpu", ["Matras", "Tiang", "Garis finis"]),
    ("P", "Nomor atletik yang menggunakan bola besi berat adalah ...", "Tolak peluru", ["Lempar lembing", "Lompat tinggi", "Lari gawang"]),
    ("P", "Gerakan senam lantai berguling ke depan dengan tumpuan tengkuk disebut ...", "Guling depan", ["Guling belakang", "Meroda", "Kayang"]),
    ("P", "Gerakan senam lantai yang memutar badan ke samping seperti roda dengan bertumpu tangan dan kaki bergantian disebut ...", "Meroda", ["Kayang", "Guling depan", "Berdiri lilin"]),
    ("P", "Gaya renang tengkurap dengan lengan bergerak bergantian dan kaki naik turun adalah ...", "Gaya bebas", ["Gaya dada", "Gaya kupu-kupu", "Gaya punggung"]),
    ("P", "Tujuan melakukan pemanasan sebelum olahraga adalah ...", "Menyiapkan tubuh dan mencegah cedera", ["Membuat tubuh lelah", "Membuat mengantuk", "Menambah rasa lapar"]),
    ("P", "Pendinginan sebaiknya dilakukan ...", "Setelah berolahraga", ["Sebelum berolahraga", "Saat makan", "Sebelum tidur saja"]),
    ("P", "Zat gizi yang menjadi sumber energi utama bagi tubuh adalah ...", "Karbohidrat", ["Vitamin", "Air", "Mineral"]),
    ("P", "Menyikat gigi sebaiknya dilakukan minimal ...", "2 kali sehari", ["1 kali sehari", "4 kali sehari", "Tidak perlu"]),
    ("P", "Waktu tidur yang cukup untuk anak usia sekolah dasar adalah sekitar ...", "9–11 jam", ["3–4 jam", "5–6 jam", "14–16 jam"]),
    ("P", "Sebaiknya minum air putih sedikitnya ... setiap hari.", "8 gelas", ["2 gelas", "3 gelas", "1 gelas"]),
    ("P", "Sikap jujur dan menerima kekalahan dengan lapang dada disebut ...", "Sportivitas", ["Egois", "Curang", "Sombong"]),
    ("P", "Kartu kuning dalam sepak bola berarti ...", "Peringatan kepada pemain", ["Pemain langsung dikeluarkan", "Terjadi gol", "Pergantian pemain"]),
    ("P", "Kartu merah dalam sepak bola berarti ...", "Pemain dikeluarkan dari lapangan", ["Peringatan pertama", "Waktu tambahan", "Pergantian pemain"]),
    ("P", "Lama pertandingan sepak bola resmi orang dewasa adalah ...", "2 × 45 menit", ["2 × 30 menit", "4 × 15 menit", "2 × 60 menit"]),
    ("P", "Dalam bola voli, satu tim boleh menyentuh bola paling banyak ... kali sebelum bola ke seberang.", "3 kali", ["2 kali", "4 kali", "5 kali"]),
    ("P", "Perputaran posisi pemain bola voli bergerak ...", "Searah jarum jam", ["Berlawanan arah jarum jam", "Acak", "Selalu ke belakang"]),
    ("P", "Gerakan memantulkan dan membawa bola sambil bergerak dalam bola basket disebut ...", "Dribble (menggiring)", ["Passing", "Smash", "Servis"]),
    ("P", "Tinggi ring bola basket dari lantai adalah ...", "3,05 meter", ["2,05 meter", "2,50 meter", "3,50 meter"]),
    ("P", "Bola kecil berbulu yang dipukul pada permainan bulu tangkis disebut ...", "Shuttlecock (kok)", ["Puck", "Baton", "Bola kasti"]),
    ("P", "Pukulan keras dari atas yang menukik ke lapangan lawan dalam bulu tangkis disebut ...", "Smash", ["Lob", "Dribble", "Servis"]),
    ("P", "Pertandingan bulu tangkis ganda dimainkan oleh berapa pemain?", "4 pemain", ["2 pemain", "3 pemain", "6 pemain"]),
    ("P", "Satu gim bulu tangkis dimenangkan dengan mencapai ... poin.", "21 poin", ["15 poin", "11 poin", "25 poin"]),
    ("P", "Nomor atletik yang melompati mistar dengan bantuan tongkat panjang adalah ...", "Lompat galah", ["Lompat jauh", "Lompat jangkit", "Lompat tali"]),
    ("P", "Lari jarak jauh yang menempuh sekitar 42 km disebut ...", "Maraton", ["Lari 100 meter", "Estafet", "Sprint"]),
    ("P", "Start yang digunakan pada lari jarak pendek adalah ...", "Start jongkok", ["Start berdiri", "Start duduk", "Start tidur"]),
    ("P", "Latihan push-up terutama melatih kekuatan otot ...", "Lengan dan dada", ["Betis", "Punggung kaki", "Jari tangan"]),
    ("P", "Latihan sit-up terutama melatih otot ...", "Perut", ["Lengan", "Betis", "Leher"]),
    ("P", "Berlari mengelilingi lapangan secara teratur melatih ...", "Daya tahan jantung dan paru-paru", ["Kekuatan lengan", "Ketepatan melempar", "Kecepatan menulis"]),
    ("P", "Latihan peregangan (stretching) bertujuan melatih ...", "Kelenturan", ["Kecepatan", "Daya ledak", "Ketepatan"]),
    ("P", "Sebelum berenang, kita harus ...", "Melakukan pemanasan", ["Makan sampai kenyang", "Langsung melompat ke kolam", "Tidur siang"]),
    ("P", "Alat bantu keselamatan bagi pemula yang belajar berenang adalah ...", "Pelampung", ["Raket", "Sepatu bola", "Bola"]),
    ("P", "Gaya renang dengan gerakan kaki seperti katak adalah ...", "Gaya dada", ["Gaya bebas", "Gaya punggung", "Gaya kupu-kupu"]),
    ("P", "Cara yang benar mencuci tangan agar bersih adalah dengan ...", "Sabun dan air mengalir", ["Air kotor", "Pasir saja", "Tisu kering saja"]),
    ("P", "Contoh makanan sumber protein hewani adalah ...", "Telur", ["Nasi", "Apel", "Bayam"]),
    ("P", "Sayur dan buah banyak mengandung ...", "Vitamin dan mineral", ["Permen", "Minuman bersoda", "Gorengan"]),
    ("P", "Denyut nadi dapat dihitung di ...", "Pergelangan tangan", ["Lutut", "Mata kaki", "Siku bagian luar"]),
    ("P", "Pertolongan pertama pada luka kecil adalah ...", "Mencuci luka dengan air bersih lalu menutupnya", ["Menaburi garam", "Membiarkannya kotor", "Menggosok dengan pasir"]),
    ("P", "Lemparan ke dalam (throw-in) pada sepak bola dilakukan dengan ...", "Dua tangan dari atas kepala", ["Satu tangan dari bawah", "Ditendang", "Dengan kepala"]),
    ("P", "Tendangan sudut diberikan jika ...", "Bola keluar garis gawang setelah disentuh pemain bertahan", ["Bola keluar garis samping", "Terjadi pelanggaran di tengah lapangan", "Bola menyentuh wasit"]),
    ("P", "Mana yang termasuk pelanggaran dalam bola voli?", "Menyentuh net saat bola dalam permainan", ["Melakukan servis dari belakang garis", "Melakukan blok", "Melakukan umpan atas"]),
    ("P", "Berlari sambil membawa bola tanpa menggiring dalam bola basket disebut ...", "Travelling", ["Rebound", "Shooting", "Lay-up"]),
    ("P", "Olahraga yang menggunakan shuttlecock adalah ...", "Bulu tangkis", ["Tenis meja", "Bola voli", "Rounders"]),
    ("P", "Lapangan sepak bola berbentuk ...", "Persegi panjang", ["Lingkaran", "Segitiga", "Trapesium"]),
    ("P", "Pemain yang bertugas menjaga gawang pada permainan sepak bola adalah ...", "Kiper", ["Libero", "Striker", "Gelandang"]),
    ("P", "Jumlah wasit dalam pertandingan sepak bola resmi adalah ...", "1 orang", ["2 orang", "3 orang", "4 orang"]),
    ("P", "Sepak bola masuk ke Indonesia dibawa oleh bangsa ...", "Belanda", ["Inggris", "Portugis", "Spanyol"]),
    ("P", "Pertandingan sepak bola terdiri dari 2 babak, masing-masing ...", "45 menit", ["30 menit", "60 menit", "20 menit"]),
    ("P", "Bola voli ditemukan oleh orang Amerika bernama ...", "William G. Morgan", ["James Naismith", "Pierre de Coubertin", "Thomas Arnold"]),
    ("P", "Pemain yang menjadi pengumpan utama dalam bola voli adalah ...", "Setter", ["Libero", "Spiker", "Blocker"]),
    ("P", "Pemain bertahan khusus menerima servis lawan dalam bola voli disebut ...", "Libero", ["Setter", "Spiker", "Kapten"]),
    ("P", "Bola basket ditemukan oleh ...", "James Naismith", ["William Morgan", "Pierre de Coubertin", "Luther Gulick"]),
    ("P", "Tinggi ring basket untuk pemain putri adalah ...", "3,05 meter", ["2,75 meter", "2,50 meter", "3,20 meter"]),
    ("P", "Pemain yang bertugas memasukkan bola ke keranjang lawan dalam basket adalah ...", "Shooter", ["Passer", "Defender", "Referee"]),
    ("P", "Dalam basket, setiap tim diberi waktu timeout sebanyak ...", "5 kali", ["3 kali", "2 kali", "4 kali"]),
    ("P", "Pergantian pemain dalam bola basket boleh dilakukan ...", "Setiap saat saat bola mati", ["Hanya saat babak istirahat", "Tidak boleh sama sekali", "Hanya saat pemain cedera"]),
    ("P", "Lapangan tenis meja berbentuk ...", "Persegi panjang", ["Bujur sangkar", "Lingkaran", "Segitiga"]),
    ("P", "Alat pemukul dalam tenis meja disebut ...", "Bet", ["Raket", "Tongkat", "Stick"]),
    ("P", "Sebuah set dalam tenis meja umumnya dimainkan sampai ... poin.", "11 poin", ["5 poin", "15 poin", "21 poin"]),
    ("P", "Olahraga renang yang dilakukan telentang disebut gaya ...", "Gaya punggung", ["Gaya bebas", "Gaya dada", "Gaya kupu-kupu"]),
    ("P", "Nomor renang yang menempuh jarak 100 meter dengan empat gaya secara bergantian adalah ...", "Gaya ganti estafet", ["Individu medley", "Gaya bebas", "Renang sprint"]),
    ("P", "Pakaian khusus renang bagi atlet wanita disebut ...", "Swimsuit", ["Baju biasa", "Handuk", "Jaket"]),
    ("P", "Gaya lari jarak menengah (800 m – 1500 m) mengutamakan ...", "Kecepatan dan daya tahan", ["Hanya kecepatan", "Hanya kekuatan", "Hanya kelenturan"]),
    ("P", "Alat yang dilempar pada nomor lempar lembing adalah ...", "Lembing", ["Cakram", "Peluru", "Tongkat"]),
    ("P", "Alat berbentuk bola besi yang didorong pada tolak peluru adalah ...", "Peluru", ["Cakram", "Martil", "Lembing"]),
    ("P", "Nomor atletik yang melemparkan cakram adalah ...", "Lempar cakram", ["Tolak peluru", "Lompat jauh", "Lompat tinggi"]),
    ("P", "Pada lompat jauh, terdapat tiga gaya yaitu jongkok, melayang, dan ...", "Berjalan di udara", ["Mendarat dua kaki", "Gantung", "Kayang"]),
    ("P", "Pada lompat tinggi, alat yang dilompati disebut ...", "Mistar", ["Tiang", "Batu", "Tali"]),
    ("P", "Senam yang dilakukan di lantai disebut ...", "Senam lantai", ["Senam irama", "Senam perkakas", "Senam pagi"]),
    ("P", "Sikap kayang melatih kelenturan otot ...", "Perut dan punggung", ["Lengan dan kaki", "Leher saja", "Jari saja"]),
    ("P", "Sikap lilin dalam senam lantai adalah ...", "Mengangkat kedua kaki ke atas dengan tumpuan bahu", ["Berdiri dengan satu kaki", "Berguling ke depan", "Berputar penuh"]),
    ("P", "Cara melompat di atas peti lantai pada senam adalah ...", "Loncat kangkang atau loncat jongkok", ["Berjalan pelan", "Menggelinding", "Berputar"]),
    ("P", "Olahraga beladiri dari Korea yang memakai tendangan adalah ...", "Taekwondo", ["Karate", "Judo", "Pencak silat"]),
    ("P", "Beladiri asli dari Indonesia adalah ...", "Pencak silat", ["Taekwondo", "Judo", "Kungfu"]),
    ("P", "Beladiri yang berasal dari Jepang dan menggunakan lemparan adalah ...", "Judo", ["Karate", "Taekwondo", "Silat"]),
    ("P", "Olahraga yang mengombinasikan gerakan tangan, kaki, dan pernapasan dalam air adalah ...", "Renang", ["Lari", "Sepak bola", "Voli"]),
    ("P", "Cara mengencangkan otot dengan gerakan ritmis tanpa alat dikenal sebagai ...", "Senam aerobik", ["Angkat beban", "Lari cepat", "Push-up"]),
    ("P", "Sikap tubuh yang benar saat berlari adalah ...", "Badan sedikit condong ke depan", ["Membungkuk penuh", "Menoleh terus", "Tegak lurus kaku"]),
    ("P", "Latihan pull-up melatih kekuatan otot ...", "Lengan dan punggung", ["Perut", "Betis", "Leher"]),
    ("P", "Latihan back-up melatih kekuatan otot ...", "Punggung", ["Perut", "Lengan", "Kaki"]),
    ("P", "Latihan squat jump melatih kekuatan otot ...", "Tungkai dan kaki", ["Lengan", "Leher", "Perut"]),
    ("P", "Olahraga yang memakai topeng khusus, sarung tangan, dan sepatu sungguhan adalah ...", "Anggar", ["Tinju", "Panjat tebing", "Renang"]),
    ("P", "Pada permainan kasti, alat pemukul disebut ...", "Tongkat pemukul", ["Raket", "Bet", "Stick"]),
    ("P", "Dalam permainan rounders, pemain yang memukul bola disebut ...", "Batter", ["Pitcher", "Catcher", "Fielder"]),
    ("P", "Lapangan panjat tebing buatan disebut ...", "Wall climbing", ["Track", "Court", "Field"]),
    ("P", "Olahraga sepeda yang ditarik motor disebut ...", "Sepeda motor paced", ["BMX", "Road race", "Mountain bike"]),
    ("P", "Sebelum berolahraga, detak jantung yang baik adalah ...", "Normal (60–100 kali/menit)", ["Sangat cepat", "Sangat lambat", "Tidak terdeteksi"]),
    ("P", "Setelah berolahraga berat, denyut nadi akan ...", "Meningkat", ["Menurun drastis", "Tidak berubah", "Berhenti"]),
    ("P", "Otot yang terletak di bagian depan lengan atas disebut otot ...", "Biceps", ["Triceps", "Deltoid", "Pectoral"]),
    ("P", "Otot yang terletak di bagian belakang lengan atas disebut otot ...", "Triceps", ["Biceps", "Quadriceps", "Hamstring"]),
    ("P", "Tulang yang melindungi organ jantung dan paru-paru adalah ...", "Rusuk", ["Tulang belakang", "Tulang panggul", "Tulang kering"]),
    ("P", "Sendi yang menghubungkan tulang paha dan panggul adalah ...", "Sendi peluru", ["Sendi engsel", "Sendi pelana", "Sendi putar"]),
    ("P", "Waktu istirahat yang ideal di antara set latihan kekuatan adalah ...", "1–2 menit", ["10 detik", "30 menit", "1 jam"]),
    ("P", "Lapangan sepak bola standar FIFA berukuran ...", "100–110 m × 64–75 m", ["80–90 m × 50–60 m", "120–130 m × 80–90 m", "90–100 m × 70–80 m"]),
    ("P", "Daerah penalti pada lapangan sepak bola berjarak ... dari gawang.", "16,5 meter", ["11 meter", "9,15 meter", "5,5 meter"]),
    ("P", "Tendangan bebas tidak langsung ditandai dengan wasit mengangkat ...", "Tangan lurus ke atas", ["Bendera", "Dua tangan", "Kartu kuning"]),
    ("P", "Lemparan ke dalam pada sepak bola dilakukan dengan kedua tangan dari ...", "Belakang kepala ke depan", ["Samping badan", "Atas lalu ditendang", "Bawah lalu dilempar"]),
    ("P", "Sepak bola pantai (beach soccer) dimainkan di pantai dengan tim berisi ...", "5 pemain", ["6 pemain", "11 pemain", "7 pemain"]),
    ("P", "Sejarah sepak bola modern berasal dari negara ...", "Inggris", ["Spanyol", "Brasil", "Italia"]),
    ("P", "Piala Dunia FIFA pertama kali diadakan di ... pada tahun 1930.", "Uruguay", ["Brasil", "Inggris", "Italia"]),
    ("P", "Indonesia pertama kali ikut Piala Dunia pada tahun ...", "1938", ["1930", "1954", "1970"]),
    ("P", "Pertandingan basket dibagi menjadi ... babak.", "4 babak", ["2 babak", "3 babak", "6 babak"]),
    ("P", "Lama setiap babak pada bola basket internasional (FIBA) adalah ...", "10 menit", ["12 menit", "15 menit", "20 menit"]),
    ("P", "Garisan tiga angka pada basket berjarak ... dari ring (NBA).", "7,24 meter", ["6,75 meter", "5,80 meter", "8,00 meter"]),
    ("P", "Pemain yang bertugas menjaga ring basket disebut ...", "Center atau Post", ["Point guard", "Shooting guard", "Small forward"]),
    ("P", "Dalam basket, pelanggaran teknis disebut ...", "Technical foul", ["Personal foul", "Flagrant foul", "Offensive foul"]),
    ("P", "Cara memasukkan bola ke keranjang dengan melompat dari bawah ring disebut ...", "Lay-up", ["Slam dunk", "Three-point", "Free throw"]),
    ("P", "Pemain basket Indonesia yang pernah bermain di NBA adalah ...", "Jerome Purcell", ["Rony Gunawan", "Andries Poedi", "Denny Sumargo"]),
    ("P", "Lapangan basket standar FIBA berukuran ...", "28 m × 15 m", ["26 m × 14 m", "30 m × 16 m", "32 m × 18 m"]),
    ("P", "Bola basket resmi memiliki keliling ...", "75–78 cm", ["60–65 cm", "85–90 cm", "70–72 cm"]),
    ("P", "Pada bola voli, jumlah pergantian pemain maksimal per set adalah ...", "6 kali", ["3 kali", "9 kali", "12 kali"]),
    ("P", "Lebar net bola voli putra adalah ...", "1 meter", ["0,8 meter", "1,2 meter", "0,5 meter"]),
    ("P", "Tinggi net bola voli putra adalah ...", "2,43 meter", ["2,24 meter", "2,00 meter", "2,55 meter"]),
    ("P", "Tinggi net bola voli putri adalah ...", "2,24 meter", ["2,43 meter", "2,00 meter", "2,30 meter"]),
    ("P", "Daerah servis pada lapangan bola voli berukuran ...", "3 m × 9 m", ["2 m × 6 m", "5 m × 9 m", "1 m × 9 m"]),
    ("P", "Servis yang menghasilkan bola bergerak melingkar disebut servis ...", "Top spin", ["Floating", "Jump", "Underhand"]),
    ("P", "Pertandingan voli dimenangkan oleh tim yang pertama kali mencapai poin ... dalam set penentuan.", "15 poin", ["21 poin", "11 poin", "25 poin"]),
    ("P", "Sistem perhitungan poin yang digunakan dalam bola voli modern adalah ...", "Rally point", ["Side out", "Golden point", "Quick point"]),
    ("P", "Induk organisasi bola voli dunia adalah ...", "FIVB", ["FIFA", "FIBA", "ITTF"]),
    ("P", "Induk organisasi bola voli Indonesia adalah ...", "PBVSI", ["PSSI", "PERBASI", "PTVSI"]),
    ("P", "Pada bulu tangkis, lapangan tunggal memiliki lebar ...", "5,18 meter", ["6,10 meter", "4,50 meter", "5,50 meter"]),
    ("P", "Lapangan bulu tangkis ganda memiliki lebar ...", "6,10 meter", ["5,18 meter", "7,00 meter", "5,50 meter"]),
    ("P", "Tinggi net bulu tangkis adalah ...", "1,55 meter", ["1,52 meter", "1,50 meter", "1,60 meter"]),
    ("P", "Bola yang dipakai dalam bulu tangkis terbuat dari ...", "Bulu angsa atau sintetis", ["Plastik", "Karet", "Kulit"]),
    ("P", "Servis yang sah dalam bulu tangkis dipukul dari ...", "Bawah pinggang", ["Atas kepala", "Setinggi dada", "Setinggi bahu"]),
    ("P", "Pemain bulu tangkis legendaris Indonesia yang peringkat dunia adalah ...", "Taufik Hidayat", ["Liem Swie King", "Rudy Hartono", "Semua benar"]),
    ("P", "Induk organisasi bulu tangkis dunia adalah ...", "BWF", ["IBF", "BTF", "WBF"]),
    ("P", "Induk organisasi bulu tangkis Indonesia adalah ...", "PBSI", ["PBVSI", "PERSATU", "PBBI"]),
    ("P", "Pada tenis meja, tinggi net adalah ...", "15,25 cm", ["12 cm", "17,5 cm", "20 cm"]),
    ("P", "Panjang lapangan tenis meja adalah ...", "2,74 meter", ["2,50 meter", "3,00 meter", "2,84 meter"]),
    ("P", "Lebar lapangan tenis meja adalah ...", "1,525 meter", ["1,20 meter", "1,80 meter", "1,60 meter"]),
    ("P", "Warna standar meja tenis meja adalah ...", "Hijau atau biru", ["Putih", "Merah", "Kuning"]),
    ("P", "Induk organisasi tenis meja dunia adalah ...", "ITTF", ["ITF", "WTTF", "PTMSI"]),
    ("P", "Pada tenis lapangan, perhitungan poin menggunakan sistem ...", "15, 30, 40, game", ["1, 2, 3, 4", "5, 10, 15, 20", "0, 1, 2, 3"]),
    ("P", "Pada permainan rounders, pemain yang melemparkan bola disebut ...", "Pitcher", ["Batter", "Catcher", "Bowman"]),
    ("P", "Pada permainan kasti, jumlah pemain satu tim adalah ...", "5–10 pemain", ["11 pemain", "6 pemain", "12 pemain"]),
    ("P", "Lapangan kasti biasanya berbentuk ...", "Persegi atau bujur sangkar", ["Lingkaran", "Segitiga", "Trapesium"]),
    ("P", "Tolak peluru menggunakan teknik memutar yang dikenal dengan nama ...", "O'Brien", ["Spin", "Glide", "Fosbury"]),
    ("P", "Lompat tinggi gaya yang melompat dengan punggung menghadap mistar disebut gaya ...", "Fosbury Flop", ["Straddle", "Scissors", "Western roll"]),
    ("P", "Pada lompat jauh, papan tumpuan berjarak ... dari bak pendaratan.", "1 meter", ["2 meter", "5 meter", "3 meter"]),
    ("P", "Rekor dunia lari 100 meter putra dipegang oleh ...", "Usain Bolt", ["Carl Lewis", "Justin Gatlin", "Tyson Gay"]),
    ("P", "Waktu rekor dunia lari 100 meter putra adalah ...", "9,58 detik", ["9,69 detik", "9,84 detik", "9,95 detik"]),
    ("P", "Pada lari gawang 110 m putra, jumlah gawang adalah ...", "10 buah", ["8 buah", "12 buah", "9 buah"]),
    ("P", "Lari yang dimulai dari start jongkok adalah ...", "Lari jarak pendek", ["Lari maraton", "Lari jarak jauh", "Lari estafet jarak jauh"]),
    ("P", "Baton pada lari estafet memiliki panjang ...", "30 cm", ["20 cm", "40 cm", "50 cm"]),
    ("P", "Lari estafet terdiri dari ... pelari.", "4 pelari", ["3 pelari", "5 pelari", "2 pelari"]),
    ("P", "Pada lompat galah, tiang yang dipakai terbuat dari ...", "Fiberglass atau karbon", ["Kayu", "Baja", "Aluminium"]),
    ("P", "Induk organisasi atletik dunia adalah ...", "World Athletics", ["FIFA", "IAAF", "FIBA"]),
    ("P", "Induk organisasi atletik Indonesia adalah ...", "PASI", ["PBSI", "PSSI", "PBVSI"]),
    ("P", "Renang gaya bebas juga dikenal dengan istilah ...", "Front crawl", ["Breaststroke", "Backstroke", "Butterfly"]),
    ("P", "Pada renang, kolam standar olimpiade memiliki panjang ...", "50 meter", ["25 meter", "30 meter", "100 meter"]),
    ("P", "Induk organisasi renang dunia adalah ...", "World Aquatics", ["FINA", "FINA World", "ISF"]),
    ("P", "Induk organisasi renang Indonesia adalah ...", "PRSI", ["PBSI", "PBVSI", "PSSI"]),
    ("P", "Induk organisasi senam dunia adalah ...", "FIG", ["FIS", "WSF", "ISF"]),
    ("P", "Senam ritmik menggunakan alat seperti bola, simpai, dan ...", "Pita", ["Pedang", "Tongkat pemukul", "Peluru"]),
    ("P", "Pada senam lantai, gerakan meroda bertumpu pada ...", "Dua tangan dan kaki bergantian", ["Satu tangan", "Hanya kepala", "Hanya kaki"]),
    ("P", "Pada senam, peti lantai dibuat dari bahan ...", "Kulit dilapis busa", ["Kertas", "Plastik keras", "Baja"]),
    ("P", "Senam lantai dipertandingkan di atas matras berukuran ...", "12 × 12 meter", ["10 × 10 meter", "8 × 8 meter", "15 × 15 meter"]),
    ("P", "Induk organisasi senam Indonesia adalah ...", "Persani", ["PSSI", "PBVSI", "PRSI"]),
    ("P", "Induk organisasi beladiri karate Indonesia adalah ...", "FORKI", ["PBFI", "IPSI", "PB SI"]),
    ("P", "Sabuk yang menandakan tingkat tertinggi dalam karate adalah ...", "Hitam", ["Merah", "Cokelat", "Putih"]),
    ("P", "Sabuk yang menandakan tingkat pemula dalam karate adalah ...", "Putih", ["Kuning", "Merah", "Hijau"]),
    ("P", "Induk organisasi taekwondo Indonesia adalah ...", "PBTI", ["FORKI", "IPSI", "PBFI"]),
    ("P", "Induk organisasi judo Indonesia adalah ...", "PJSI", ["FORKI", "PBTI", "IPSI"]),
    ("P", "Pada beladiri pencak silat, gerakan menyerang dengan tangan disebut ...", "Pukulan", ["Tendangan", "Jatuhan", "Tangkapan"]),
    ("P", "Pada pencak silat, gerakan bertahan disebut ...", "Tangkisan", ["Pukulan", "Jatuhan", "Kuncian"]),
    ("P", "Pencak silat resmi menjadi olahraga Asian Games pada tahun ...", "2018", ["2002", "2010", "2014"]),
    ("P", "Induk organisasi pencak silat dunia adalah ...", "PERSILAT", ["IPSI", "PBTI", "FORKI"]),
    ("P", "Suhu tubuh normal manusia adalah sekitar ...", "36,5–37,5°C", ["35–36°C", "38–39°C", "37–39°C"]),
    ("P", "Frekuensi pernapasan normal orang dewasa adalah ... kali per menit.", "12–20 kali", ["5–10 kali", "30–40 kali", "40–60 kali"]),
    ("P", "Saat berolahraga, keringat dikeluarkan tubuh untuk ...", "Menurunkan suhu tubuh", ["Meningkatkan suhu", "Menghangatkan kulit", "Mengeluarkan darah"]),
    ("P", "Olahraga yang sangat baik untuk jantung adalah ...", "Aerobik atau kardio", ["Angkat beban berat", "Lari sprint 50 m", "Beladiri"]),
    ("P", "Makanan sebelum olahraga sebaiknya dikonsumsi ... sebelum berolahraga.", "1–2 jam", ["5 menit", "0 menit (saat itu)", "10 jam"]),
    ("P", "Kebutuhan air minum saat olahraga berat adalah sekitar ... setiap 15 menit.", "150–250 ml", ["10 ml", "1 liter", "2 liter"]),
    ("P", "Otot perut besar yang membentuk six-pack disebut ...", "Rectus abdominis", ["Biceps", "Triceps", "Pectoral"]),
    ("P", "Otot paha depan terbesar disebut ...", "Quadriceps", ["Hamstring", "Gastrocnemius", "Deltoid"]),
    ("P", "Otot paha belakang disebut ...", "Hamstring", ["Quadriceps", "Gluteus", "Calf"]),
    ("P", "Otot betis disebut ...", "Gastrocnemius", ["Hamstring", "Deltoid", "Trapezius"]),
    ("P", "Otot pantat terbesar disebut ...", "Gluteus maximus", ["Quadriceps", "Biceps", "Latissimus"]),
    ("P", "Otot lengan depan (atau lengan atas bagian depan) yang melipat siku adalah ...", "Biceps brachii", ["Triceps", "Deltoid", "Forearm"]),
    ("P", "Otot lengan belakang yang meluruskan siku adalah ...", "Triceps brachii", ["Biceps", "Deltoid", "Pectoral"]),
    ("P", "Otot yang membentuk bahu disebut ...", "Deltoid", ["Trapezius", "Latissimus", "Pectoral"]),
    ("P", "Otot punggung lebar disebut ...", "Latissimus dorsi", ["Deltoid", "Gluteus", "Quadriceps"]),
    ("P", "Otot dada disebut ...", "Pectoralis major", ["Biceps", "Deltoid", "Latissimus"]),
    ("P", "Sendi yang hanya bisa bergerak satu arah seperti engsel pintu adalah ...", "Sendi engsel", ["Sendi peluru", "Sendi pelana", "Sendi putar"]),
    ("P", "Tulang terpanjang dalam tubuh manusia adalah ...", "Femur (tulang paha)", ["Tulang lengan atas", "Tulang belakang", "Tibia"]),
    ("P", "Tulang yang melindungi otak adalah ...", "Tengkorak", ["Tulang rusuk", "Tulang belakang", "Tulang dada"]),
    ("P", "Jumlah tulang pada tubuh manusia dewasa adalah ...", "206 tulang", ["180 tulang", "300 tulang", "250 tulang"]),
    ("P", "Latihan untuk melatih daya tahan kardiovaskular disebut ...", "Latihan kardio", ["Latihan beban", "Latihan stretching", "Latihan sprint"]),
    ("P", "Latihan yang menggunakan beban tubuh sendiri disebut ...", "Calisthenics", ["Bodybuilding", "Powerlifting", "Weightlifting"]),
    ("P", "Olahraga kardio berdampak rendah yang aman untuk sendi adalah ...", "Bersepeda atau berenang", ["Lari sprint", "Lompat tali", "Burpee"]),
    ("P", "Saat menerima cedera ankle (pergelangan kaki), tindakan pertama adalah ...", "Kompres es", ["Pijat keras", "Mandi air panas", "Berlari terus"]),
    ("P", "Singkatan RICE pada pertolongan pertama cedera berarti ...", "Rest, Ice, Compression, Elevation", ["Run, Ice, Cold, Exercise", "Rest, Incline, Compress, Extend", "Relax, Inhale, Compress, Exhale"]),
    ("P", "Olahraga untuk pemulihan setelah cedera disebut ...", "Rehabilitasi", ["Sirkuit", "Pemanasan", "Tournament"]),
    ("P", "Sikap tubuh yang benar saat duduk adalah ...", "Punggung tegak, kaki menapak lantai", ["Membungkuk", "Melingkar satu kaki", "Tegak lurus kaku"]),
    ("P", "Waktu yang dianjurkan untuk berolahraga setiap hari adalah ...", "30 menit", ["5 menit", "60 menit", "2 jam"]),
    ("P", "Sebelum berolahraga, pemanasan dilakukan selama ...", "5–10 menit", ["1 menit", "30 menit", "1 jam"]),
    ("P", "Pendinginan setelah olahraga bertujuan ...", "Menormalkan detak jantung", ["Meningkatkan detak jantung", "Memompa darah ekstra", "Menambah napas cepat"]),
    ("P", "Induk organisasi sepak bola dunia adalah ...", "FIFA", ["FIBA", "IOC", "UEFA"]),
    ("P", "Induk organisasi sepak bola Indonesia adalah ...", "PSSI", ["PERBASI", "PBVSI", "PBSI"]),
    ("P", "Induk organisasi basket dunia adalah ...", "FIBA", ["FIFA", "NBA", "WNBA"]),
    ("P", "Induk organisasi basket Indonesia adalah ...", "PERBASI", ["PSSI", "PBVSI", "PBSI"]),
    # ---- soal PJOK tambahan (Penjas Orkes) ----
    ('P', 'Gerakan memasukkan bola basket dengan melangkah dua kali lalu melompat dan menembak disebut ...', 'Lay-up', ['Dribble', 'Passing', 'Rebound']),
    ('P', 'Pemain bola voli yang bertugas mengumpan bola untuk di-smes oleh rekannya disebut ...', 'Tosser (setter)', ['Libero', 'Spiker', 'Server']),
    ('P', 'Pemain bola voli berseragam berbeda yang khusus bertugas bertahan adalah ...', 'Libero', ['Tosser', 'Spiker', 'Server']),
    ('P', 'Lari 100 meter termasuk nomor lari jarak ...', 'Pendek (sprint)', ['Menengah', 'Jauh', 'Gawang']),
    ('P', 'Tahapan lompat jauh yang benar adalah awalan, tumpuan, melayang, dan ...', 'Mendarat', ['Menggulung', 'Menendang', 'Berlari']),
    ('P', 'Alat yang diserahkan antarpelari pada lari estafet adalah ...', 'Tongkat (baton)', ['Bola', 'Raket', 'Peluru']),
    ('P', 'Gaya renang dengan posisi tubuh telentang adalah gaya ...', 'Punggung', ['Dada', 'Bebas', 'Kupu-kupu']),
    ('P', 'Gaya renang yang paling cepat adalah gaya ...', 'Bebas', ['Dada', 'Punggung', 'Kupu-kupu']),
    ('P', 'Alat yang dipakai pada senam ritmik antara lain ...', 'Pita, bola, dan simpai', ['Gawang, jaring, dan kok', 'Raket, kok, dan net', 'Peluru, cakram, dan lembing']),
    ('P', 'Lembing, cakram, dan peluru merupakan alat pada cabang olahraga ...', 'Atletik', ['Senam', 'Renang', 'Panahan']),
    ('P', 'Gaya lompat tinggi modern yang paling populer adalah ...', 'Fosbury flop', ['Gunting', 'Guling perut', 'Melayang datar']),
    ('P', 'Pelanggaran bek di dalam kotak penalti sepak bola dihukum dengan ...', 'Tendangan penalti', ['Lemparan ke dalam', 'Tendangan gawang', 'Kartu kuning otomatis']),
    ('P', 'Dalam satu sisi lapangan, tim bola voli boleh menyentuh bola paling banyak ...', '3 kali', ['2 kali', '4 kali', '5 kali']),
    ('P', 'Waktu maksimal sebuah tim menembak setelah menguasai bola (shot clock) pada basket adalah ...', '24 detik', ['14 detik', '30 detik', '60 detik']),
    ('P', 'Satu gim tenis meja dimenangkan oleh pemain yang lebih dulu mencapai ...', '11 poin', ['21 poin', '15 poin', '7 poin']),
    ('P', 'Jumlah pemain dalam satu regu permainan kasti adalah ...', '12 orang', ['9 orang', '11 orang', '15 orang']),
    ('P', 'Teknik pencak silat untuk menghindari serangan tanpa menangkis disebut ...', 'Elakan', ['Tendangan', 'Pukulan', 'Kuncian']),
    ('P', 'Prinsip RICE pada cedera terkilir: Rest, Ice, Compression, dan ...', 'Elevation', ['Exercise', 'Energy', 'Evaluation']),
    ('P', 'Denyut nadi normal orang dewasa saat istirahat sekitar ...', '60–100 kali per menit', ['20–40 kali per menit', '120–150 kali per menit', '150–200 kali per menit']),
    ('P', 'Olimpiade modern pertama kali diselenggarakan pada tahun 1896 di kota ...', 'Athena', ['Paris', 'London', 'Roma']),
    ('P', 'Lambang Olimpiade terdiri dari ... cincin yang saling terkait.', '5', ['3', '4', '6']),
    ('P', 'Asian Games pertama (1951) diselenggarakan di ...', 'New Delhi, India', ['Tokyo, Jepang', 'Jakarta, Indonesia', 'Manila, Filipina']),
    ('P', 'Latihan kekuatan otot lengan dengan menumpu pada telapak tangan dan ujung kaki disebut ...', 'Push-up', ['Sit-up', 'Squat jump', 'Back-up']),
    ('P', 'Nomor lari yang melewati rintangan pagar disebut lari ...', 'Gawang', ['Estafet', 'Maraton', 'Sprint']),
    ('P', 'Kelentukan sendi dan otot dapat dilatih dengan ...', 'Peregangan (stretching)', ['Lari cepat', 'Angkat beban berat', 'Loncat tali cepat']),
    ('P', 'Pemain yang melakukan servis dalam sepak takraw disebut ...', 'Tekong', ['Libero', 'Pitcher', 'Striker']),
    ('P', 'Kegiatan berjalan kaki menjelajah alam terbuka seperti gunung atau hutan disebut ...', 'Hiking', ['Rafting', 'Skating', 'Diving']),
    ('P', 'Keadaan ketika tulang sendi bergeser dari tempatnya disebut ...', 'Dislokasi', ['Fraktur', 'Kram', 'Memar']),
]

# Soal SEJARAH: Kolonialisme & Imperialisme (1500–1900-an). Dipakai saat pemain berhenti di kaki
# tangga: harus menjawab benar agar boleh naik.  Kode level: E=Mudah, M=Sedang, H=Sulit.
HISTORY = [
    ('E', 'Penguasaan dan penjajahan suatu wilayah oleh bangsa lain untuk mengambil keuntungan disebut ...', 'Kolonialisme', ['Nasionalisme', 'Demokrasi', 'Liberalisme']),
    ('E', 'Politik perluasan kekuasaan dan penguasaan wilayah lain oleh negara yang kuat disebut ...', 'Imperialisme', ['Patriotisme', 'Federalisme', 'Globalisasi']),
    ('E', 'Semboyan 3G yang mendorong bangsa Eropa menjelajah dunia adalah ...', 'Gold, Glory, Gospel', ['Gas, Gula, Garam', 'Guru, Gedung, Gelar', 'Gagah, Gigih, Giat']),
    ('E', "Dalam semboyan 3G, 'Gold' berarti ...", 'Mencari kekayaan seperti emas dan rempah-rempah', ['Menyebarkan agama', 'Mencari kejayaan dan kehormatan', 'Membangun sekolah']),
    ('E', 'Kongsi dagang Belanda yang berdiri pada tahun 1602 bernama ...', 'VOC', ['EIC', 'KNIL', 'ASEAN']),
    ('E', 'Kota yang menjadi pusat kekuasaan VOC di Hindia Timur adalah ...', 'Batavia', ['Banten', 'Surabaya', 'Makassar']),
    ('E', 'Tokoh VOC yang merebut Jayakarta dan mendirikan Batavia pada tahun 1619 adalah ...', 'J.P. Coen', ['Daendels', 'Raffles', 'Van den Bosch']),
    ('E', 'Bangsa Eropa pertama yang menguasai Malaka pada tahun 1511 adalah ...', 'Portugis', ['Belanda', 'Inggris', 'Prancis']),
    ('E', 'Tujuan utama bangsa Eropa datang ke Maluku adalah mencari ...', 'Rempah-rempah seperti cengkih dan pala', ['Batu bara dan besi', 'Minyak bumi', 'Kendaraan bermotor']),
    ('E', 'Sistem Tanam Paksa (Cultuurstelsel) mulai diterapkan Belanda pada tahun ...', '1830', ['1602', '1799', '1901']),
    ('E', 'Tanam Paksa mewajibkan rakyat menanam tanaman ekspor seperti ...', 'Kopi, tebu, dan nila', ['Padi, jagung, dan singkong', 'Gandum, anggur, dan zaitun', 'Kapas, gandum, dan apel']),
    ('E', 'Buku Max Havelaar yang mengkritik Tanam Paksa ditulis oleh ...', 'Multatuli (Eduard Douwes Dekker)', ['Van den Bosch', 'Daendels', 'Snouck Hurgronje']),
    ('E', 'Pangeran yang memimpin perang melawan Belanda pada tahun 1825–1830 adalah ...', 'Pangeran Diponegoro', ['Pangeran Antasari', 'Sultan Hasanuddin', 'Pattimura']),
    ('E', 'Pahlawan dari Maluku yang melawan Belanda pada tahun 1817 adalah ...', 'Pattimura', ['Imam Bonjol', 'Cut Nyak Dhien', 'Diponegoro']),
    ('E', "Pahlawan Sulawesi Selatan yang dijuluki 'Ayam Jantan dari Timur' adalah ...", 'Sultan Hasanuddin', ['Sultan Agung', 'Pattimura', 'Teuku Umar']),
    ('E', 'Tuanku Imam Bonjol memimpin perlawanan rakyat Minangkabau dalam Perang ...', 'Padri', ['Aceh', 'Banjar', 'Puputan']),
    ('E', 'Salah satu pejuang wanita dalam Perang Aceh melawan Belanda adalah ...', 'Cut Nyak Dhien', ['RA Kartini', 'Dewi Sartika', 'Martha Christina Tiahahu']),
    ('E', 'Jalan Raya Pos dari Anyer sampai Panarukan dibangun pada masa pemerintahan ...', 'Daendels', ['Raffles', 'Van den Bosch', 'J.P. Coen']),
    ('E', 'Singapura dijadikan pelabuhan dagang Inggris pada tahun 1819 oleh ...', 'Thomas Stamford Raffles', ['Daendels', 'Cornelis de Houtman', 'Vasco da Gama']),
    ('E', 'Revolusi Industri yang mendorong imperialisme modern pertama kali terjadi di negara ...', 'Inggris', ['Jepang', 'Portugal', 'Spanyol']),
    ('E', 'Satu-satunya negara Asia Tenggara yang tidak pernah dijajah bangsa Eropa adalah ...', 'Thailand (Siam)', ['Indonesia', 'Filipina', 'Vietnam']),
    ('E', 'Pelayaran pertama Belanda ke Nusantara pada tahun 1596 dipimpin oleh ...', 'Cornelis de Houtman', ['Vasco da Gama', 'Christopher Columbus', 'Ferdinand Magellan']),
    ('E', "Politik 'devide et impera' yang sering dipakai penjajah berarti ...", 'Politik adu domba (pecah belah)', ['Politik pintu terbuka', 'Politik balas budi', 'Politik tanam paksa']),
    ('M', "Nama 'Filipina' diambil dari nama raja Spanyol, yaitu ...", 'Philip II', ['Louis XIV', 'Henry VIII', 'Napoleon']),
    ('M', 'Perjanjian Tordesillas membagi wilayah jajahan dunia antara dua negara, yaitu ...', 'Spanyol dan Portugis', ['Belanda dan Inggris', 'Prancis dan Jerman', 'Inggris dan Prancis']),
    ('M', 'Pelayaran mengelilingi dunia yang dimulai Magellan pada tahun 1519 diselesaikan oleh ...', 'Juan Sebastián Elcano', ['Vasco da Gama', 'Bartolomeu Dias', 'Christopher Columbus']),
    ('M', 'VOC dibubarkan pada tahun 1799 terutama karena ...', 'Korupsi, utang besar, dan biaya perang', ['Keuntungan terlalu besar', 'Perintah Kerajaan Inggris', 'Pemberontakan rakyat Belanda']),
    ('M', 'Hak istimewa VOC yang disebut hak octroi antara lain ...', 'Memonopoli dagang, mencetak uang, dan membentuk pasukan', ['Hanya boleh berdagang kain', 'Memilih raja-raja Nusantara', 'Mengatur pendidikan di Eropa']),
    ('M', 'Perjanjian Giyanti (1755) membagi Kerajaan Mataram menjadi dua, yaitu ...', 'Surakarta dan Yogyakarta', ['Banten dan Cirebon', 'Demak dan Pajang', 'Gowa dan Tallo']),
    ('M', 'Sultan Agung dari Mataram menyerang VOC di Batavia pada tahun ...', '1628 dan 1629', ['1596 dan 1602', '1825 dan 1830', '1830 dan 1870']),
    ('M', 'Perang Makassar antara Kerajaan Gowa dan VOC berakhir dengan Perjanjian ...', 'Bongaya', ['Giyanti', 'Tordesillas', 'Nanking']),
    ('M', 'Sultan Ageng Tirtayasa dari Banten dikhianati oleh putranya yang bersekutu dengan VOC, yaitu ...', 'Sultan Haji', ['Sultan Agung', 'Sultan Hasanuddin', 'Sultan Baabullah']),
    ('M', 'Pada masa Raffles (1811–1816) diterapkan sistem pajak tanah yang disebut ...', 'Sistem sewa tanah (landrent)', ['Tanam Paksa', 'Kerja rodi', 'Monopoli VOC']),
    ('M', 'Salah satu penyebab Perang Diponegoro adalah Belanda memasang patok jalan melewati ...', 'Makam leluhur Diponegoro', ['Pasar Beringharjo', 'Hutan jati Blora', 'Pelabuhan Sunda Kelapa']),
    ('M', 'Pangeran Diponegoro ditangkap secara licik di Magelang, lalu diasingkan ke ...', 'Makassar', ['Surabaya', 'Bandung', 'Padang']),
    ('M', 'Konferensi Berlin (1884–1885) membahas pembagian wilayah jajahan di benua ...', 'Afrika', ['Amerika Utara', 'Australia', 'Eropa']),
    ('M', 'Terusan Suez dibuka pada tahun 1869 dan menghubungkan ...', 'Laut Tengah dan Laut Merah', ['Samudra Atlantik dan Pasifik', 'Laut Hitam dan Laut Kaspia', 'Laut Merah dan Laut Arab']),
    ('M', 'Perang Candu (1839–1842) terjadi antara Tiongkok dan ...', 'Inggris', ['Jepang', 'Rusia', 'Spanyol']),
    ('M', 'Setelah Perang Candu, wilayah Tiongkok yang diserahkan kepada Inggris adalah ...', 'Hong Kong', ['Taiwan', 'Macau', 'Shanghai']),
    ('M', 'Pemberontakan Sipoy (1857) terjadi di wilayah jajahan Inggris, yaitu ...', 'India', ['Mesir', 'Afrika Selatan', 'Australia']),
    ('M', 'Jepang bangkit menjadi negara modern dan imperialis setelah terjadinya ...', 'Restorasi Meiji (1868)', ['Perang Candu', 'Revolusi Prancis', 'Perang Boer']),
    ('M', 'Dalam Perang Spanyol–Amerika (1898), Amerika Serikat memperoleh Filipina, Guam, dan ...', 'Puerto Riko', ['Kanada', 'Meksiko', 'Brasil']),
    ('M', 'Perdagangan segitiga (triangular trade) di Samudra Atlantik menghubungkan Eropa, Amerika, dan ...', 'Afrika', ['Asia', 'Australia', 'Antartika']),
    ('M', 'Raja Belgia Leopold II mendirikan wilayah jajahan pribadi di ...', 'Kongo', ['Mesir', 'Maroko', 'Nigeria']),
    ('M', 'Wilayah Indocina Prancis terdiri atas Vietnam, Laos, dan ...', 'Kamboja', ['Thailand', 'Myanmar', 'Malaysia']),
    ('M', 'Politik Etis (1901) memiliki tiga program (Trias Van Deventer), yaitu irigasi, emigrasi, dan ...', 'Edukasi', ['Eksploitasi', 'Ekspansi', 'Ekspor']),
    ('M', 'Tokoh yang menggagas Politik Etis dan dikenal lewat Trias Van Deventer adalah ...', 'C.Th. van Deventer', ['Multatuli', 'Van den Bosch', 'J.P. Coen']),
    ('M', 'KNIL, tentara kolonial Belanda di Hindia Belanda, dibentuk pada tahun ...', '1830', ['1602', '1799', '1901']),
    ('M', 'Pelayaran hongi (hongi tochten) dilakukan VOC untuk ...', 'Mengawasi monopoli rempah-rempah di Maluku', ['Membuka sekolah rakyat', 'Menyebarkan agama', 'Membangun jalan raya']),
    ('M', 'Perang Banjar di Kalimantan Selatan dipimpin oleh ...', 'Pangeran Antasari', ['Sultan Hasanuddin', 'Pattimura', 'Sisingamangaraja XII']),
    ('M', 'Pejuang Batak yang memimpin perlawanan melawan Belanda hingga gugur tahun 1907 adalah ...', 'Sisingamangaraja XII', ['Imam Bonjol', 'Pangeran Antasari', 'Teuku Umar']),
    ('M', 'Pelaut Portugis Vasco da Gama mencapai India dengan berlayar melalui ...', 'Tanjung Harapan di ujung Afrika', ['Terusan Suez', 'Terusan Panama', 'Selat Bering']),
    ('M', 'Kebutuhan yang mendorong imperialisme modern abad ke-19 adalah bahan mentah, pasar, dan ...', 'Tempat menanamkan modal', ['Tempat wisata', 'Pertukaran pelajar', 'Hiburan rakyat']),
    ('H', 'Bangsa Portugis pertama kali tiba di Maluku pada tahun 1512 dipimpin oleh ...', 'Francisco Serrão', ['Vasco da Gama', 'Bartolomeu Dias', 'Pedro Cabral']),
    ('H', 'Penasihat pemerintah Hindia Belanda yang menyusun strategi menaklukkan Aceh adalah ...', 'Snouck Hurgronje', ['Van Deventer', 'Multatuli', 'Daendels']),
    ('H', 'Pada tahun 1870 Belanda menghapus Tanam Paksa secara bertahap dengan mengeluarkan ...', 'Undang-Undang Agraria (Agrarische Wet)', ['Politik Etis', 'Hak Octroi', 'Perjanjian Giyanti']),
    ('H', 'Setelah VOC bubar, wilayah kekuasaannya diambil alih pemerintah Belanda dan disebut ...', 'Hindia Belanda', ['Hindia Timur Inggris', 'Batavia Raya', 'Nusantara Raya']),
    ('H', 'Perlawanan Pattimura diawali dengan penyerbuan dan perebutan ...', 'Benteng Duurstede di Saparua', ['Benteng Rotterdam', 'Benteng Fort de Kock', 'Benteng Marlborough']),
    ('H', 'Perang Boer (1899–1902) terjadi antara Inggris dan ...', 'Bangsa Boer di Afrika Selatan', ['Bangsa Zulu', 'Kerajaan Ethiopia', 'Kekaisaran Ottoman']),
    ('H', 'Ethiopia mempertahankan kemerdekaannya dengan mengalahkan Italia dalam Pertempuran ...', 'Adwa (1896)', ['Waterloo', 'Trafalgar', 'Sedan']),
    ('H', 'Perjanjian Shimonoseki (1895) mengakhiri perang Tiongkok–Jepang dan memberikan ... kepada Jepang.', 'Taiwan (Formosa)', ['Hong Kong', 'Singapura', 'Filipina']),
    ('H', 'East India Company (EIC) milik Inggris didirikan pada tahun ...', '1600', ['1602', '1511', '1799']),
    ('H', 'Daendels diutus ke Hindia Belanda sebagai gubernur jenderal pada tahun ...', '1808', ['1799', '1816', '1830']),
    ('H', 'Konvensi London 1814 mengembalikan Pulau Jawa dari Inggris kepada ...', 'Belanda', ['Portugis', 'Prancis', 'Spanyol']),
    ('H', 'Puputan Badung (1906) adalah perang habis-habisan rakyat ... melawan Belanda.', 'Bali', ['Aceh', 'Maluku', 'Banjar']),
    # ---- tambahan soal sejarah ----
    ('E', 'Rakyat yang dipaksa bekerja tanpa upah oleh penjajah disebut kerja ...', 'Rodi', ['Bakti', 'Lembur', 'Magang']),
    ('E', 'Pelabuhan Sunda Kelapa kemudian dinamai Jayakarta, lalu Batavia, dan kini bernama ...', 'Jakarta', ['Bandung', 'Semarang', 'Medan']),
    ('E', 'Bangsa Eropa yang menjajah Indonesia paling lama adalah ...', 'Belanda', ['Portugis', 'Inggris', 'Spanyol']),
    ('E', 'Cengkih dan pala, rempah yang diburu bangsa Eropa, berasal dari kepulauan ...', 'Maluku', ['Nusa Tenggara', 'Kalimantan', 'Papua']),
    ('M', 'Sistem Tanam Paksa diperkenalkan oleh Gubernur Jenderal ...', 'Johannes van den Bosch', ['Daendels', 'Raffles', 'J.P. Coen']),
    ('M', 'Menurut aturan Tanam Paksa, rakyat menyediakan ... tanahnya untuk tanaman ekspor.', 'Seperlima (20%)', ['Setengah', 'Sepertiga', 'Seluruh']),
    ('M', 'Pelaksanaan Tanam Paksa yang kejam menyebabkan bencana kelaparan di ...', 'Demak dan Grobogan', ['Bali dan Lombok', 'Aceh dan Medan', 'Ambon dan Ternate']),
    ('M', 'Perang Aceh pecah setelah Belanda menyatakan perang kepada Kesultanan Aceh pada tahun ...', '1873', ['1825', '1837', '1904']),
    ('M', 'Sultan Thaha Syaifuddin memimpin perlawanan rakyat melawan Belanda di ...', 'Jambi', ['Banten', 'Bali', 'Banjarmasin']),
    ('M', 'Pejuang remaja putri yang mendampingi Pattimura melawan Belanda di Maluku adalah ...', 'Martha Christina Tiahahu', ['Cut Meutia', 'Dewi Sartika', 'Nyi Ageng Serang']),
    ('M', 'Doktrin Monroe (1823) menyatakan Amerika Serikat menolak campur tangan bangsa Eropa di ...', 'Benua Amerika', ['Benua Afrika', 'Benua Asia', 'Benua Australia']),
    ('M', 'Pemberontakan Boxer (1899–1901) di Tiongkok ditujukan melawan pengaruh ...', 'Bangsa asing (Barat dan Jepang)', ['Dinasti Han', 'Kerajaan Mongol', 'Kekaisaran Romawi']),
    ('M', 'Jepang dipaksa membuka pelabuhannya (1853–1854) setelah kedatangan armada Amerika di bawah ...', 'Komodor Matthew Perry', ['Cornelis Speelman', 'Vasco da Gama', 'Lord Cornwallis']),
    ('M', 'Perang Rusia–Jepang (1904–1905) dimenangkan oleh ...', 'Jepang', ['Rusia', 'Tiongkok', 'Inggris']),
    ('M', 'Penakluk Kekaisaran Aztek di Meksiko (1521) adalah ...', 'Hernán Cortés', ['Francisco Pizarro', 'Vasco da Gama', 'Ferdinand Magellan']),
    ('M', 'Letnan Gubernur Inggris yang memerintah Pulau Jawa pada tahun 1811–1816 adalah ...', 'Thomas Stamford Raffles', ['Daendels', 'Van den Bosch', 'J.P. Coen']),
    ('H', 'Dalam Perang Padri, Belanda mulai ikut campur setelah kaum Adat meminta bantuan pada tahun ...', '1821', ['1803', '1837', '1855']),
    ('H', 'Benteng Bonjol, markas Tuanku Imam Bonjol, jatuh ke tangan Belanda pada tahun ...', '1837', ['1825', '1830', '1873']),
    ('H', 'Masa 1870–1900 di Hindia Belanda, ketika modal swasta asing bebas masuk, disebut masa ...', 'Liberal (Politik Pintu Terbuka)', ['Tanam Paksa', 'Politik Etis', 'VOC']),
    ('H', 'Pemimpin pasukan Belanda yang tewas dalam serangan pertama ke Aceh (1873) adalah ...', 'J.H.R. Köhler', ['Van Heutsz', 'De Kock', 'Speelman']),
    ('H', 'Perang Aceh mereda setelah Belanda dipimpin Gubernur Militer dan Sipil Aceh yang bernama ...', 'J.B. van Heutsz', ['Daendels', 'Van den Bosch', 'J.P. Coen']),
    ('H', 'Teuku Umar gugur dalam pertempuran melawan Belanda pada tahun 1899 di dekat ...', 'Meulaboh', ['Sabang', 'Sigli', 'Lhokseumawe']),
    ('H', 'Setelah ditangkap Belanda, Cut Nyak Dhien diasingkan ke ...', 'Sumedang', ['Makassar', 'Ambon', 'Bengkulu']),
    ('H', 'Pemberontakan petani Banten tahun 1888 (Geger Cilegon) dipimpin oleh ...', 'Haji Wasid (K.H. Wasyid)', ['Tuanku Nan Renceh', 'Sultan Thaha', 'Teuku Umar']),
    ('H', 'Panglima VOC dalam Perang Makassar (1666–1669) adalah ...', 'Cornelis Speelman', ['J.P. Coen', 'Daendels', 'Van Heutsz']),
    ('H', 'Sultan Ternate yang berhasil mengusir Portugis dari Maluku pada tahun 1575 adalah ...', 'Sultan Baabullah', ['Sultan Hairun', 'Sultan Haji', 'Sultan Agung']),
    ('H', "Tokoh pembebasan Amerika Selatan yang dijuluki 'El Libertador' adalah ...", 'Simón Bolívar', ['Fidel Castro', 'Napoleon Bonaparte', 'Benito Juárez']),
    ('H', 'Jerman menjajah Togo, Kamerun, Afrika Timur, dan wilayah yang kini bernama ...', 'Namibia', ['Mesir', 'Maroko', 'Aljazair']),
    ('H', 'Insiden Fashoda (1898) di Sudan hampir memicu perang antara Inggris dan ...', 'Prancis', ['Jerman', 'Italia', 'Belgia']),
    ('H', "Pengusaha Inggris yang bercita-cita membangun jalur 'Cape to Cairo' di Afrika adalah ...", 'Cecil Rhodes', ['Thomas Raffles', 'Robert Clive', 'Leopold II']),
    ('H', 'Robert Clive menguasai Bengal di India (Pertempuran Plassey, 1757) atas nama ...', 'East India Company', ['VOC', 'Kerajaan Prancis', 'Kekaisaran Mughal']),
    ('H', 'Pembantaian etnis Tionghoa oleh VOC di Batavia pada tahun 1740 dikenal sebagai ...', 'Geger Pacinan', ['Perang Jawa', 'Perang Padri', 'Puputan']),
    ('H', 'Dalam Traktat London 1824, Belanda menyerahkan Malaka dan Inggris menyerahkan ... kepada Belanda.', 'Bengkulu', ['Singapura', 'Hong Kong', 'Penang']),
    ('M', 'Francisco Pizarro dari Spanyol menaklukkan kekaisaran suku bangsa Andes yang bernama ...', 'Inca (Peru)', ['Aztek (Meksiko)', 'Maya (Guatemala)', 'Mongol (Asia)']),
    ('M', 'Tokoh Portugis yang memimpin penaklukan kota pelabuhan Malaka adalah ...', 'Afonso de Albuquerque', ['Vasco da Gama', 'Cornelis de Houtman', 'J.P. Coen']),
]


class QuestionBank:
    """Setiap kategori punya 'tumpukan' soal teracak. Soal diambil satu per satu
    sehingga tidak ada pengulangan sebelum seluruh soal kategori tersebut habis.

    Parameter subject:
      "Campur"      → pool berisi Matematika + PJOK
      "Matematika"  → hanya pool Matematika
      "Penjas"      → hanya pool PJOK
    Selain itu selalu ada pool "Sejarah" (soal tangga) dan "Jebakan" (soal Matematika untuk belut).
    """

    def __init__(self, level, subject="Campur"):
        code = LEVELS[level]
        self.subject = subject
        if subject == "Matematika":
            self.pools = {"Matematika": [q for q in MATH if code is None or q[0] == code]}
        elif subject == "Penjas":
            self.pools = {"PJOK": list(PJOK)}
        else:  # Campur
            self.pools = {
                "Matematika": [q for q in MATH if code is None or q[0] == code],
                "PJOK": list(PJOK),
            }
        # Soal khusus (selalu tersedia apa pun pilihan subjek):
        #   "Sejarah" -> untuk naik tangga;  "Jebakan" -> soal Matematika agar lolos dari belut laut.
        self.pools["Sejarah"] = [q for q in HISTORY if code is None or q[0] == code]
        self.pools["Jebakan"] = [q for q in MATH if code is None or q[0] == code]
        self.decks = {k: random.sample(v, len(v)) for k, v in self.pools.items()}

    def next(self, cat):
        """Mengembalikan (soal, diacak_ulang). Opsi jawaban juga diacak."""
        reshuffled = False
        if not self.decks[cat]:
            self.decks[cat] = random.sample(self.pools[cat], len(self.pools[cat]))
            reshuffled = True
        _, text, right, wrongs = self.decks[cat].pop()
        options = [right] + list(wrongs)
        random.shuffle(options)
        return {"cat": cat, "text": text, "options": options,
                "answer": options.index(right)}, reshuffled


# ======================================================================
#  PEMAIN
# ======================================================================
class Player:
    def __init__(self, idx, name, char, char_name, is_cpu=False):
        self.idx, self.name, self.char = idx, name, char
        # Jika pemain memberi nama kustom, pakai itu; jika tidak, pakai default karakter
        self.char_name = char_name or "Laut"
        self.is_cpu = is_cpu
        self.color = PLAYER_COLORS[idx]
        self.pos = 1
        self.correct = self.wrong = self.rolls = self.ladders = self.snakes = 0
        self.last_roll = None
        self.px = self.py = 0
        self.oval = self.txt = None


# ---- cache aset grafis (dibuat sekali, dipakai ulang antar layar) ----------
BG_CACHE, RAY_CACHE, PIL_FRAMES = {}, {}, {}
SPRITE_CACHE, WEED_CACHE, ORB_CACHE = {}, {}, {}
KIND_W = {"fish": 1.0, "jelly": .62, "turtle": 1.1, "shark": 1.7}
KIND_SPEED = {"fish": (.9, 1.9), "jelly": (.25, .5), "turtle": (.45, .85), "shark": (1.4, 2.2)}
WEED_COLORS = ["#16a34a", "#0f9d74", "#4d9f1a"]
WEED_FRAMES = 10


def get_swimmer_frames(kind, variant, px):
    """Frame animasi (menghadap kiri & kanan) sebagai PhotoImage, di-cache per ukuran."""
    key = (kind, variant, px)
    if key not in SPRITE_CACHE:
        if (kind, variant) not in PIL_FRAMES:
            PIL_FRAMES[(kind, variant)] = make_sprite_frames(kind, variant, 8)
        left, right = [], []
        for im in PIL_FRAMES[(kind, variant)]:
            ratio = (px * KIND_W[kind]) / float(im.size[0])
            sm = im.resize((max(8, int(im.size[0] * ratio)), max(8, int(im.size[1] * ratio))), RESAMPLE)
            left.append(ImageTk.PhotoImage(sm))
            right.append(ImageTk.PhotoImage(ImageOps.mirror(sm)))
        SPRITE_CACHE[key] = (left, right)
    return SPRITE_CACHE[key]


def get_weed_frames(hh, ci):
    key = (hh, ci)
    if key not in WEED_CACHE:
        WEED_CACHE[key] = [ImageTk.PhotoImage(sprite_weed(hh, 2 * math.pi * i / WEED_FRAMES, WEED_COLORS[ci]))
                           for i in range(WEED_FRAMES)]
    return WEED_CACHE[key]


def get_orb(r, color):
    key = (r, color)
    if key not in ORB_CACHE:
        ORB_CACHE[key] = ImageTk.PhotoImage(sprite_orb(r, color))
    return ORB_CACHE[key]


# ======================================================================
#  LATAR LAUT ANIMASI
# ======================================================================
class OceanCanvas(tk.Canvas):
    """Latar laut hidup: gradasi kedalaman, sinar matahari yang bergoyang, rumput laut yang
    melambai, partikel cahaya, gelembung natural, serta ikan / ubur-ubur / penyu / hiu 3D."""
    SWIMMERS = ["🐠", "🐟", "🐡", "🐢", "🦈", "🐬", "🪼", "🐙", "🦑", "🐳"]   # cadangan bila tanpa Pillow

    def __init__(self, parent, w, h, seabed=True, chest=False, n_swim=6,
                 n_bub=24, autoresize=False, rays=None, weeds=None, n_dust=26,
                 swim_scale=1.0, **kw):
        ht = kw.pop("highlightthickness", 0)
        super().__init__(parent, width=w, height=h, bg=C["bg"],
                         highlightthickness=ht, **kw)
        self.W, self.H = w, h
        self.seabed, self.chest = seabed, chest
        self.n_bub, self.n_swim, self.n_dust = n_bub, n_swim, n_dust
        self.swim_scale = swim_scale
        self.want_rays = seabed if rays is None else rays
        self.want_weeds = seabed if weeds is None else weeds
        self.running = True
        self.t = 0
        self._rs, self._want, self._aw = None, (w, h), False
        self._rayimg = self._ray_it = None
        self.bubbles, self.swimmers, self.dust, self.weedlist = [], [], [], []
        self.populate()
        if autoresize:
            self.bind("<Configure>", self._on_resize)
        self.after(40, self._tick)

    # ---- penyusunan lapisan -------------------------------------------
    def populate(self):
        self._aw = bool(HAS_PIL and self.want_weeds and self.seabed and self.H > 150 and self.W > 50)
        self.draw_background()
        if self._aw:
            self._make_weeds()
        if HAS_PIL and self.want_rays and self.H > 150 and self.W > 50:
            self._make_rays()
        for _ in range(self.n_dust):
            self._new_dust()
        for _ in range(self.n_bub):
            self._new_bubble()
        for _ in range(self.n_swim):
            self._new_swimmer(first=True)

    def rebuild(self):
        """Gambar ulang semuanya (ukuran berubah / layar penuh)."""
        self.delete("all")
        self.bubbles, self.swimmers, self.dust, self.weedlist = [], [], [], []
        self._rayimg = self._ray_it = None
        self.populate()

    def extra_tick(self):
        pass

    # ---- latar -------------------------------------------------------
    def draw_background(self):
        self.delete("bg")
        W, H = self.W, self.H
        if HAS_PIL and W > 50 and H > 50:   # latar HD (gradasi kedalaman, kaustik, karang jauh, dasar pasir 3D)
            try:
                key = (W, H, self.seabed, self.chest, not self._aw, not self.want_rays)
                img = BG_CACHE.get(key)
                if img is None:
                    if len(BG_CACHE) > 5:
                        BG_CACHE.clear()
                    img = render_ocean_bg(W, H, self.seabed, self.chest,
                                          weeds=not self._aw, bake_rays=not self.want_rays)
                    BG_CACHE[key] = img
                self._bgimg = ImageTk.PhotoImage(img)
                self.create_image(0, 0, anchor="nw", image=self._bgimg, tags="bg")
                self.tag_lower("bg")
                return
            except Exception:
                pass
        n = 40
        for i in range(n):
            col = lerp_color("#0a5a8c", "#020a1c", i / (n - 1))
            self.create_rectangle(0, H * i / n, W, H * (i + 1) / n + 1,
                                  fill=col, outline="", tags="bg")
        if self.seabed and H > 150:
            self._draw_seabed()
        self.tag_lower("bg")

    def _draw_seabed(self):
        W, H = self.W, self.H
        rng = random.Random(11)
        pts = [0, H]
        for i in range(21):
            pts += [W * i / 20, H - 14 - 8 * math.sin(i * 0.9)]
        pts += [W, H]
        self.create_polygon(pts, fill="#0c3a55", outline="", tags="bg")
        for k in range(max(4, W // 70)):
            x, hh = rng.randint(0, W), rng.randint(40, 110)
            line = []
            for j in range(7):
                line += [x + math.sin(j * 1.1 + k) * 9, H - 10 - j * hh / 6]
            self.create_line(line, smooth=True, width=4,
                             fill=rng.choice(["#15803d", "#16a34a", "#0f766e"]), tags="bg")
        for k in range(max(3, W // 120)):
            x, y = rng.randint(0, W), H - 8
            col = rng.choice(["#f472b6", "#fb7185", "#a78bfa", "#fb923c"])
            for dx in (-22, -8, 8, 22):
                tip = (x + dx * 1.3, y - rng.randint(25, 55))
                self.create_line(x, y, tip[0], tip[1], width=5, fill=col,
                                 capstyle="round", tags="bg")
                self.create_oval(tip[0] - 5, tip[1] - 5, tip[0] + 5, tip[1] + 5,
                                 fill=col, outline="", tags="bg")
        if self.chest:
            draw_chest(self, W * 0.84, H - 34, 70, "bg")

    def _make_weeds(self):
        W, H = self.W, self.H
        rng = random.Random(33)
        sizes = [max(40, int(H * .11)), max(50, int(H * .16)), max(60, int(H * .22))]
        for k in range(max(5, W // 95)):
            hh, ci = rng.choice(sizes), rng.randrange(len(WEED_COLORS))
            frames = get_weed_frames(hh, ci)
            it = self.create_image(rng.randint(10, W - 10), H - rng.randint(6, 26), image=frames[0],
                                   anchor="s", tags="weed")
            self.weedlist.append([it, frames, rng.randrange(len(frames))])

    def _make_rays(self):
        key = (self.W, self.H)
        im = RAY_CACHE.get(key)
        if im is None:
            if len(RAY_CACHE) > 4:
                RAY_CACHE.clear()
            im = light_rays(self.W + 160, int(self.H * .9), strength=1.15, count=7, seed=3)
            RAY_CACHE[key] = im
        self._rayimg = ImageTk.PhotoImage(im)
        self._ray_it = self.create_image(-80, 0, anchor="nw", image=self._rayimg, tags="rays")

    def _on_resize(self, e):
        if e.width < 50 or (e.width, e.height) == (self.W, self.H):
            return
        self._want = (e.width, e.height)
        if self._rs is not None:
            try:
                self.after_cancel(self._rs)
            except Exception:
                pass
        self._rs = self.after(90, self._do_resize)

    def _do_resize(self):
        self._rs = None
        if not self.winfo_exists():
            return
        w, h = self._want
        if (w, h) == (self.W, self.H):
            return
        self.W, self.H = w, h
        self.rebuild()

    # ---- elemen bergerak ------------------------------------------------
    def _new_dust(self):
        r = random.uniform(1.0, 2.2)
        x, y = random.randint(0, self.W), random.randint(0, self.H)
        it = self.create_oval(x - r, y - r, x + r, y + r, fill="#bff3ff", outline="", tags="fx")
        self.dust.append([it, x, y, r, random.uniform(.15, .5), random.uniform(0, 6.28)])

    def _new_bubble(self):
        r = random.choice([3, 3, 4, 5, 6, 8, 10])
        x, y = random.randint(0, self.W), random.randint(0, self.H)
        it = self.create_oval(x - r, y - r, x + r, y + r, outline="#b5f5ff", width=1, tags="fx")
        hl = self.create_oval(0, 0, 0, 0, fill="#ffffff", outline="", tags="fx")
        self.bubbles.append([it, hl, x, y, r, 0.5 + r * 0.12 + random.uniform(0, .5), random.uniform(0, 6.28)])

    def _swim_px(self):
        base = max(44, min(self.W, self.H) // 9) * self.swim_scale
        return int(max(24, base) // 8 * 8)

    def _spawn_swimmer(self, s, first=False):
        """(Re)isi data satu perenang: jenis, arah, kecepatan, dan gambar."""
        if HAS_PIL:
            kind, var = random.choice(SPRITE_KINDS)
            left, right = get_swimmer_frames(kind, var, self._swim_px())
            d = random.choice((-1, 1))
            s["frames"] = left if d < 0 else right
            s["kind"], s["d"], s["fi"] = kind, d, random.randrange(len(left))
            lo, hi = KIND_SPEED[kind]
            s["sp"] = random.uniform(lo, hi) * 1.25
        else:
            d = -1
            s["d"], s["sp"], s["frames"] = d, random.uniform(.8, 2.2), None
            s["kind"] = "emoji"
        s["x"] = random.randint(0, self.W) if first else (self.W + 90 if s["d"] < 0 else -90)
        s["y"] = random.randint(int(self.H * .1), int(self.H * .68))
        s["ph"] = random.uniform(0, 6.28)

    def _new_swimmer(self, first=False):
        s = {}
        self._spawn_swimmer(s, first)
        if HAS_PIL:
            s["it"] = self.create_image(s["x"], s["y"], image=s["frames"][s["fi"]], tags="fx")
        else:
            size = max(18, int(min(self.W, self.H) / 20))
            s["it"] = self.create_text(s["x"], s["y"], text=random.choice(self.SWIMMERS),
                                       font=(EMOJI, size), fill="white", tags="fx")
        self.swimmers.append(s)

    def _tick(self):
        if not self.winfo_exists():
            return
        if self.running:
            self.t += 1
            try:
                self._animate()
            except tk.TclError:
                pass
        self.after(40, self._tick)

    def _animate(self):
        t = self.t
        if self._ray_it is not None:                       # sinar matahari bergoyang pelan
            self.coords(self._ray_it, -80 + math.sin(t * .012) * 45, 0)
        if self.weedlist and t % 5 == 0:                   # rumput laut melambai mengikuti arus
            for w in self.weedlist:
                w[2] = (w[2] + 1) % len(w[1])
                self.itemconfig(w[0], image=w[1][w[2]])
        for p in self.dust:                                # partikel cahaya melayang & berkelip
            p[2] -= p[4] * .5
            p[5] += .03
            p[1] += math.sin(p[5]) * .3
            if p[2] < -4:
                p[2], p[1] = self.H + 4, random.randint(0, self.W)
            r = p[3]
            self.coords(p[0], p[1] - r, p[2] - r, p[1] + r, p[2] + r)
            if t % 3 == 0:
                self.itemconfig(p[0], fill=lerp_color("#4f9fc4", "#e6fdff", (math.sin(p[5] * 3) + 1) / 2))
        for b in self.bubbles:                             # gelembung natural (goyang, kilau)
            b[3] -= b[5]
            b[6] += 0.08
            b[2] += math.sin(b[6]) * 0.6
            if b[3] < -b[4]:
                b[3], b[2] = self.H + b[4], random.randint(0, self.W)
            x, y, r = b[2], b[3], b[4]
            self.coords(b[0], x - r, y - r, x + r, y + r)
            hr, ox = max(1.0, r * .26), r * .42
            self.coords(b[1], x - ox - hr, y - ox - hr, x - ox + hr, y - ox + hr)
        for s in self.swimmers:
            s["x"] += s["d"] * s["sp"]
            s["ph"] += .05
            if (s["d"] < 0 and s["x"] < -110) or (s["d"] > 0 and s["x"] > self.W + 110):
                self._spawn_swimmer(s)
                if HAS_PIL:
                    self.itemconfig(s["it"], image=s["frames"][s["fi"]])
                else:
                    self.itemconfig(s["it"], text=random.choice(self.SWIMMERS))
            amp = 14 if s["kind"] == "jelly" else 9
            self.coords(s["it"], s["x"], s["y"] + math.sin(s["ph"]) * amp)
            if HAS_PIL and t % (4 if s["kind"] == "jelly" else 3) == 0:   # animasi berenang
                s["fi"] = (s["fi"] + 1) % len(s["frames"])
                self.itemconfig(s["it"], image=s["frames"][s["fi"]])
        self.extra_tick()


# ======================================================================
#  PAPAN PERMAINAN
# ======================================================================
class Board(OceanCanvas):
    LADDERS = {4: 25, 9: 31, 21: 42, 28: 84, 36: 44, 51: 67, 71: 91, 80: 100}
    SNAKES = {17: 7, 54: 34, 62: 19, 64: 60, 87: 24, 93: 73, 95: 75, 99: 78}
    EEL_COLORS = ["#a855f7", "#fb923c", "#ec4899", "#14b8a6"]
    OFFS = [(-0.2, -0.05), (0.2, -0.05), (-0.2, 0.25), (0.2, 0.25)]

    def __init__(self, parent, size, players):
        self.sparks = []
        super().__init__(parent, size, size, seabed=True, n_swim=3, n_bub=14, rays=False,
                         weeds=False, n_dust=0, swim_scale=.55,
                         highlightthickness=3, highlightbackground=C["cyan"])
        self.S, self.cell, self.players = size, size / 10.0, players
        self.cur = None
        self.draw_board()
        self.make_tokens()

    def center(self, n):
        i = n - 1
        row, col = i // 10, i % 10
        if row % 2 == 1:
            col = 9 - col
        return col * self.cell + self.cell / 2, (9 - row) * self.cell + self.cell / 2

    def token_target(self, p, n):
        cx, cy = self.center(n)
        dx, dy = self.OFFS[p.idx]
        return cx + dx * self.cell, cy + dy * self.cell

    # ---- menggambar --------------------------------------------------
    def tile_color(self, n):
        row, col = (n - 1) // 10, (n - 1) % 10
        if n in self.LADDERS:
            return "#0d9488"
        if n in self.SNAKES:
            return "#7e22ce"
        if n == 1:
            return "#15803d"
        if n == 100:
            return "#b45309"
        return "#0b5d8a" if (row + col) % 2 == 0 else "#3b2a8f"

    def draw_background(self):
        if not HAS_PIL:
            OceanCanvas.draw_background(self)

    def resize(self, size):
        """Dipakai saat berpindah layar penuh / jendela: gambar ulang papan."""
        size = int(size)
        self.S, self.cell = size, size / 10.0
        self.W = self.H = size
        self.config(width=size, height=size)
        self.rebuild()

    def rebuild(self):
        OceanCanvas.rebuild(self)
        self.draw_board()
        self.make_tokens()
        if self.cur is not None:
            self.set_current(self.cur)

    def snap(self, p):
        self.set_token(p, *self.token_target(p, p.pos))

    def draw_board(self):
        self._draw_board_base()
        self.make_sparkles()

    def make_sparkles(self):
        """Kilau bintang di kotak kemenangan (harta karun)."""
        self.sparks = []
        cx, cy = self.center(100)
        c = self.cell
        for dx, dy, sz in ((-.32, -.3, .2), (.3, -.33, .17), (.34, .2, .15), (-.3, .26, .14)):
            it = self.create_text(cx + dx * c, cy + dy * c, text="✦", fill="#fde047",
                                  font=(FONT, max(7, int(c * sz)), "bold"), tags="spark")
            self.sparks.append([it, random.uniform(0, 6.28)])

    def _draw_board_base(self):
        if HAS_PIL:
            try:
                self._pil_img = ImageTk.PhotoImage(render_board_image(
                    int(self.S), self.LADDERS, self.SNAKES, self.EEL_COLORS, self.tile_color))
                self.create_image(0, 0, anchor="nw", image=self._pil_img, tags="boardimg")
                self.tag_lower("boardimg")
                return
            except Exception:
                pass
        c = self.cell
        for n in range(1, 101):
            cx, cy = self.center(n)
            row, col = (n - 1) // 10, (n - 1) % 10
            color = "#0b5d8a" if (row + col) % 2 == 0 else "#3b2a8f"
            if n in self.LADDERS:
                color = "#0d9488"
            elif n in self.SNAKES:
                color = "#7e22ce"
            elif n == 1:
                color = "#15803d"
            elif n == 100:
                color = "#b45309"
            self.create_rectangle(cx - c / 2, cy - c / 2, cx + c / 2, cy + c / 2,
                                  fill=color, outline="#38bdf8", width=1, tags="cell")
        cx, cy = self.center(1)
        self.create_text(cx, cy + c * 0.36, text="START", fill=C["yellow"],
                         font=(FONT, max(7, int(c * 0.15)), "bold"), tags="deco")
        cx, cy = self.center(100)
        draw_chest(self, cx, cy + c * 0.05, c * 0.55, "deco")
        for a, b in self.LADDERS.items():
            self.draw_ladder(a, b)
        for i, (a, b) in enumerate(self.SNAKES.items()):
            self.draw_eel(a, b, self.EEL_COLORS[i % 4])
        for n in range(1, 101):
            cx, cy = self.center(n)
            self.create_text(cx - c / 2 + 3, cy - c / 2 + 2, anchor="nw", text=str(n),
                             fill="#e0f2fe", font=(FONT, max(7, int(c * 0.2)), "bold"),
                             tags="num")
        self.tag_lower("fx", "num")   # gelembung & ikan di atas kotak, di bawah angka

    def draw_ladder(self, a, b):
        x1, y1 = self.center(a)
        x2, y2 = self.center(b)
        dx, dy = x2 - x1, y2 - y1
        L = math.hypot(dx, dy)
        nx, ny = -dy / L, dx / L
        off, c = self.cell * 0.17, self.cell
        for width, col in ((int(c * 0.12) + 3, "#052e16"), (max(4, int(c * 0.09)), "#22c55e")):
            for s in (-1, 1):
                self.create_line(x1 + nx * off * s, y1 + ny * off * s,
                                 x2 + nx * off * s, y2 + ny * off * s,
                                 width=width, fill=col, capstyle="round", tags="deco")
        rungs = max(2, int(L / (c * 0.38)))
        for i in range(1, rungs):
            t = i / rungs
            px, py = x1 + dx * t, y1 + dy * t
            self.create_line(px - nx * off, py - ny * off, px + nx * off, py + ny * off,
                             width=max(3, int(c * 0.06)), fill="#fda4af",
                             capstyle="round", tags="deco")

    def draw_eel(self, head, tail, color):
        x1, y1 = self.center(head)
        x2, y2 = self.center(tail)
        dx, dy = x2 - x1, y2 - y1
        L = math.hypot(dx, dy)
        nx, ny = -dy / L, dx / L
        N, amp = 18, self.cell * 0.28
        waves = max(1.5, L / (self.cell * 2.2))
        pts, widths = [], []
        for i in range(N + 1):
            t = i / N
            off = amp * math.sin(t * 2 * math.pi * waves) * min(1, 3 * t, 3 * (1 - t))
            pts.append((x1 + dx * t + nx * off, y1 + dy * t + ny * off))
            widths.append(self.cell * 0.2 * (1 - t) + self.cell * 0.05 * t)
        light = lerp_color(color, "#ffffff", 0.45)
        for i in range(N):
            self.create_line(pts[i], pts[i + 1], width=widths[i] + 4, fill="#1e1b4b",
                             capstyle="round", tags="deco")
        for i in range(N):
            self.create_line(pts[i], pts[i + 1], width=widths[i], fill=color,
                             capstyle="round", tags="deco")
        for i in range(0, N, 2):
            self.create_line(pts[i], pts[i + 1], width=widths[i] * 0.3, fill=light,
                             capstyle="round", tags="deco")
        hx, hy = pts[0]
        r = widths[0] * 0.8
        self.create_oval(hx - r, hy - r, hx + r, hy + r, fill=color, outline="#1e1b4b",
                         width=2, tags="deco")
        for s in (-1, 1):
            ex, ey = hx + nx * r * 0.45 * s, hy + ny * r * 0.45 * s
            self.create_oval(ex - 3.5, ey - 3.5, ex + 3.5, ey + 3.5, fill="white",
                             outline="", tags="deco")
            self.create_oval(ex - 1.5, ey - 1.5, ex + 1.5, ey + 1.5, fill="black",
                             outline="", tags="deco")

    # ---- token -------------------------------------------------------
    def make_tokens(self):
        r = self.cell * 0.17
        for p in self.players:
            p.px, p.py = self.token_target(p, p.pos)
            p.bob = random.uniform(0, 6.28)
            p.shadow = self.create_oval(0, 0, 0, 0, fill="#010a14", outline="", tags="token")
            p.halo = self.create_oval(0, 0, 0, 0, outline=p.color, width=3, tags="token", state="hidden")
            if HAS_PIL:
                p.orb = get_orb(max(6, int(r)), p.color)
                p.oval = self.create_image(0, 0, image=p.orb, tags="token")
                p.gloss = None
            else:
                p.oval = self.create_oval(0, 0, 0, 0, fill=p.color, outline="#0b2f57", width=2, tags="token")
                p.gloss = self.create_oval(0, 0, 0, 0, fill=lerp_color(p.color, "#ffffff", .7),
                                           outline="", tags="token")
            p.txt = self.create_text(0, 0, text=p.char,
                                     font=(EMOJI, max(8, int(self.cell * 0.19))), tags="token")
            self.set_token(p, p.px, p.py)
        self.tag_raise("spark")
        self.tag_raise("token")

    def set_token(self, p, x, y):
        """Token 3D: bayangan, bola bercahaya, emoji; melayang pelan saat diam."""
        r = self.cell * 0.17
        p.px, p.py = x, y
        by = math.sin(self.t * .09 + p.bob) * self.cell * .02
        self.coords(p.shadow, x - r * 1.05, y + r * .75, x + r * 1.05, y + r * 1.3)
        if p.gloss is None:
            self.coords(p.oval, x, y + by)
        else:
            self.coords(p.oval, x - r, y + by - r, x + r, y + by + r)
            self.coords(p.gloss, x - r * .7, y + by - r * .85, x - r * .05, y + by - r * .3)
        self.coords(p.txt, x, y + by)
        self.coords(p.halo, x - r * 1.6, y + by - r * 1.6, x + r * 1.6, y + by + r * 1.6)

    def set_current(self, idx):
        self.cur = idx
        for p in self.players:
            cur = p.idx == idx
            self.itemconfig(p.halo, state="normal" if cur else "hidden")
            if p.gloss is not None:
                self.itemconfig(p.oval, width=4 if cur else 2, outline="#ffffff" if cur else "#0b2f57")
            if cur:
                for it in (p.shadow, p.halo, p.oval, p.gloss, p.txt):
                    if it is not None:
                        self.tag_raise(it)

    def extra_tick(self):
        if not getattr(self, "players", None):
            return
        t = self.t
        for p in self.players:
            if hasattr(p, "halo"):
                self.set_token(p, p.px, p.py)
        cur = getattr(self, "cur", None)
        if cur is not None and 0 <= cur < len(self.players):
            p = self.players[cur]
            k = (math.sin(t * .2) + 1) / 2
            self.itemconfig(p.halo, outline=lerp_color(p.color, "#ffffff", .1 + .6 * k), width=2 + int(2 * k))
        for s in self.sparks:
            k = (math.sin(t * .15 + s[1]) + 1) / 2
            self.itemconfig(s[0], fill=lerp_color("#a16207", "#fff7b0", k))

    def _above_tiles(self):
        try:
            self.tag_raise("token")
        except tk.TclError:
            pass

    def ripple(self, x, y, color="#bff3ff"):
        """Riak air yang melebar di kaki token saat bergerak."""
        c = self.cell
        it = self.create_oval(0, 0, 0, 0, outline=color, width=2, tags="fx2")
        self._above_tiles()

        def step(i):
            if not self.winfo_exists():
                return
            if i > 9:
                self.delete(it)
                return
            t = i / 9.0
            rx = c * (.10 + .32 * t)
            cy = y + c * .17
            self.coords(it, x - rx, cy - rx * .4, x + rx, cy + rx * .4)
            self.itemconfig(it, outline=lerp_color(color, "#0a4b8a", t), width=2 if t < .6 else 1)
            self.after(30, lambda: step(i + 1))
        step(0)

    def pulse_tile(self, n, color="#ffffff"):
        """Kotak menyala (highlight) ketika pemain berhenti."""
        cx, cy = self.center(n)
        c = self.cell
        items = [self.create_polygon(rounded_points(cx - c * .45, cy - c * .45, cx + c * .45, cy + c * .45, c * .14),
                                     smooth=True, fill="", outline=color, width=3, tags="fx2") for _ in range(3)]
        self._above_tiles()
        glow = lerp_color(color, "#ffffff", .5)

        def step(i):
            if not self.winfo_exists():
                return
            if i > 16:
                for it in items:
                    self.delete(it)
                return
            t = i / 16.0
            for k, it in enumerate(items):
                g = c * (.45 + .05 * k + .10 * t * (k + 1) / 3.0)
                self.coords(it, *rounded_points(cx - g, cy - g, cx + g, cy + g, c * .14))
                self.itemconfig(it, outline=lerp_color(glow, "#0a4b8a", min(1.0, t * 1.1 + k * .12)),
                                width=max(1, int(4 - 3 * t)))
            self.after(28, lambda: step(i + 1))
        step(0)


# ======================================================================
#  DADU
# ======================================================================
class DiceView(tk.Canvas):
    PIPS = {1: [(.5, .5)], 2: [(.27, .27), (.73, .73)],
            3: [(.27, .27), (.5, .5), (.73, .73)],
            4: [(.27, .27), (.73, .27), (.27, .73), (.73, .73)],
            5: [(.27, .27), (.73, .27), (.5, .5), (.27, .73), (.73, .73)],
            6: [(.27, .27), (.73, .27), (.27, .5), (.73, .5), (.27, .73), (.73, .73)]}

    def __init__(self, parent, size=110):
        super().__init__(parent, width=size, height=size, bg=C["panel"], highlightthickness=0)
        self.size = size
        self.draw(1)

    def draw(self, n, jx=0, jy=0, ang=0.0, lift=0.0, glow=0.0):
        """Dadu 3D: sisi depan membulat, atas, dan samping. Berputar (ang), terangkat (lift),
        bayangan lantai mengecil saat dadu melambung, cincin cahaya saat mendarat (glow)."""
        self.delete("all")
        s = self.size
        a, dp = s * .27, s * .11
        cx, cy = s * .5 + jx, s * .47 + jy - lift
        ca, sa = math.cos(ang), math.sin(ang)

        def R(px, py):
            return cx + px * ca - py * sa, cy + px * sa + py * ca

        def poly(points):
            out = []
            for px, py in points:
                out += list(R(px, py))
            return out

        def rpoly(x1, y1, x2, y2, r):
            fl = rounded_points(x1, y1, x2, y2, r)
            out = []
            for i in range(0, len(fl), 2):
                out += list(R(fl[i], fl[i + 1]))
            return out

        k = max(.35, 1 - lift / (s * .55))
        sw, fy = s * .30 * k, s * .9
        self.create_oval(s * .5 + jx - sw, fy - sw * .22, s * .5 + jx + sw, fy + sw * .22,
                         fill=lerp_color(C["panel"], "#010a14", k), outline="")
        if glow > 0:
            gr = s * (.40 + .05 * glow)
            self.create_oval(s * .5 - gr, s * .5 - gr, s * .5 + gr, s * .5 + gr,
                             outline=lerp_color(C["panel"], C["cyan"], glow), width=3)
        self.create_polygon(poly([(a - dp, -a + dp), (a, -a), (a, a - dp), (a - dp, a)]),
                            fill="#94a3b8", outline="#64748b")
        self.create_polygon(poly([(-a, -a + dp), (-a + dp, -a), (a, -a), (a - dp, -a + dp)]),
                            fill="#ffffff", outline="#cbd5e1")
        rr = s * .07
        self.create_polygon(rpoly(-a, -a + dp, a - dp, a, rr), smooth=True, fill="#cbd5e1",
                            outline="#94a3b8", width=2)
        self.create_polygon(rpoly(-a + 3, -a + dp + 3, a - dp - 3, a * .45, rr * .8), smooth=True,
                            fill="#f8fafc", outline="")
        w = 2 * a - dp
        for px, py in self.PIPS[n]:
            x, y = R(-a + px * w, -a + dp + py * w)
            r = w * .09
            self.create_oval(x - r, y - r, x + r, y + r, fill="#0b2f57", outline="")
            self.create_oval(x - r * .6, y - r * .7, x - r * .1, y - r * .2, fill="#5b86bd", outline="")

    def roll(self, final, later, done, frames=22):
        s = self.size

        def settle(i):
            if i < 6:
                lift = s * .07 * (1 - i / 6.0) * abs(math.sin(i * 1.3))
                self.draw(final, 0, 0, 0.0, lift, 1 - i / 6.0)
                later(45, lambda: settle(i + 1))
            else:
                self.draw(final)
                done()

        def step(i):
            if i < frames:
                t = i / float(frames)
                decay = 1.0 - t
                lift = abs(math.sin(t * math.pi * 3.0)) * s * .28 * decay
                ang = math.sin(t * 15.0 + .6) * (.85 * decay + .04)
                self.draw(random.randint(1, 6), random.uniform(-5, 5) * decay, 0, ang, lift)
                if i % 3 == 0:
                    SOUND.play("tick")
                later(30 + i * 3, lambda: step(i + 1))
            else:
                settle(0)
        step(0)


# ======================================================================
#  POP-UP SOAL
# ======================================================================
class QuestionPanel(tk.Frame):
    """Layar informasi bawah laut: bingkai bercahaya, timer cincin + bilah, tombol jawaban 3D."""

    def __init__(self, game, anchor, size):
        super().__init__(game, bg=C["panel"], highlightbackground=C["cyan"],
                         highlightcolor=C["cyan"], highlightthickness=3, padx=16, pady=10)
        self.game, self.anchor = game, anchor
        k = self.k = game.app.k
        pw = int(size * 0.9)
        self.config(width=pw, height=int(size * 0.88))
        self.pack_propagate(False)
        self.head = tk.Label(self, bg=C["panel"], fg=C["yellow"], font=(EMOJI, int(15 * k), "bold"))
        self.cat = tk.Label(self, bg=C["panel"], font=(FONT, int(12 * k), "bold"))
        self.head.pack(pady=(2, 0))
        self.cat.pack()
        tk.Frame(self, bg="#0e7490", height=2).pack(fill="x", pady=(4, 0))
        self.timebox = tk.Frame(self, bg=C["panel"])
        self.timebox.pack(fill="x", pady=(6, 0))
        self.rs = int(58 * k)
        self.ring = tk.Canvas(self.timebox, width=self.rs, height=self.rs, bg=C["panel"], highlightthickness=0)
        self.ring.pack(side="left", padx=(0, 10))
        self.bar = tk.Canvas(self.timebox, height=int(20 * k), bg="#031b34", highlightthickness=0)
        self.bar.pack(side="left", fill="x", expand=True)
        self.timer_id = 0
        self.mode = None
        self.screen = tk.Frame(self, bg="#04223f", highlightbackground="#0e7490", highlightthickness=2)
        self.screen.pack(fill="x", pady=8)
        self.text = tk.Label(self.screen, bg="#04223f", fg=C["white"], justify="center",
                             wraplength=pw - 90, font=(FONT, int(17 * k), "bold"))
        self.text.pack(padx=10, pady=10)
        self.btns = []
        for i in range(4):
            b = GlowButton(self, "", lambda i=i: self.choose(i), bg=C["panel2"], fg=C["white"],
                           size=int(13 * k), pady=6, padx=14, anchor="w", wrap=pw - 110, sound=False)
            b.pack(fill="x", pady=3)
            self.btns.append(b)
        self.fb = tk.Label(self, bg=C["panel"], font=(FONT, int(12 * k), "bold"),
                           wraplength=pw - 60)
        self.fb.pack(pady=(6, 2))
        self.locked = True

    def ask(self, p, value, q, accuracy, mode=None):
        """mode: None = soal dadu biasa, "ladder" = soal sejarah untuk naik tangga (value = kotak tujuan),
        "snake" = soal matematika agar lolos dari belut (value = kotak tujuan bila gagal)."""
        self.p, self.value, self.q, self.locked, self.mode = p, value, q, False, mode
        if mode == "ladder":
            self.head.config(text="%s %s  •  🪜 Soal Tangga" % (p.char, p.name))
        elif mode == "snake":
            self.head.config(text="%s %s  •  🐍 Soal Jebakan Belut" % (p.char, p.name))
        else:
            self.head.config(text="%s %s  •  🎲 Dadu: %d" % (p.char, p.name, value))
        cat = q["cat"]
        if cat == "Sejarah":
            self.cat.config(text="📜 SEJARAH: KOLONIALISME & IMPERIALISME", fg=C["yellow"])
        elif cat == "Jebakan":
            self.cat.config(text="🧮 MATEMATIKA: LOLOS DARI BELUT", fg=C["cyan"])
        else:
            mat = cat == "Matematika"
            self.cat.config(text="🧮 MATEMATIKA" if mat else "🏅 PJOK",
                            fg=C["cyan"] if mat else C["orange"])
        self.text.config(text=q["text"])
        for i, b in enumerate(self.btns):
            b.set_mode(locked=p.is_cpu, dim=False, selected=False)
            b.config(text="%s.  %s" % ("ABCD"[i], q["options"][i]), bg=C["panel2"], fg=C["white"])
        if p.is_cpu:
            hint = "🤖 Komputer sedang berpikir..."
        elif mode == "ladder":
            hint = "Jawab dengan benar untuk NAIK tangga ke kotak %d!" % value
        elif mode == "snake":
            hint = "Jawab dengan benar agar LOLOS dari belut laut!"
        else:
            hint = "Jawab dengan benar untuk maju %d kotak!" % value
        self.fb.config(text=hint, fg=C["mut"])
        self.place(in_=self.anchor, relx=.5, rely=.58, anchor="center")
        self.lift()
        self.limit = self.game.time_limit
        self.left = self.limit * 10          # hitungan per 0,1 detik
        self.timer_id += 1
        self.draw_timer()
        self.slide(self.timer_id, 0)
        self.game.later(100, lambda t=self.timer_id: self.tick(t))
        if p.is_cpu:
            def pick():
                if random.random() < accuracy:
                    self.choose(q["answer"])
                else:
                    self.choose(random.choice([i for i in range(4) if i != q["answer"]]))
            self.game.later(1700, pick)

    def slide(self, tid, i):
        """Panel meluncur naik dengan halus saat muncul."""
        if tid != self.timer_id or not self.winfo_exists() or not self.winfo_ismapped():
            return
        t = min(1.0, i / 7.0)
        self.place_configure(rely=.58 - .08 * (1 - (1 - t) ** 3))
        if i < 7:
            self.after(24, lambda: self.slide(tid, i + 1))

    def shake(self, i=0):
        offs = [-9, 9, -7, 7, -4, 4, 0]
        if i >= len(offs) or not self.winfo_exists() or not self.winfo_ismapped():
            return
        self.place_configure(x=offs[i])
        self.after(30, lambda: self.shake(i + 1))

    def pulse(self, b, n):
        """Tombol jawaban berkedip bercahaya setelah dipilih."""
        if not b.winfo_exists():
            return
        b.set_mode(selected=(n % 2 == 0))
        if n < 5:
            self.after(120, lambda: self.pulse(b, n + 1))

    def choose(self, i):
        if self.locked:
            return
        self.locked = True
        q = self.q
        ok = i is not None and i == q["answer"]
        for j, b in enumerate(self.btns):
            b.set_mode(locked=True)
            if j == q["answer"]:
                b.config(bg=C["green"])
            elif j == i:
                b.config(bg=C["red"])
            else:
                b.set_mode(dim=True)
        mode, right = self.mode, q["options"][q["answer"]]
        if ok:
            good = {"ladder": "✅ Benar! Kamu naik tangga ke kotak %d!" % self.value,
                    "snake": "✅ Benar! Kamu lolos dari belut laut!"}
            self.fb.config(text=good.get(mode, "✅ Benar! Maju %d kotak." % self.value), fg=C["green"])
        else:
            bad = {"ladder": "Gagal naik tangga, kamu tetap di tempat.",
                   "snake": "Kamu terseret belut turun ke kotak %d!" % self.value}.get(mode, "Giliran berpindah.")
            if i is None:
                self.fb.config(text="⏰ Waktu habis! Jawaban benar: %s. %s" % (right, bad), fg=C["orange"])
            else:
                self.fb.config(text="❌ Salah. Jawaban benar: %s. %s" % (right, bad), fg=C["red"])
        SOUND.play("correct" if ok else "wrong")
        self.pulse(self.btns[q["answer"] if (ok or i is None) else i], 0)
        if not ok:
            self.shake(0)
        self.game.later(1900, lambda: self.finish(ok))

    def draw_timer(self):
        frac = max(0.0, self.left / float(self.limit * 10))
        col = C["green"] if frac > .5 else (C["yellow"] if frac > .25 else C["red"])
        rg, s = self.ring, self.rs
        rg.delete("all")
        pad = 8
        rg.create_oval(pad, pad, s - pad, s - pad, outline="#0a2a4d", width=7)
        if frac > 0:
            rg.create_arc(pad, pad, s - pad, s - pad, start=90, extent=-359.9 * frac, style="arc",
                          outline=lerp_color(col, C["panel"], .55), width=11)
            rg.create_arc(pad, pad, s - pad, s - pad, start=90, extent=-359.9 * frac, style="arc",
                          outline=col, width=6)
        rg.create_text(s / 2, s / 2, text=str(int(math.ceil(self.left / 10.0))), fill=col,
                       font=(FONT, int(15 * self.k), "bold"))
        b = self.bar
        b.delete("all")
        w, h = max(1, b.winfo_width()), max(1, b.winfo_height())
        b.create_rectangle(0, 0, w * frac, h, fill=col, outline="")
        b.create_rectangle(0, 0, w * frac, h * .4, fill=lerp_color(col, "#ffffff", .45), outline="")
        b.create_rectangle(0, h - 2, w * frac, h, fill=lerp_color(col, "#000000", .4), outline="")

    def tick(self, tid):
        if tid != self.timer_id or self.locked:
            return
        self.left -= 1
        self.draw_timer()
        self.config(highlightbackground=lerp_color(C["cyan"], "#ffffff", .5 * (math.sin(self.left * .35) + 1) / 2))
        if self.left <= 0:
            self.choose(None)        # waktu habis = dianggap salah
            return
        if self.left <= 50 and self.left % 10 == 0:
            SOUND.play("tick")
        self.game.later(100, lambda: self.tick(tid))

    def resize(self, size):
        pw = int(size * 0.9)
        self.config(width=pw, height=int(size * 0.88))
        self.text.config(wraplength=pw - 90)
        self.fb.config(wraplength=pw - 60)
        for b in self.btns:
            b.set_wrap(pw - 110)

    def finish(self, ok):
        self.place_forget()
        if self.mode:
            self.game.after_trap_answer(self.p, self.value, ok, self.mode)
        else:
            self.game.after_answer(self.p, self.value, ok)


# ======================================================================
#  LAYAR PERMAINAN
# ======================================================================
class GameScreen(tk.Frame):
    def __init__(self, app):
        super().__init__(app.root, bg=C["bg"])
        self.app = app
        self.alive, self.gen = True, 0
        self.paused = self.finished = self.busy = False
        self.turn = 0
        self.overlay = None
        k, cfg = app.k, app.cfg
        self.players = [Player(i, *info) for i, info in enumerate(cfg["players"])]
        self.bank = QuestionBank(cfg["level"], cfg.get("subject", "Campur"))
        self.cpu_acc = {"Mudah": .85, "Sedang": .7, "Sulit": .55, "Campur": .7}[cfg["level"]]
        self.time_limit = cfg.get("time", 30)

        # --- bilah atas: tombol ☰, judul, pause
        bar = tk.Frame(self, bg=C["deep"])
        bar.pack(fill="x")
        tk.Frame(self, bg=C["cyan"], height=2).pack(fill="x")
        self.menu_btn = make_button(bar, "☰", self.open_menu, bg=C["purple"], fg="white",
                                    size=int(18 * k), pady=0, padx=14)
        self.menu_btn.pack(side="left", padx=10, pady=6)
        tk.Label(bar, text="🌊 DEEP SEA ADVENTURE 🌊", bg=C["deep"], fg=C["cyan"],
                 font=(EMOJI, int(17 * k), "bold")).pack(side="left", expand=True)
        self.pause_btn = make_button(bar, "⏸ PAUSE", self.toggle_pause, bg=C["yellow"],
                                     size=int(12 * k), pady=4)
        self.pause_btn.pack(side="right", padx=10, pady=6)
        make_button(bar, "⛶", app.toggle_fullscreen, bg=C["turq"], size=int(14 * k),
                    pady=0, padx=10).pack(side="right", pady=6)

        # --- papan + panel samping (di atas latar laut hidup)
        body = OceanCanvas(self, 10, 10, seabed=True, n_swim=4, n_bub=22, autoresize=True)
        body.pack(fill="both", expand=True)
        self.sea = body
        size = int(min(app.H - 52 * k - 40, app.W - 380 * k))
        self.board = Board(body, size, self.players)
        self.board.pack(side="left", padx=12, pady=10, anchor="n")
        side = body

        box = tk.Frame(side, bg=C["panel"], highlightbackground=C["turq"], highlightthickness=2)
        box.pack(fill="x", padx=(0, 12), pady=(10, 0))
        self.dice = DiceView(box, int(110 * k))
        self.dice.pack(pady=(8, 0))
        self.roll_lbl = tk.Label(box, text="Hasil lemparan: -", bg=C["panel"], fg=C["yellow"],
                                 font=(FONT, int(12 * k), "bold"))
        self.roll_lbl.pack()
        self.roll_btn = make_button(box, "🎲 LEMPAR DADU", self.on_roll_click, bg=C["turq"],
                                    size=int(13 * k), pady=6, sound=False)
        self.roll_btn.pack(pady=8, padx=12, fill="x")
        stbox = tk.Frame(side, bg=C["panel"], highlightbackground=C["cyan"], highlightthickness=1)
        stbox.pack(fill="x", padx=(0, 12), pady=6)
        self.status_lbl = tk.Label(stbox, text="", bg=C["panel"], fg=C["white"], justify="left",
                                   anchor="w", wraplength=int(app.W - size - 70),
                                   font=(EMOJI, int(11 * k), "bold"), height=3)
        self.status_lbl.pack(fill="x", padx=8, pady=2)

        self.cards = []
        for p in self.players:
            f = tk.Frame(side, bg=C["panel"], highlightthickness=2, highlightbackground=p.color)
            f.pack(fill="x", pady=3, padx=(0, 12))
            l1 = tk.Label(f, anchor="w", font=(EMOJI, int(13 * k), "bold"), fg=C["white"])
            l2 = tk.Label(f, anchor="w", font=(FONT, int(11 * k)), fg=C["mut"])
            l3 = tk.Label(f, anchor="w", font=(FONT, int(11 * k)), fg=C["mut"])
            l1.pack(fill="x", padx=8, pady=(4, 0))
            l2.pack(fill="x", padx=8)
            l3.pack(fill="x", padx=8, pady=(0, 4))
            self.cards.append((f, l1, l2, l3))

        self.qpanel = QuestionPanel(self, self.board, size)
        self.start_turn()

    # ---- util ---------------------------------------------------------
    def destroy(self):
        self.alive = False
        super().destroy()

    def later(self, ms, fn):
        """after() yang aman: berhenti saat game ditutup, menunggu saat pause."""
        gen = self.gen

        def run():
            if not self.alive or gen != self.gen:
                return
            if self.paused:
                self.after(120, run)
                return
            fn()
        self.after(ms, run)

    def status(self, text):
        self.status_lbl.config(text=text)

    def update_info(self):
        cur = self.players[self.turn]
        for p, (f, l1, l2, l3) in zip(self.players, self.cards):
            now = p is cur and not self.finished
            bg = C["panel2"] if now else C["panel"]
            f.config(bg=bg, highlightthickness=4 if now else 2)
            tag = "  🤖" if p.is_cpu else ""
            l1.config(bg=bg, text="%s%s %s%s" % ("▶ " if now else "", p.char, p.name, tag))
            l2.config(bg=bg, text="Kotak: %d     Dadu: %s" % (p.pos, p.last_roll or "-"))
            l3.config(bg=bg, text="✔ Benar: %d     ✘ Salah: %d" % (p.correct, p.wrong))

    # ---- alur giliran -------------------------------------------------
    def start_turn(self):
        p = self.players[self.turn]
        self.busy = False
        self.board.set_current(self.turn)
        self.update_info()
        if p.is_cpu:
            self.roll_btn.config(state="disabled")
            self.status("🤖 Giliran %s (Komputer)..." % p.name)
            self.later(1100, self.roll)
        else:
            self.roll_btn.config(state="normal")
            self.status("🎯 Giliran %s %s! Tekan LEMPAR DADU." % (p.char, p.name))

    def on_roll_click(self):
        p = self.players[self.turn]
        if not self.busy and not p.is_cpu and not self.paused and not self.finished:
            self.roll()

    def roll(self):
        p = self.players[self.turn]
        self.busy = True
        self.roll_btn.config(state="disabled")
        value = random.randint(1, 6)
        SOUND.play("dice")
        self.status("🎲 %s melempar dadu..." % p.name)
        self.dice.roll(value, self.later, lambda: self.after_roll(p, value))

    def after_roll(self, p, value):
        p.last_roll = value
        p.rolls += 1
        self.roll_lbl.config(text="Hasil lemparan: %d" % value)
        self.update_info()
        # Pilih kategori soal sesuai pengaturan subject.
        subj = self.app.cfg.get("subject", "Campur")
        if subj == "Matematika":
            cat = "Matematika"
        elif subj == "Penjas":
            cat = "PJOK"
        else:
            cat = random.choice(["Matematika", "PJOK"])
        q, again = self.bank.next(cat)
        msg = "Dadu: %d. Jawab soal dulu!" % value
        if again:
            msg = "♻ Soal %s habis — diacak ulang! " % cat + msg
        self.status(msg)
        self.later(500, lambda: self.qpanel.ask(p, value, q, self.cpu_acc))

    def after_answer(self, p, value, correct):
        if correct:
            p.correct += 1
            squares = list(range(p.pos + 1, min(100, p.pos + value) + 1))
            self.status("✅ Benar! %s maju %d kotak." % (p.name, len(squares)))
            self.move_steps(p, squares, lambda: self.after_move(p))
        else:
            p.wrong += 1
            self.update_info()
            self.status("❌ Jawaban %s salah. Tidak maju, giliran berpindah." % p.name)
            self.later(900, self.next_turn)

    def move_steps(self, p, squares, done):
        if not squares:
            self.board.pulse_tile(p.pos, p.color)
            done()
            return
        sq = squares[0]
        sx, sy = p.px, p.py
        tx, ty = self.board.token_target(p, sq)
        frames = 7

        def frame(i):
            t = i / frames
            hop = math.sin(math.pi * t) * self.board.cell * 0.18
            self.board.set_token(p, sx + (tx - sx) * t, sy + (ty - sy) * t - hop)
            if i < frames:
                self.later(22, lambda: frame(i + 1))
            else:
                p.pos = sq
                self.board.snap(p)
                self.board.ripple(p.px, p.py, p.color)
                self.update_info()
                SOUND.play("step")
                self.move_steps(p, squares[1:], done)
        frame(1)

    def glide(self, p, dest, done):
        sx, sy = p.px, p.py
        tx, ty = self.board.token_target(p, dest)
        frames = 30

        def frame(i):
            t = i / frames
            t = t * t * (3 - 2 * t)  # ease in-out
            self.board.set_token(p, sx + (tx - sx) * t, sy + (ty - sy) * t)
            if i % 6 == 0:
                self.board.ripple(p.px, p.py, p.color)
            if i < frames:
                self.later(20, lambda: frame(i + 1))
            else:
                p.pos = dest
                self.board.snap(p)
                self.board.ripple(p.px, p.py, p.color)
                self.board.pulse_tile(dest, p.color)
                self.update_info()
                done()
        frame(1)

    def after_move(self, p):
        if p.pos >= 100:
            return self.win(p)
        if p.pos in Board.LADDERS:        # tangga: harus menjawab soal SEJARAH agar boleh naik
            dest = Board.LADDERS[p.pos]
            self.status("🪜 %s tiba di tangga terumbu! Jawab soal SEJARAH untuk naik ke kotak %d." % (p.name, dest))
            self.ask_trap(p, "ladder", dest)
        elif p.pos in Board.SNAKES:       # belut: jawab soal MATEMATIKA agar lolos dari jebakan
            dest = Board.SNAKES[p.pos]
            SOUND.play("snake")
            self.status("🐍 Awas belut laut! %s harus menjawab soal MATEMATIKA agar tidak turun ke kotak %d." % (p.name, dest))
            self.ask_trap(p, "snake", dest)
        else:
            self.later(600, self.next_turn)

    def ask_trap(self, p, mode, dest):
        cat = "Sejarah" if mode == "ladder" else "Jebakan"
        q, _ = self.bank.next(cat)
        self.later(900, lambda: self.qpanel.ask(p, dest, q, self.cpu_acc, mode))

    def after_trap_answer(self, p, dest, ok, mode):
        """Hasil jawaban soal tangga (sejarah) / soal belut (matematika)."""
        if ok:
            p.correct += 1
        else:
            p.wrong += 1
        if mode == "ladder":
            if ok:
                p.ladders += 1
                self.status("🌿 Benar! %s naik jalur terumbu karang ke kotak %d!" % (p.name, dest))
                SOUND.play("ladder")
                self.glide(p, dest, lambda: self.after_special(p))
            else:
                self.update_info()
                self.status("❌ Jawaban sejarah %s salah. Gagal naik tangga, tetap di kotak %d." % (p.name, p.pos))
                self.later(900, self.next_turn)
        else:
            if ok:
                self.update_info()
                self.status("🛡 Benar! %s lolos dari belut laut dan tetap di kotak %d." % (p.name, p.pos))
                self.later(900, self.next_turn)
            else:
                p.snakes += 1
                self.status("🐍 Salah! %s dimakan belut laut dan turun ke kotak %d." % (p.name, dest))
                SOUND.play("snake")
                self.glide(p, dest, lambda: self.after_special(p))

    def after_special(self, p):
        if p.pos >= 100:
            self.win(p)
        else:
            self.later(600, self.next_turn)

    def next_turn(self):
        self.turn = (self.turn + 1) % len(self.players)
        self.start_turn()

    def win(self, p):
        self.finished = True
        self.update_info()
        self.pause_btn.config(state="disabled")
        self.menu_btn.config(state="disabled")
        SOUND.play("win")
        WinOverlay(self, p)

    def relayout(self):
        """Menyesuaikan ukuran papan saat layar penuh dihidupkan/dimatikan."""
        app, k = self.app, self.app.k
        # Hitung ulang ukuran papan yang optimal untuk resolusi saat ini.
        size = int(min(app.H - 56 * k - 60, app.W - 400 * k))
        if size < 300:
            size = 300
        # Batasi maksimum agar tidak terlalu besar pada layar sangat besar.
        size = min(size, 1100)
        self.board.resize(size)
        self.board.set_current(self.turn)
        self.status_lbl.config(wraplength=int(app.W - size - 70))
        self.qpanel.resize(size)

    # ---- pause & menu -------------------------------------------------
    def toggle_pause(self):
        self.resume() if self.paused else self.pause()

    def open_menu(self):
        self.pause("☰ MENU PERMAINAN")

    def pause(self, title="⏸ PERMAINAN DIJEDA"):
        if self.paused or self.finished:
            return
        self.paused = True
        self.board.running = self.sea.running = False
        self.pause_btn.config(text="▶ LANJUTKAN")
        ov = tk.Frame(self, bg="#020b18")
        ov.place(x=0, y=0, relwidth=1, relheight=1)
        card = tk.Frame(ov, bg=C["panel"], highlightbackground=C["cyan"],
                        highlightthickness=4, padx=40, pady=24)
        card.place(relx=.5, rely=.5, anchor="center")
        tk.Label(card, text=title, bg=C["panel"], fg=C["cyan"],
                 font=(EMOJI, int(22 * self.app.k), "bold")).pack(pady=(0, 14))
        items = [("▶  LANJUTKAN", self.resume, C["green"]),
                 ("🔄  ULANGI PERMAINAN", self.confirm_restart, C["yellow"]),
                 ("⛶  LAYAR PENUH (F11)", self.app.toggle_fullscreen, C["cyan"]),
                 ("🔊  PENGATURAN SUARA", lambda: SoundDialog(self.app.root), C["turq"]),
                 ("🏠  KEMBALI KE MENU", self.confirm_menu, C["purple"]),
                 ("🚪  KELUAR", self.app.confirm_quit, C["red"])]
        for text, cmd, col in items:
            make_button(card, text, cmd, bg=col, fg="#04223f", size=int(13 * self.app.k),
                        width=24).pack(pady=5)
        ov.lift()
        self.overlay = ov

    def resume(self):
        if not self.paused:
            return
        self.paused = False
        self.board.running = self.sea.running = True
        self.pause_btn.config(text="⏸ PAUSE")
        if self.overlay:
            self.overlay.destroy()
            self.overlay = None

    def confirm_restart(self):
        if messagebox.askyesno("Ulangi Permainan", "Mulai ulang permainan dari awal?"):
            self.app.start_game()

    def confirm_menu(self):
        if messagebox.askyesno("Kembali ke Menu", "Kembali ke menu utama? Permainan akan berakhir."):
            self.app.show_menu()


# ======================================================================
#  ANIMASI KEMENANGAN
# ======================================================================
class WinOverlay(tk.Frame):
    def __init__(self, game, winner):
        super().__init__(game, bg=C["deep"])
        self.place(x=0, y=0, relwidth=1, relheight=1)
        self.lift()
        game.update_idletasks()
        self.W = max(600, game.winfo_width())
        self.H = max(400, game.winfo_height())
        k = game.app.k
        self.cv = tk.Canvas(self, bg=C["deep"], highlightthickness=0)
        self.cv.place(x=0, y=0, relwidth=1, relheight=1)
        cols = [C["cyan"], C["pink"], C["yellow"], C["green"], C["purple"], C["orange"]]
        self.confetti = []
        for _ in range(80):
            x, y = random.randint(0, self.W), random.randint(-self.H, 0)
            s = random.randint(6, 12)
            it = self.cv.create_rectangle(x, y, x + s, y + s * 0.6, fill=random.choice(cols), outline="")
            self.confetti.append([it, x, y, random.uniform(2, 5), random.uniform(0, 6.28), s])
        self.fw, self.rot = [], 0.0
        self.rays = [self.cv.create_polygon(0, 0, 0, 0, 0, 0, fill="#facc15", stipple="gray12", outline="")
                     for _ in range(12)]
        for it in self.rays:
            self.cv.tag_lower(it)
        self.bubs = []
        for _ in range(30):
            x, y, r = random.randint(0, self.W), random.randint(0, self.H), random.randint(4, 12)
            it = self.cv.create_oval(x - r, y - r, x + r, y + r, outline="#a5f3fc")
            self.bubs.append([it, x, y, r, random.uniform(0.8, 2.5)])

        card = tk.Frame(self, bg=C["panel"], highlightbackground=C["yellow"],
                        highlightthickness=4, padx=30, pady=16)
        card.place(relx=.5, rely=.5, anchor="center")
        tk.Label(card, text="🏆 SELAMAT! 🏆", bg=C["panel"], fg=C["yellow"],
                 font=(EMOJI, int(26 * k), "bold")).pack()
        tk.Label(card, text=winner.char, bg=C["panel"], font=(EMOJI, int(48 * k))).pack()
        tk.Label(card, text=winner.name, bg=C["panel"], fg=winner.color,
                 font=(FONT, int(24 * k), "bold")).pack()
        tk.Label(card, text="(%s) mencapai kotak 100 dan menemukan harta karun! 💰" % winner.char_name,
                 bg=C["panel"], fg=C["white"], font=(EMOJI, int(12 * k))).pack(pady=(0, 10))

        grid = tk.Frame(card, bg=C["panel"])
        grid.pack(pady=6)
        heads = ["Pemain", "Kotak", "Benar", "Salah", "Akurasi", "Lempar", "Tangga", "Belut"]
        for c, h in enumerate(heads):
            tk.Label(grid, text=h, bg=C["panel2"], fg=C["cyan"], width=11 if c == 0 else 8,
                     font=(FONT, int(11 * k), "bold")).grid(row=0, column=c, padx=1, pady=1)
        for r, p in enumerate(game.players, start=1):
            tot = p.correct + p.wrong
            acc = "%d%%" % (100 * p.correct // tot) if tot else "-"
            vals = ["%s %s" % (p.char, p.name[:9]), p.pos, p.correct, p.wrong, acc,
                    p.rolls, p.ladders, p.snakes]
            bg = C["panel2"] if p is winner else C["panel"]
            for c, v in enumerate(vals):
                tk.Label(grid, text=str(v), bg=bg, fg=p.color if c == 0 else C["white"],
                         font=(EMOJI if c == 0 else FONT, int(11 * k), "bold")
                         ).grid(row=r, column=c, padx=1, pady=1, sticky="we")

        row = tk.Frame(card, bg=C["panel"])
        row.pack(pady=(12, 0))
        make_button(row, "🔄 MAIN LAGI", game.app.start_game, bg=C["green"],
                    size=int(12 * k)).pack(side="left", padx=6)
        make_button(row, "🏠 MENU", game.app.show_menu, bg=C["purple"], fg="white",
                    size=int(12 * k)).pack(side="left", padx=6)
        make_button(row, "🚪 KELUAR", game.app.confirm_quit, bg=C["red"],
                    size=int(12 * k)).pack(side="left", padx=6)
        self.tick()

    def tick(self):
        if not self.winfo_exists():
            return
        for c in self.confetti:
            c[2] += c[3]
            c[4] += 0.1
            c[1] += math.sin(c[4]) * 2
            if c[2] > self.H:
                c[2], c[1] = -20, random.randint(0, self.W)
            self.cv.coords(c[0], c[1], c[2], c[1] + c[5], c[2] + c[5] * 0.6)
        self.rot += .012
        cx, cy = self.W / 2.0, self.H / 2.0
        reach = math.hypot(self.W, self.H)
        for i, it in enumerate(self.rays):
            a = self.rot + i * math.pi / 6
            self.cv.coords(it, cx, cy, cx + math.cos(a) * reach, cy + math.sin(a) * reach,
                           cx + math.cos(a + .13) * reach, cy + math.sin(a + .13) * reach)
        if random.random() < .045 and len(self.fw) < 220:     # kembang api
            fx, fy = random.randint(int(self.W * .1), int(self.W * .9)), random.randint(int(self.H * .08), int(self.H * .4))
            col = random.choice([C["cyan"], C["pink"], C["yellow"], C["green"], C["orange"], "#ffffff"])
            for _ in range(22):
                a, sp = random.uniform(0, 6.283), random.uniform(1.5, 5.0)
                it = self.cv.create_oval(0, 0, 0, 0, fill=col, outline="")
                self.fw.append([it, fx, fy, math.cos(a) * sp, math.sin(a) * sp, 0, col])
        for pt in self.fw[:]:
            pt[1] += pt[3]
            pt[2] += pt[4]
            pt[4] += .09
            pt[5] += 1
            if pt[5] > 38:
                self.cv.delete(pt[0])
                self.fw.remove(pt)
                continue
            r = 3.2 * (1 - pt[5] / 45.0)
            self.cv.coords(pt[0], pt[1] - r, pt[2] - r, pt[1] + r, pt[2] + r)
            self.cv.itemconfig(pt[0], fill=lerp_color(pt[6], C["deep"], pt[5] / 40.0))
        for b in self.bubs:
            b[2] -= b[4]
            if b[2] < -20:
                b[2], b[1] = self.H + 20, random.randint(0, self.W)
            self.cv.coords(b[0], b[1] - b[3], b[2] - b[3], b[1] + b[3], b[2] + b[3])
        self.after(33, self.tick)


# ======================================================================
#  DIALOG SUARA
# ======================================================================
class SoundDialog(tk.Toplevel):
    def __init__(self, master):
        super().__init__(master, bg=C["panel"], padx=24, pady=18)
        self.title("Pengaturan Suara")
        self.resizable(False, False)
        self.transient(master)
        tk.Label(self, text="🔊 Pengaturan Suara", bg=C["panel"], fg=C["cyan"],
                 font=(EMOJI, 16, "bold")).pack(pady=(0, 10))
        self.var = tk.BooleanVar(value=SOUND.enabled)
        tk.Checkbutton(self, text="Aktifkan efek suara", variable=self.var,
                       command=lambda: setattr(SOUND, "enabled", self.var.get()),
                       bg=C["panel"], fg=C["white"], selectcolor=C["deep"],
                       activebackground=C["panel"], activeforeground=C["white"],
                       font=(FONT, 12, "bold")).pack(pady=4)
        row = tk.Frame(self, bg=C["panel"])
        row.pack(pady=8)
        for text, name in (("🎲 Dadu", "dice"), ("✅ Benar", "correct"),
                           ("❌ Salah", "wrong"), ("🏆 Menang", "win")):
            make_button(row, text, lambda n=name: SOUND.play(n, force=True), bg=C["panel2"],
                        fg="white", size=10, pady=4, padx=8, sound=False).pack(side="left", padx=3)
        if not SOUND.ok:
            tk.Label(self, text="Efek suara hanya tersedia di Windows.", bg=C["panel"],
                     fg=C["orange"], font=(FONT, 10)).pack()
        make_button(self, "Tutup", self.destroy, bg=C["cyan"], size=11, pady=4).pack(pady=(10, 0))
        self.update_idletasks()
        x = master.winfo_rootx() + (master.winfo_width() - self.winfo_width()) // 2
        y = master.winfo_rooty() + (master.winfo_height() - self.winfo_height()) // 2
        self.geometry("+%d+%d" % (x, y))


# ======================================================================
#  LAYAR MENU, PENGATURAN, PILIH KARAKTER
# ======================================================================
class Screen(tk.Frame):
    """Dasar layar menu: latar laut animasi + kartu di tengah."""

    def __init__(self, app, chest=False):
        super().__init__(app.root, bg=C["bg"])
        self.app = app
        self.ocean = OceanCanvas(self, 10, 10, seabed=True, chest=chest, autoresize=True)
        self.ocean.place(x=0, y=0, relwidth=1, relheight=1)
        self.shadow = tk.Frame(self, bg="#010a16")
        self.glow = tk.Frame(self, bg="#0e7490")
        self.card = tk.Frame(self.glow, bg=C["panel"], highlightbackground=C["cyan"],
                             highlightthickness=2, padx=int(34 * app.k), pady=int(20 * app.k))
        self.card.pack(padx=3, pady=3)
        self.glow.place(relx=.5, rely=.46, anchor="center")
        self.shadow.place(in_=self.glow, relx=0, rely=0, relwidth=1, relheight=1, x=9, y=11)
        self.glow.lift()

    def shimmer(self, lb, t):
        """Judul berkilau lembut."""
        if not lb.winfo_exists():
            return
        lb.config(fg=lerp_color(C["cyan"], "#ffffff", .1 + .55 * (math.sin(t * .12) + 1) / 2))
        self.after(80, lambda: self.shimmer(lb, t + 1))

    def title(self, text, sub=None, size=26):
        k = self.app.k
        lb = tk.Label(self.card, text=text, bg=C["panel"], fg=C["cyan"],
                      font=(EMOJI, int(size * k), "bold"))
        lb.pack()
        self.shimmer(lb, 0)
        if sub:
            tk.Label(self.card, text=sub, bg=C["panel"], fg=C["mut"],
                     font=(FONT, int(12 * k))).pack(pady=(0, 10))


class MenuScreen(Screen):
    def __init__(self, app):
        super().__init__(app, chest=True)
        k = app.k
        self.title("🌊 DEEP SEA ADVENTURE 🌊", "Ular Tangga Edukasi  •  Matematika, PJOK & Sejarah", 30)
        items = [("🎮  MULAI PERMAINAN", app.show_setup, C["green"]),
                 ("📖  CARA BERMAIN", self.how_to, C["cyan"]),
                 ("⛶  LAYAR PENUH (F11)", app.toggle_fullscreen, C["orange"]),
                 ("🔊  PENGATURAN SUARA", lambda: SoundDialog(app.root), C["turq"]),
                 ("🚪  KELUAR", app.confirm_quit, C["red"])]
        for text, cmd, col in items:
            make_button(self.card, text, cmd, bg=col, size=int(14 * k), width=26,
                        pady=int(8 * k)).pack(pady=6)

    def how_to(self):
        messagebox.showinfo("Cara Bermain",
            "1. Pilih jumlah pemain (1–4) dan karakter laut favoritmu.\n"
            "2. Saat giliranmu, tekan LEMPAR DADU.\n"
            "3. Jawab soal Matematika / PJOK yang muncul.\n"
            "4. Jawaban BENAR → karakter maju sesuai angka dadu.\n"
            "    Jawaban SALAH → tidak maju, giliran pindah.\n"
            "5. Berhenti di kaki tangga terumbu 🌿 → jawab soal SEJARAH\n"
            "    (kolonialisme & imperialisme). Benar → naik, salah → tetap.\n"
            "6. Berhenti di kepala belut laut 🐍 → jawab soal MATEMATIKA.\n"
            "    Benar → lolos dari jebakan, salah → turun.\n"
            "7. Yang pertama mencapai kotak 100 menemukan harta karun 💰\n\n"
            "Tombol ☰ di atas layar membuka menu jeda.")


class SetupScreen(Screen):
    def __init__(self, app):
        super().__init__(app)
        k = app.k
        self.title("⚙ PENGATURAN PERMAINAN", "Pilih jumlah pemain, mata pelajaran, tingkat soal, dan waktu menjawab")
        tk.Label(self.card, text="Jumlah Pemain", bg=C["panel"], fg=C["yellow"],
                 font=(FONT, int(13 * k), "bold")).pack()
        self.row1 = tk.Frame(self.card, bg=C["panel"])
        self.row1.pack(pady=6)
        self.pbtn = {}
        for n, text in ((1, "1 Player\n(vs Komputer)"), (2, "2 Player"), (3, "3 Player"), (4, "4 Player")):
            b = make_button(self.row1, text, lambda n=n: self.set_n(n), size=int(12 * k),
                            width=13, hover=False, pady=6)
            b.pack(side="left", padx=4)
            self.pbtn[n] = b
        # ---- Pemilih mata pelajaran (Matematika / Penjas Orkes / Campur) ----
        tk.Label(self.card, text="📚 Mata Pelajaran Soal", bg=C["panel"], fg=C["yellow"],
                 font=(FONT, int(13 * k), "bold")).pack(pady=(14, 0))
        self.row_subj = tk.Frame(self.card, bg=C["panel"])
        self.row_subj.pack(pady=6)
        self.sbtn = {}
        subj_label = {"Campur": "🔀 Campur\n(MTK + Penjas)",
                      "Matematika": "🧮 Matematika\nsaja",
                      "Penjas": "🏅 Penjas Orkes\nsaja"}
        for s in SUBJECTS:
            b = make_button(self.row_subj, subj_label[s], lambda s=s: self.set_subject(s),
                            size=int(12 * k), width=15, hover=False, pady=6)
            b.pack(side="left", padx=4)
            self.sbtn[s] = b
        tk.Label(self.card, text="Tingkat Kesulitan Soal Matematika", bg=C["panel"], fg=C["yellow"],
                 font=(FONT, int(13 * k), "bold")).pack(pady=(14, 0))
        self.row2 = tk.Frame(self.card, bg=C["panel"])
        self.row2.pack(pady=6)
        self.lbtn = {}
        for lv in LEVELS:
            b = make_button(self.row2, lv, lambda lv=lv: self.set_level(lv), size=int(12 * k),
                            width=11, hover=False, pady=6)
            b.pack(side="left", padx=4)
            self.lbtn[lv] = b
        tk.Label(self.card, text="Waktu Menjawab Setiap Soal", bg=C["panel"], fg=C["yellow"],
                 font=(FONT, int(13 * k), "bold")).pack(pady=(14, 0))
        self.row3 = tk.Frame(self.card, bg=C["panel"])
        self.row3.pack(pady=6)
        self.tbtn = {}
        for t in (15, 20, 30, 45):
            b = make_button(self.row3, "⏱ %d detik" % t, lambda t=t: self.set_time(t),
                            size=int(12 * k), width=11, hover=False, pady=6)
            b.pack(side="left", padx=4)
            self.tbtn[t] = b
        nav = tk.Frame(self.card, bg=C["panel"])
        nav.pack(pady=(18, 0))
        make_button(nav, "⬅ KEMBALI", app.show_menu, bg=C["purple"], fg="white",
                    size=int(12 * k)).pack(side="left", padx=6)
        make_button(nav, "LANJUT ➜ PILIH KARAKTER", app.show_characters, bg=C["green"],
                    size=int(12 * k)).pack(side="left", padx=6)
        self.refresh()

    def set_n(self, n):
        self.app.cfg["n"] = n
        self.refresh()

    def set_subject(self, s):
        self.app.cfg["subject"] = s
        self.refresh()

    def set_level(self, lv):
        self.app.cfg["level"] = lv
        self.refresh()

    def set_time(self, t):
        self.app.cfg["time"] = t
        self.refresh()

    def refresh(self):
        def style(b, sel, col):
            b.config(bg=col if sel else C["panel2"], fg="#04223f" if sel else "white",
                     relief="sunken" if sel else "raised")
        for n, b in self.pbtn.items():
            style(b, n == self.app.cfg["n"], C["cyan"])
        for s, b in self.sbtn.items():
            style(b, s == self.app.cfg.get("subject", "Campur"), C["turq"])
        for lv, b in self.lbtn.items():
            style(b, lv == self.app.cfg["level"], C["orange"])
        for t, b in self.tbtn.items():
            style(b, t == self.app.cfg["time"], C["green"])


class CharacterScreen(Screen):
    def __init__(self, app):
        super().__init__(app)
        k = app.k
        self.n = app.cfg["n"]
        self.title("🐠 PILIH KARAKTER", "Tulis nama pemain, beri nama karaktermu sendiri (opsional), lalu pilih karakternya", 24)
        self.sel = list(range(self.n))
        self.names, self.char_names, self.btns = [], [], []
        for i in range(self.n):
            row = tk.Frame(self.card, bg=C["panel"])
            row.pack(pady=4, fill="x")
            tk.Label(row, text="●", fg=PLAYER_COLORS[i], bg=C["panel"],
                     font=(FONT, int(24 * k))).pack(side="left")
            nv = tk.StringVar(value="Pemain %d" % (i + 1))
            nv.trace_add("write", lambda *a, v=nv: v.set(v.get()[:12]) if len(v.get()) > 12 else None)
            tk.Label(row, text="✏ Nama:", bg=C["panel"], fg=C["yellow"],
                     font=(EMOJI, int(11 * k), "bold")).pack(side="left", padx=(6, 2))
            ent = tk.Entry(row, textvariable=nv, width=12, justify="center", relief="sunken", bd=3,
                           font=(FONT, int(13 * k), "bold"), bg=C["deep"], fg=C["white"],
                           insertbackground=C["white"])
            ent.bind("<FocusIn>", lambda e: e.widget.select_range(0, "end"))
            ent.pack(side="left", padx=(0, 8), ipady=4)
            self.names.append(nv)
            # Field untuk memberi nama karakter sendiri (opsional)
            cv = tk.StringVar(value="")
            cv.trace_add("write", lambda *a, v=cv: v.set(v.get()[:16]) if len(v.get()) > 16 else None)
            tk.Label(row, text="🏷 Nama Karakter:", bg=C["panel"], fg=C["cyan"],
                     font=(EMOJI, int(10 * k), "bold")).pack(side="left", padx=(6, 2))
            cent = tk.Entry(row, textvariable=cv, width=14, justify="center", relief="sunken", bd=3,
                            font=(FONT, int(12 * k), "bold"), bg=C["deep"], fg=C["white"],
                            insertbackground=C["white"])
            cent.pack(side="left", padx=(0, 8), ipady=4)
            self.char_names.append(cv)
            bl = []
            for j, (emo, nm) in enumerate(CHARACTERS):
                b = make_button(row, "%s\n%s" % (emo, nm), lambda i=i, j=j: self.pick(i, j),
                                bg=C["panel2"], fg="white", size=int(10 * k), width=10, pady=3, padx=3,
                                font=(EMOJI, int(10 * k), "bold"))
                b.pack(side="left", padx=2)
                bl.append(b)
            self.btns.append(bl)
        self.cpu_idx = None
        if self.n == 1:
            row = tk.Frame(self.card, bg=C["panel"])
            row.pack(pady=4, fill="x")
            tk.Label(row, text="●", fg=PLAYER_COLORS[1], bg=C["panel"],
                     font=(FONT, int(24 * k))).pack(side="left")
            self.cpu_lbl = tk.Label(row, bg=C["panel"], fg=C["white"],
                                    font=(EMOJI, int(13 * k), "bold"))
            self.cpu_lbl.pack(side="left", padx=8)
        nav = tk.Frame(self.card, bg=C["panel"])
        nav.pack(pady=(14, 0))
        make_button(nav, "⬅ KEMBALI", app.show_setup, bg=C["purple"], fg="white",
                    size=int(12 * k)).pack(side="left", padx=6)
        make_button(nav, "🚀 MULAI PETUALANGAN!", self.go, bg=C["green"],
                    size=int(12 * k)).pack(side="left", padx=6)
        self.refresh()

    def pick(self, i, j):
        if j in self.sel and self.sel[i] != j:
            return  # dipakai pemain lain
        self.sel[i] = j
        self.refresh()

    def refresh(self):
        for i, bl in enumerate(self.btns):
            for j, b in enumerate(bl):
                if self.sel[i] == j:
                    b.config(bg=PLAYER_COLORS[i], fg="#04223f", state="normal", relief="sunken")
                elif j in self.sel:
                    b.config(bg="#12263f", fg="#51627a", state="disabled", relief="flat")
                else:
                    b.config(bg=C["panel2"], fg="white", state="normal", relief="raised")
        if self.n == 1:
            if self.cpu_idx is None or self.cpu_idx in self.sel:
                free = [j for j in range(len(CHARACTERS)) if j not in self.sel]
                self.cpu_idx = random.choice(free)
            emo, nm = CHARACTERS[self.cpu_idx]
            self.cpu_lbl.config(text="🤖 Komputer  →  %s %s" % (emo, nm))

    def go(self):
        players = []
        for i in range(self.n):
            name = self.names[i].get().strip() or "Pemain %d" % (i + 1)
            char_custom = self.char_names[i].get().strip()
            emo, nm = CHARACTERS[self.sel[i]]
            # Jika pemain mengisi nama karakter, gunakan itu; jika tidak, gunakan default karakter.
            final_name = char_custom if char_custom else nm
            players.append((name, emo, final_name, False))
        if self.n == 1:
            emo, nm = CHARACTERS[self.cpu_idx]
            players.append(("Komputer", emo, nm, True))
        self.app.cfg["players"] = players
        self.app.start_game()


# ======================================================================
#  APLIKASI
# ======================================================================
class App:
    def __init__(self):
        self.root = tk.Tk()
        self.root.title("Ular Tangga Edukasi - Deep Sea Adventure")
        self.root.configure(bg=C["bg"])
        sw, sh = self.root.winfo_screenwidth(), self.root.winfo_screenheight()
        self.W, self.H = min(1280, sw - 40), min(780, sh - 100)
        self.k = max(0.8, min(1.4, self.H / 760.0))   # skala font sesuai resolusi
        self.root.geometry("%dx%d+%d+%d" % (self.W, self.H, (sw - self.W) // 2,
                                            max(0, (sh - self.H) // 2 - 25)))
        self.root.resizable(False, False)
        self.root.protocol("WM_DELETE_WINDOW", self.quit)
        self.win_W, self.win_H, self.win_geo = self.W, self.H, self.root.geometry()
        self.fullscreen = False
        self.root.bind("<F11>", self.toggle_fullscreen)
        self.root.bind("<Escape>", self.exit_fullscreen)
        self.cfg = {"n": 2, "level": "Campur", "subject": "Campur", "time": 20, "players": []}
        self.current = None
        self.show_menu()

    def switch(self, screen):
        if self.current is not None:
            self.current.destroy()
        self.current = screen
        screen.pack(fill="both", expand=True)

    def show_menu(self):
        self.switch(MenuScreen(self))

    def show_setup(self):
        self.switch(SetupScreen(self))

    def show_characters(self):
        self.switch(CharacterScreen(self))

    def start_game(self):
        self.switch(GameScreen(self))

    def toggle_fullscreen(self, event=None):
        r = self.root
        self.fullscreen = not self.fullscreen
        r.resizable(True, True)
        if self.fullscreen:
            self.win_geo = r.geometry()
            r.attributes("-fullscreen", True)
        else:
            r.attributes("-fullscreen", False)
            r.geometry(self.win_geo)
        r.update_idletasks()
        if self.fullscreen:
            self.W, self.H = r.winfo_screenwidth(), r.winfo_screenheight()
        else:
            self.W, self.H = self.win_W, self.win_H
            r.resizable(False, False)
        self.k = max(0.8, min(1.4, self.H / 760.0))
        r.update_idletasks()
        if isinstance(self.current, GameScreen):
            self.current.relayout()
        elif isinstance(self.current, Screen):
            # Redraw ocean background at new size for menu / setup / character screens
            try:
                oc = self.current.ocean
                oc.W, oc.H = max(50, self.W), max(50, self.H)
                oc.config(width=oc.W, height=oc.H)
                oc.rebuild()
            except Exception:
                pass

    def exit_fullscreen(self, event=None):
        if self.fullscreen:
            self.toggle_fullscreen()

    def confirm_quit(self):
        if messagebox.askyesno("Keluar", "Yakin ingin keluar dari permainan?"):
            self.quit()

    def quit(self):
        self.root.destroy()

    def run(self):
        self.root.mainloop()


if __name__ == "__main__":
    App().run()
