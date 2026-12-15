"""Rotate two of the four unit vectors in the paper's non-PSD example.

Install Pillow and run python make_motion.py to rebuild motion.gif beside this file.
"""

from itertools import permutations
from math import cos, factorial, pi, prod, sin, tau
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY, TEXT, MUTED, GRID = "#0B192B", "#FFF4DD", "#A9BDCF", "#274157"
TEAL, AMBER, CORAL = "#49DBCF", "#FFC85A", "#FF8776"


@lru_cache(None)
def face(size, style):
    choices = {
        "regular": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "mono": ("consola.ttf", "DejaVuSansMono.ttf"),
    }
    for name in choices[style]:
        try:
            return ImageFont.truetype(name, size * S)
        except OSError:
            pass
    raise OSError("Please install Segoe UI and Consolas, or DejaVu Sans and Mono.")


def label(d, x, y, text, size, color=TEXT, style="regular", anchor="mm"):
    d.text((round(x*S), round(y*S)), text, font=face(size, style),
           fill=color, anchor=anchor)


def line(d, points, color, width=1):
    d.line([(round(x*S), round(y*S)) for x, y in points],
           fill=color, width=round(width*S), joint="curve")


def dot(d, x, y, r, color):
    d.ellipse(tuple(round(p*S) for p in (x-r, y-r, x+r, y+r)), fill=color)


def box(d, x1, y1, x2, y2, r, fill, border=None, width=1):
    d.rounded_rectangle(tuple(round(p*S) for p in (x1, y1, x2, y2)),
                        round(r*S), fill=fill, outline=border, width=round(width*S))


def permanent(matrix):
    return sum(prod(row[j] for row, j in zip(matrix, p))
               for p in permutations(range(len(matrix))))


def data(theta):
    # The four directions are 0, theta, pi/2 and pi/2 + theta.
    c, s = cos(theta), sin(theta)
    g = [[1, c, 0, -s], [c, 1, s, 0], [0, s, 1, c], [-s, 0, c, 1]]
    absolute = [[abs(v) for v in row] for row in g]
    # The normalized Hadamard basis diagonalizes C. The least
    # eigenvalue is attained at the alternating vector (+,-,+,-).
    least = 1 - c - s
    for i, row in enumerate(absolute):
        assert abs(sum(v*(-1)**j for j, v in enumerate(row)) - least*(-1)**i) < 1e-10
    p, q = permanent(g), permanent(absolute)
    assert abs(p - (4 - sin(2*theta)**2)) < 1e-10
    assert abs(q - 4) < 1e-10
    # A simultaneous row and column permutation turns A into G + J4 + J4
    # as a direct sum, with each all-ones matrix contributing a factor of 4!.
    full = factorial(4)**2 * p
    assert full >= q >= p - 1e-10
    return g, absolute, p, q, least, full


def polar(angle, r):
    return 168 + r*cos(angle), 224 - r*sin(angle)


def compass(d, theta):
    label(d, 168, 30, "Two right angles", 23, TEXT, "bold")
    line(d, [polar(pi*i/120, 115) for i in range(121)], GRID, 1.5)
    line(d, [(28, 224), (308, 224)], GRID, 1)
    for i in range(13):
        line(d, [polar(pi*i/12, 111), polar(pi*i/12, 119)], MUTED)
    for i in (0, 2, 1, 3):
        angle = pi/2*(i//2) + (i % 2)*theta
        color = AMBER if i % 2 else TEAL
        end = polar(angle, 115)
        line(d, [polar(0, 0), end], color, 3.5)
        dot(d, *end, 5, color)
    for i in range(4):
        angle = pi/2*(i//2) + (i % 2)*theta
        color = AMBER if i % 2 else TEAL
        pos = polar(angle, 136 if i % 2 else 83)
        dot(d, *pos, 12, NAVY)
        label(d, *pos, str(i+1), 18, color, "bold")
    dot(d, *polar(0, 0), 5, TEXT)
    label(d, 168, 276, f"{theta*180/pi:.1f}°", 27, AMBER, "mono")
    label(d, 168, 322, "1 and 3 stay fixed", 18, TEAL)
    label(d, 168, 353, "2 and 4 rotate", 18, AMBER)


def grid(d, x, matrix, title, highlight):
    label(d, x, 30, title, 22, TEXT, "bold")
    for i, row in enumerate(matrix):
        for j, v in enumerate(row):
            a, b = x + (j-1.5)*57, 84 + 42*i
            special = abs(i - j) == 3
            color = highlight if special else (MUTED if v == 0 else TEXT)
            box(d, a-27, b-19, a+27, b+19, 5, "#152F46", color if special else None)
            v = v if abs(v) >= 0.005 else 0
            label(d, a, b, f"{v:.2f}", 17, color, "mono")


def draw_frame(d, phase):
    theta = pi/4*(1 + sin(tau*phase))
    g, absolute, p, q, least, full = data(theta)
    compass(d, theta)
    line(d, [(333, 25), (333, 386)], GRID)
    grid(d, 464, g, "Inner products   G", CORAL)
    grid(d, 706, absolute, "Magnitudes   C", AMBER)
    for x, v, eig, color in [(464, p, 0, TEAL), (706, q, least, CORAL)]:
        label(d, x, 259, "Smallest eigenvalue", 16, MUTED)
        label(d, x, 290, f"{eig if abs(eig) > 0.0005 else 0:.3f}", 25, color, "mono")
        label(d, x, 332, f"Permanent   {v:.3f}", 19)
    line(d, [(352, 355), (817, 355)], GRID)
    label(d, 585, 382, f"Full matrix    per(A) = {full:,.1f}", 21, AMBER, "bold")


def render(count=112):
    frames = []
    for i in range(count):
        img = Image.new("RGB", (W*S, H*S), NAVY)
        draw_frame(ImageDraw.Draw(img), i / count)
        frames.append(img.resize((W, H), Image.Resampling.LANCZOS))
    # A single palette keeps stationary lines and text stable between frames.
    sample = Image.new("RGB", (W, H*6))
    for j in range(6):
        sample.paste(frames[j*count//6], (0, j*H))
    palette = sample.quantize(colors=128)
    frames = [im.quantize(palette=palette, dither=Image.Dither.NONE) for im in frames]
    path = Path(__file__).with_name("motion.gif")
    frames[0].save(path, save_all=True, append_images=frames[1:],
                   duration=70, loop=0, disposal=1, optimize=True)


if __name__ == "__main__":
    render()
