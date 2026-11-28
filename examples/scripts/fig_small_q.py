"""TikZ for the figure 'the projective line PG(1, q) and PGammaL(2, q) for q = 2, 3, 4'.

Top row: the plane F_q^2 and its q+1 lines through the origin, which are the points of PG(1, q), labelled by the
slope t (the line {(x, tx)}, and t = inf for x = 0).
Each line is drawn as a ray from the origin carrying its q-1 nonzero points (x, tx), x in F_q^* (F_4 = {0, 1, w, w^2}).
Bottom row: the q+1 points as the vertices of a regular simplex (triangle, tetrahedron, 4-simplex).  For q <= 4,
PGammaL(2, q) acts on PG(1, q) as the full symmetric group, which is the symmetry group of the simplex.

Usage: python3 fig_small_q.py > ../figures/fig_small_q.tex
"""
import math
from itertools import permutations

# GF(4) = {0, 1, w, w^2}, encoded 0, 1, 2, 3 with w^2 = w + 1
MUL4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
COL = {"inf": "black", "0": "blue!70!black", "1": "red!75!black", "2": "green!50!black", "3": "orange!85!black"}
NAME = {2: {"inf": r"\infty", "0": "0", "1": "1"},
        3: {"inf": r"\infty", "0": "0", "1": "1", "2": "2"},
        4: {"inf": r"\infty", "0": "0", "1": "1", "2": r"\omega", "3": r"\omega^2"}}


def mobius_group_size(q):
    """|PGammaL(2,q)| acting on PG(1,q), computed by brute force, and the number of points."""
    if q in (2, 3):
        add = lambda a, b: (a + b) % q          # noqa: E731
        mul = lambda a, b: (a * b) % q          # noqa: E731
        frobs = [lambda x: x]
    else:
        add = lambda a, b: a ^ b                # noqa: E731
        mul = lambda a, b: MUL4[a][b]           # noqa: E731
        frobs = [lambda x: x, lambda x: MUL4[x][x]]
    INF = q
    pts = list(range(q + 1))
    inv = {a: next(b for b in range(1, q) if mul(a, b) == 1) for a in range(1, q)}
    perms = set()
    for a, b, c, d in ((a, b, c, d) for a in range(q) for b in range(q) for c in range(q) for d in range(q)):
        if add(mul(a, d), mul(b, c)) == 0 and q % 2 == 0 or (q % 2 == 1 and (mul(a, d) - mul(b, c)) % q == 0):
            continue
        for f in frobs:
            img = []
            for t in pts:
                if t == INF:
                    num, den = a, c
                else:
                    tf = f(t)
                    num, den = add(mul(a, tf), b), add(mul(c, tf), d)
                img.append(INF if den == 0 else mul(num, inv[den]) if num else 0)
            perms.add(tuple(img))
    return len(perms), len(pts)


for q in (2, 3, 4):
    n, m = mobius_group_size(q)
    assert n == math.factorial(m), (q, n)

out = [r"\begin{tikzpicture}[x=1cm,y=1cm,",
       r"  gp/.style={circle,inner sep=0pt,minimum size=4.6pt},",
       r"  og/.style={circle,draw=black!60,fill=white,inner sep=0pt,minimum size=4.6pt,line width=0.5pt},",
       r"  vx/.style={circle,inner sep=0pt,minimum size=6.4pt},",
       r"  lab/.style={font=\scriptsize}]"]
COLS = (0.0, 4.0, 8.0)
TOPY, BOTY = 0.0, -3.9


# ---- top row: the planes.  Each line {(x, tx)} (t = inf: {(0, x)}) through the origin is drawn as a ray from the
# origin carrying its q-1 nonzero points; the rays for t = 0, 1, inf point right, up-right and up in every panel.
ANGLES = {"0": 0, "1": 45, "inf": 90}
EXTRA = {2: {}, 3: {"2": 225}, 4: {"2": 162, "3": 234}}
SUB = {2: r"$\F_2^2$", 3: r"$\F_3^2$", 4: r"$\F_4^2$, $\omega^2=\omega+1$"}
L = 1.02


def rays(q, cx, cy):
    res = []
    angles = dict(ANGLES, **EXTRA[q])
    radii = [L] if q == 2 else [0.44 + (L - 0.44) * k / (q - 2) for k in range(q - 1)]
    for t, ang in angles.items():
        th = math.radians(ang)
        ux, uy = math.cos(th), math.sin(th)
        res.append(rf"\draw[{COL[t]},line width=1.1pt] ({cx},{cy}) -- ({cx + L * ux:.3f},{cy + L * uy:.3f});")
        for rr in radii:
            res.append(rf"\node[gp,fill={COL[t]}] at ({cx + rr * ux:.3f},{cy + rr * uy:.3f}) {{}};")
        anchor = "south" if abs(ux) < 0.2 else ("west" if ux > 0 else "east")
        if t == "1":
            anchor = "south west"
        res.append(rf"\node[lab,text={COL[t]},anchor={anchor},inner sep=1.5pt] at ({cx + 1.1 * ux:.3f},{cy + 1.1 * uy:.3f}) "
                   rf"{{$t={NAME[q][t]}$}};")
    res.append(rf"\node[og] at ({cx},{cy}) {{}};")
    res.append(rf"\node[lab] at ({cx},{TOPY - 1.95}) {{{SUB[q]}}};")
    return res


for i, q in enumerate((2, 3, 4)):
    out += rays(q, COLS[i] + (1.35 if i < 2 else 1.45), TOPY - 0.35)

# ---- bottom row: simplices
# triangle
r = 1.0
tri = {"inf": (0, 1), "0": (-math.sqrt(3) / 2, -0.5), "1": (math.sqrt(3) / 2, -0.5)}
ox, oy = COLS[0] + 1.35, BOTY + 0.05
P = {k: (ox + r * a, oy + r * b) for k, (a, b) in tri.items()}
out.append(r"\draw[black!55,line width=0.7pt] " + " -- ".join(f"({x:.3f},{y:.3f})" for x, y in P.values()) + " -- cycle;")
for k, (x, y) in P.items():
    out.append(rf"\node[vx,fill={COL[k]}] at ({x:.3f},{y:.3f}) {{}};")
for k, (dx, dy) in (("inf", (0, 0.3)), ("0", (-0.25, -0.22)), ("1", (0.25, -0.22))):
    out.append(rf"\node[lab] at ({P[k][0] + dx:.3f},{P[k][1] + dy:.3f}) {{${NAME[2][k]}$}};")
out.append(rf"\node[lab,align=center] at ({ox},{BOTY - 1.6}) {{$\PGL(2,2)\cong S_3$\\ order $6=3\cdot2\cdot1$}};")

# tetrahedron (perspective)
ox, oy = COLS[1] + 1.35, BOTY - 0.05
V = {"inf": (0.0, 1.15), "0": (-1.05, -0.55), "1": (1.0, -0.6), "2": (0.3, -0.1)}
P = {k: (ox + a, oy + b) for k, (a, b) in V.items()}
edges = [("inf", "0"), ("inf", "1"), ("0", "1"), ("inf", "2"), ("0", "2"), ("1", "2")]
for a, b in edges:
    style = "black!45,dashed,line width=0.6pt" if "2" in (a, b) and a != "inf" else "black!55,line width=0.7pt"
    out.append(rf"\draw[{style}] ({P[a][0]:.3f},{P[a][1]:.3f}) -- ({P[b][0]:.3f},{P[b][1]:.3f});")
for k, (x, y) in P.items():
    out.append(rf"\node[vx,fill={COL[k]}] at ({x:.3f},{y:.3f}) {{}};")
for k, (dx, dy) in (("inf", (0, 0.3)), ("0", (-0.25, -0.22)), ("1", (0.25, -0.22)), ("2", (0.18, 0.24))):
    out.append(rf"\node[lab] at ({P[k][0] + dx:.3f},{P[k][1] + dy:.3f}) {{${NAME[3][k]}$}};")
out.append(rf"\node[lab,align=center] at ({ox},{BOTY - 1.6}) {{$\PGL(2,3)\cong S_4$\\ order $24=4\cdot3\cdot2$}};")

# 4-simplex: pentagon with all diagonals
ox, oy = COLS[2] + 1.6, BOTY + 0.05
order5 = ["inf", "1", "3", "2", "0"]
P = {}
for k, t in enumerate(order5):
    th = math.pi / 2 - 2 * math.pi * k / 5
    P[t] = (ox + 1.0 * math.cos(th), oy + 1.0 * math.sin(th))
for a, b in ((a, b) for i, a in enumerate(order5) for b in order5[i + 1:]):
    out.append(rf"\draw[black!50,line width=0.6pt] ({P[a][0]:.3f},{P[a][1]:.3f}) -- ({P[b][0]:.3f},{P[b][1]:.3f});")
for t, (x, y) in P.items():
    out.append(rf"\node[vx,fill={COL[t]}] at ({x:.3f},{y:.3f}) {{}};")
    dx, dy = (x - ox) * 0.3, (y - oy) * 0.3
    out.append(rf"\node[lab] at ({x + dx:.3f},{y + dy:.3f}) {{${NAME[4][t]}$}};")
out.append(rf"\node[lab,align=center] at ({ox},{BOTY - 1.6}) {{$\PGL(2,4)\cong A_5$, $\PGaL(2,4)\cong S_5$\\ order $120=2\cdot5\cdot4\cdot3$}};")

for i, q in enumerate((2, 3, 4)):
    cx = COLS[i] + (1.35 if i < 2 else 1.5)
    out.append(rf"\node[font=\small] at ({cx},{TOPY + 1.4}) {{({'abc'[i]}) $q={q}$}};")
out.append(r"\end{tikzpicture}")
print("\n".join(out))
