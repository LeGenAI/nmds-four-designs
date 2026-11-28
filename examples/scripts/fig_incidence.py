"""TikZ for the figure 'blocks through a 4-set' as incidence matrices (q = 32, T = {inf, 0, 1, alpha}).

Rows: the 12 blocks of D_4 (panel a) and of D_8 (panel b) that contain T.  Columns: the 33 points of PG(1, 32),
in the order
    T = (inf, 0, 1, alpha) | 12 pairs (x, mu(x)) of the involution mu = mu_alpha | mu(T) = (1+a, a/(1+a), 1/a, a^2), sqrt(a)
so the last five columns are the unpaired points.  A filled square marks a point of T (in every block), a dot
the two further points of a block.

Usage: python3 fig_incidence.py > ../figures/fig_incidence.tex
"""
from gf import Field, blocks_through

F = Field(5)
q, INF = F.q, F.INF
c = 2
T = (INF, 0, 1, c)
mu = ((1 ^ c, c), (1, 1 ^ c))


def label(P):
    if P == INF:
        return r"\infty"
    if P == 0:
        return "0"
    i = int(F.log[P])
    return "1" if i == 0 else (r"\alpha" if i == 1 else rf"\alpha^{{{i}}}")


blocks = {}
unp = None
for name, tau in (("D4", 4), ("D8", 8)):
    bl, u = blocks_through(F, tau, T)
    blocks[name] = [tuple(sorted(B - set(T))) for B in bl]
    assert unp is None or set(u) == unp
    unp = set(u)
fixed = [P for P in F.points() if F.apply(mu, P) == P]
assert len(fixed) == 1
image_T = [F.apply(mu, t) for t in T]
assert set(image_T) | set(fixed) == unp
pairs = sorted(blocks["D4"], key=lambda p: min(int(F.log[x]) for x in p))
cols = list(T)
for a, b in pairs:
    assert F.apply(mu, a) == b
    cols += sorted((a, b), key=lambda x: int(F.log[x]))
cols += image_T + fixed
assert len(cols) == 33 and len(set(cols)) == 33
pos = {P: k for k, P in enumerate(cols)}

CW, RH = 0.30, 0.30          # cell width and height (cm)
NR = 12


def panel(name, yshift, title, colour):
    rows = sorted(blocks[name], key=lambda p: min(pos[x] for x in p))
    out = [rf"\begin{{scope}}[yshift={yshift}cm]"]
    top = NR * RH
    # shaded column groups
    out.append(rf"\fill[black!10] (0,0) rectangle ({4 * CW:.3f},{top:.3f});")
    out.append(rf"\fill[black!6] ({28 * CW:.3f},0) rectangle ({33 * CW:.3f},{top:.3f});")
    # grid
    for r in range(NR + 1):
        out.append(rf"\draw[black!25,line width=0.2pt] (0,{r * RH:.3f}) -- ({33 * CW:.3f},{r * RH:.3f});")
    for k in range(34):
        w = "0.6pt" if k in (0, 4, 28, 33) else "0.2pt"
        col = "black!60" if k in (0, 4, 28, 33) else "black!25"
        out.append(rf"\draw[{col},line width={w}] ({k * CW:.3f},0) -- ({k * CW:.3f},{top:.3f});")
    for r, (a, b) in enumerate(rows):
        y = top - (r + 0.5) * RH
        for k in range(4):
            out.append(rf"\node[tsq] at ({(k + 0.5) * CW:.3f},{y:.3f}) {{}};")
        for x in (a, b):
            out.append(rf"\node[dot,fill={colour}] at ({(pos[x] + 0.5) * CW:.3f},{y:.3f}) {{}};")
    # column labels
    for P, k in pos.items():
        out.append(rf"\node[lab,rotate=90,anchor=west] at ({(k + 0.5) * CW:.3f},{top + 0.06:.3f}) {{${label(P)}$}};")
    out.append(rf"\node[anchor=east,font=\small] at (-0.15,{top / 2:.3f}) {{{title}}};")
    out.append(r"\end{scope}")
    return out


lines = [r"\begin{tikzpicture}[x=1cm,y=1cm,",
         r"  tsq/.style={fill=black,rectangle,inner sep=0pt,minimum size=5pt},",
         r"  dot/.style={circle,inner sep=0pt,minimum size=5.4pt},",
         r"  lab/.style={font=\tiny,inner sep=1pt}]"]
lines += panel("D4", 0, r"(a) $\cD_4$", "blue!70!black")
gap = NR * RH + 1.25
lines += panel("D8", -gap, r"(b) $\cD_8$", "red!75!black")
# braces under panel (b)
yb = -gap - 0.12
for k0, k1, text in ((0, 4, r"$T$"), (4, 28, r"the other $24$ points, in pairs $\{x,\mu_\alpha(x)\}$"),
                     (28, 33, r"unpaired")):
    lines.append(rf"\draw[decorate,decoration={{brace,mirror,amplitude=3pt}}] ({k0 * CW + 0.03:.3f},{yb:.3f}) -- "
                 rf"({k1 * CW - 0.03:.3f},{yb:.3f}) node[midway,below=3pt,font=\scriptsize] {{{text}}};")
lines.append(r"\end{tikzpicture}")
print("\n".join(lines))
