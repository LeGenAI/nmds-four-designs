"""TikZ bar chart of Delta_k = n_k(D_sigma) - n_k(D_4) for the invariant n_k of Section 6.4.

n_k is the number of unordered pairs of disjoint triples of the derived packing at a 3-set that are met by exactly k
further triples.  For q = 32, 128, 512 the script plots Delta_k, k = 4..9 (red: positive, more pairs for D_sigma;
blue: negative), checks that sum_k Delta_k = 0 and sum_k k Delta_k = 0, and prints Delta to stderr.
Data: ../data/compare_5_9.log (written by compare.py 5 7 9).

Usage: python3 fig_delta.py ../data/compare_5_9.log > ../figures/fig_delta.tex
"""
import ast
import re
import sys

data = {}
for line in open(sys.argv[1]):
    m = re.match(r"q=(\d+) (D_\w+) \(tau=(\d+)\): (\d+) triples; transversal distribution (\{[^}]*\})", line)
    if m:
        data[(int(m[1]), "D4" if m[2] == "D_4" else "Ds")] = ast.literal_eval(m[5])
qs = sorted({q for q, _ in data})
assert qs == [32, 128, 512]
KS = list(range(4, 10))
delta = {q: [data[(q, "Ds")].get(k, 0) - data[(q, "D4")].get(k, 0) for k in KS] for q in qs}
for q in qs:
    assert sum(delta[q]) == 0 and sum(k * d for k, d in zip(KS, delta[q])) == 0
    assert any(delta[q])
    print(f"% q={q} Delta_4..9 = {delta[q]}", file=sys.stderr)

# per panel: unit, tick step (in units), half-range (in units)
SCALE = {32: (1, 50), 128: (1000, 5), 512: (100000, 1)}
UNIT = {32: r"$\Delta_k$", 128: r"$\Delta_k$ ($\times10^3$)", 512: r"$\Delta_k$ ($\times10^5$)"}
PW, H = 3.1, 3.4
GAP = 1.15
BW = 0.36
POS, NEG = "red!75!black", "blue!70!black"

out = [r"\begin{tikzpicture}[x=1cm,y=1cm]"]
for p, q in enumerate(qs):
    unit, step = SCALE[q]
    half = 1.08 * max(abs(d) for d in delta[q]) / unit
    x0 = p * (PW + GAP)

    def y(v):
        return v / unit / half * (H / 2)

    out.append(rf"\begin{{scope}}[xshift={x0:.3f}cm]")
    t = -int(half // step) * step
    while t <= half:
        out.append(rf"\draw[black!12,line width=0.3pt] (0,{y(t * unit):.3f}) -- ({PW:.3f},{y(t * unit):.3f});")
        out.append(rf"\node[anchor=east,font=\scriptsize] at (-0.04,{y(t * unit):.3f}) {{${t}$}};")
        t += step
    out.append(rf"\draw[black!60,line width=0.4pt] (0,{-H / 2:.3f}) -- (0,{H / 2:.3f});")
    out.append(rf"\draw[black!70,line width=0.5pt] (0,0) -- ({PW:.3f},0);")
    slot = PW / len(KS)
    for i, (k, d) in enumerate(zip(KS, delta[q])):
        xc = (i + 0.5) * slot
        if d:
            out.append(rf"\fill[{POS if d > 0 else NEG}] ({xc - BW / 2:.3f},0) rectangle ({xc + BW / 2:.3f},{y(d):.3f});")
        out.append(rf"\node[font=\scriptsize] at ({xc:.3f},{-H / 2 - 0.22:.3f}) {{${k}$}};")
    out.append(rf"\node[font=\scriptsize] at ({PW / 2:.3f},{-H / 2 - 0.6:.3f}) {{$k$}};")
    out.append(rf"\node[font=\small] at ({PW / 2:.3f},{H / 2 + 0.35:.3f}) {{({'abc'[p]}) $q={q}$}};")
    widest = max(len(str(-int(half // step) * step)), len(str(int(half // step) * step)))
    out.append(rf"\node[font=\scriptsize,rotate=90] at ({-(0.4 + 0.16 * widest):.2f},0) {{{UNIT[q]}}};")
    out.append(r"\end{scope}")
out.append(r"\end{tikzpicture}")
print("\n".join(out))
