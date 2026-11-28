"""For 5 <= h <= 13 and 2 <= j <= h-2: do the dependent 6-sets of C_(2^j) form a 4-design?
By 3-transitivity it suffices to count, for every c, the dependent 6-sets through {0, inf, 1, c}.
A point x is a base point when {0, inf, 1, c, x} is dependent; then every 6-set through it counts."""
from math import comb
from twist_pencil import run
for h in range(5, 14):
    for j in range(2, h - 1):
        q, st = run(h, j)
        vals = {lam + comb(q - 3, 2) - comb(q - 3 - base, 2) for lam, a1, base, mx in st.values()}
        print(f"h={h} j={j:2d} design={len(vals) == 1} values={sorted(vals)[:4]}{'...' if len(vals) > 4 else ''}")
