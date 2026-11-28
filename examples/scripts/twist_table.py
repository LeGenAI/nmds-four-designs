"""Table of the twists C_(2^j), 1 <= j <= h-1, for 5 <= h <= HMAX (default 13).

For 2 <= j <= h-2 the pencils through {0, inf, 1, c} (twist_pencil.run in ../../twists/scripts) decide:
  D  near-MDS, and the dependent 6-sets form a 4-design (lambda printed);
  P  some 5 points are dependent (some pencil vanishes at a fifth point);
  Z  any 5 points are independent, but some member has at least 7 zeros.
j = 1 gives dimension 5 and j = h-1 an MDS code (Lemma 5.5).

Usage: python3 twist_table.py [HMAX]
"""
import os
import sys
from math import comb

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "twists", "scripts"))
from twist_pencil import run  # noqa: E402

hmax = int(sys.argv[1]) if len(sys.argv) > 1 else 13
for h in range(5, hmax + 1):
    row = {1: "5", h - 1: "M"}
    lam_design = None
    for j in range(2, h - 1):
        q, st = run(h, j)
        vals = {lam + comb(q - 3, 2) - comb(q - 3 - base, 2) for lam, a1, base, mx in st.values()}
        base = max(v[2] for v in st.values())
        mx = max(v[3] for v in st.values())
        if base == 0 and mx <= 2:
            assert len(vals) == 1
            row[j] = "D"
            lam_design = vals.pop()
        elif base > 0:
            row[j] = "P"
        else:
            row[j] = "Z"
    print(f"h={h:2d} q={1 << h:5d} lambda={lam_design} " + " ".join(f"{j}:{row[j]}" for j in range(1, h)), flush=True)
