"""LaTeX for Tables 1 and 2 of Section 6 and for the values n_k of Section 6.4, from the computed data.

  python3 make_tables.py twists ../data/twist_table_5_13.log
  python3 make_tables.py gen32
  python3 make_tables.py transversals ../data/compare_5_9.log
"""
import ast
import re
import sys


def fmt(n):
    s = f"{n:,}"
    return s.replace(",", "{,}")


def twists(path):
    rows = []
    for line in open(path):
        m = re.match(r"h=\s*(\d+) q=\s*(\d+) lambda=(\S+) (.*)", line)
        if not m:
            continue
        h, q, lam = int(m[1]), int(m[2]), m[3]
        cells = dict(tok.split(":") for tok in m[4].split())
        rows.append((h, q, None if lam == "None" else int(lam), {int(k): v for k, v in cells.items()}))
    sym = {"5": "--", "M": "M", "D": r"\textbf{N}", "P": "d", "Z": "z"}
    hmax = max(r[0] for r in rows)
    out = [r"\begin{tabular}{@{}rr*{%d}{c}r@{}}" % (hmax - 1), r"\toprule",
           r"$h$ & $q$ & \multicolumn{%d}{c}{$j$} & $\lambda$ \\" % (hmax - 1),
           r"\cmidrule(lr){3-%d}" % (hmax + 1),
           " & & " + " & ".join(str(j) for j in range(1, hmax)) + r" & \\", r"\midrule"]
    for h, q, lam, cells in rows:
        ent = [sym[cells[j]] if j in cells else "" for j in range(1, hmax)]
        out.append(f"{h} & {fmt(q)} & " + " & ".join(ent) + f" & {fmt(lam) if lam else ''}" + r" \\")
    out += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(out)


def gen32():
    """Table 2, transposed: one row per point outside the information set, with the column of P_4 and of P_8 at that
    point.  Entries are field elements written as 0, 1, alpha, alpha^i."""
    from gf import Field, generator_matrix, rref
    F = Field(5)
    order = [0] + [int(F.exp[i]) for i in range(31)] + [F.INF]

    def el(x):
        x = int(x)
        if x == 0:
            return "0"
        i = int(F.log[x])
        return "1" if i == 0 else (r"\alpha" if i == 1 else rf"\alpha^{{{i}}}")

    def pt(P):
        return r"\infty" if P == F.INF else el(P)

    R = {}
    for tau in (4, 8):
        M, piv = rref(F, generator_matrix(F, tau, order))
        assert piv == list(range(6))
        R[tau] = M
    out = [r"\begin{tabular}{@{}c*{6}{c}c*{6}{c}@{}}", r"\toprule",
           r"point & \multicolumn{6}{c}{column of $P_4$} & & \multicolumn{6}{c}{column of $P_8$} \\",
           r"\cmidrule(lr){2-7}\cmidrule(l){9-14}"]
    for k in range(6, 33):
        cells = [f"${el(R[4][r, k])}$" for r in range(6)] + [""] + [f"${el(R[8][r, k])}$" for r in range(6)]
        out.append(f"${pt(order[k])}$ & " + " & ".join(cells) + r" \\")
    out += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(out)


def transversals(path):
    data = []
    for line in open(path):
        m = re.match(r"q=(\d+) (D_\w+) \(tau=(\d+)\): (\d+) triples; transversal distribution (\{[^}]*\})", line)
        if m:
            data.append((int(m[1]), m[2], int(m[3]), int(m[4]), ast.literal_eval(m[5])))
    out = [r"\begin{tabular}{@{}rlr*{6}{r}@{}}", r"\toprule",
           r"$q$ & design & triples & \multicolumn{6}{c}{$n_k$} \\", r"\cmidrule(l){4-9}",
           r" & & & $k=4$ & $5$ & $6$ & $7$ & $8$ & $9$ \\", r"\midrule"]
    for i, (q, name, tau, ntri, dist) in enumerate(data):
        label = r"$\cD_4$" if name == "D_4" else rf"$\cD_{{{tau}}}$"
        qcell = fmt(q) if i % 2 == 0 else ""
        tcell = fmt(ntri) if i % 2 == 0 else ""
        out.append(f"{qcell} & {label} & {tcell} & " + " & ".join(fmt(dist.get(k, 0)) for k in range(4, 10)) + r" \\")
        if i % 2 == 1 and i + 1 < len(data):
            out.append(r"\addlinespace")
    out += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(out)


if __name__ == "__main__":
    what = sys.argv[1]
    if what == "twists":
        print(twists(sys.argv[2]))
    elif what == "gen32":
        print(gen32())
    else:
        print(transversals(sys.argv[2]))
