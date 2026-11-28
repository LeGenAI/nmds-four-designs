#!/usr/bin/env python3
"""Draw the dependency DAG of the formal proofs (TikZ), in two forms from one description.

* verification/formal_dag.tex: a standalone picture with a caption (literal numbers), compiled to formal_dag.pdf;
* the body of Figure 4 of paper.tex (between the lines `% BEGIN formal DAG` and `% END formal DAG`), with \\ref and
  \\cite, when run with --paper.

Results that are proved one after another are drawn as one box. The arrows are the transitive reduction of the
uses read off the Lean proof terms (formal_dag_edges.txt, written by papers/nmds_four_designs/verification/formal_dag.lean),
merged per box; the script stops if the drawn arrows differ from them. An asterisk marks a box one of whose statements
uses a cited theorem or the computed certificate (computed per statement). Usage: python3 formal_dag_tikz.py [--paper] [RUN-TAG]
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "paper.tex"
ARGS = [a for a in sys.argv[1:] if not a.startswith("--")]
RUN = ARGS[0] if ARGS else "20261127-arxiv"
DX, DY = 3.6, 2.5
GAPX, GAPY = 0.7, 0.9  # extra space between the theme panels
HW = 1.34  # half width of a box


def px(c):
    return c * DX + (GAPX if c >= 3 else 0.0)


def py(r):
    return -r * DY - (GAPY if r >= 1 else 0.0)


# theme panels: (label, label side, first column, last column, first row, last row, top pad, bottom pad);
# each label sits in a corner that no arrow passes
PANELS = [("the new family", "left", 0, 5, 0, 0, 2.05, 1.06),
          (r"comparison with $\cD_4$", "left", 0, 2, 1, 2, 1.25, 0.9),
          ("uniqueness", "right", 3, 5, 1, 2, 1.25, 0.9)]
XM = (3 * DX + GAPX + 4 * DX + GAPX) / 2  # the gap between columns 3 and 4

# box: (column, row, section, title template ({label} -> number), description, Lean statements)
BOXES = {
    "A": (0, 0, "2", r"Lemmas {lem:sigma}, {lem:Wbasic}", r"$\sigma$; action of\\$\PGaL(2,q)$",
          "lem_2_5_arith lem_2_5_field lem_2_8_1 lem_2_8_2 lem_2_8_2_stable"),
    "B": (1, 0, "3", r"Lemmas {lem:curves}, {lem:zeros}\\Corollary {cor:never5}", r"zeros of $W_\sigma$",
          "lem_3_1 cor_3_2 lem_3_3_1 lem_3_3_2"),
    "C": (2, 0, "3", r"Props. {prop:zerosets}, {prop:N5}\\Equation {eq:count}", r"blocks through\\a $4$-set",
          "prop_3_4_1 prop_3_4 prop_3_4_4_blocks eq_3_1 eq_3_1_members prop_3_5 prop_3_5_N5"),
    "D": (3, 0, "3m", r"Theorem {thm:main}\\parts (1), (2)", r"near-MDS codes;\\$4$-design $\cD_\sigma$",
          "thm_1_1_1 thm_1_1_2"),
    "E": (4, 0, "3", r"Theorem {thm:shells}\\Corollary {cor:weights}", r"weight shells\\and weights",
          "thm_3_7 cor_3_8_1 cor_3_8_2"),
    "F": (5, 0, "3m", r"Theorem {thm:main}(3)\\Proposition {prop:cyclic}\\Equation {eq:Gs}", r"cyclic codes;\\$\cD_4$ of Tang--Ding",
          "thm_1_1_3 prop_3_9_1 prop_3_9_2 eq_1"),
    "M": (0, 1, "c", None, r"bialternant\\formula {CITE:Mac95}", "Cited.bialternant"),
    "G": (1, 1, "4", r"Props. {prop:blocks}, {prop:mobius}", r"block conditions;\\blocks of $\cD_4$",
          "prop_4_1_1 prop_4_1_2 prop_4_1_3 prop_4_1_tau4 prop_4_1 prop_4_1_tau4_schur prop_4_1_3_schur prop_6_1"),
    "H": (2, 1, "4", r"Theorem {thm:fivesets}\\Proposition {prop:differ}", r"$\cD_\sigma\cap\cD_4=\emptyset$",
          "thm_4_5_1 thm_4_5_2 prop_4_3 prop_4_3_1 prop_4_3_2"),
    "T": (3, 1, "5m", r"Theorem {thm:nmdstwists}\\Theorem {thm:unique}", r"the two families\\are the only ones",
          "thm_5_9 thm_1_3_1 thm_1_3_2"),
    "S": (4, 1, "5", r"Lemmas {lem:edgetwists}--{lem:progressions}", r"twists that are\\not near-MDS",
          "lem_5_5_1 lem_5_5_2 lem_5_5_3 lem_5_6 lem_5_7_1 lem_5_7_2 lem_5_8_1 lem_5_8_2"),
    "Y": (5, 1, "c", None, r"linearised\\polynomials\\{CITE:GQ09,BZ20}", "Cited.gowQuinlan Cited.bartoliZhou"),
    "N": (0, 2, "c", None, r"overgroups of\\$\PGL(2,q)$\\{CITE:DM96,Cam81}", "Cited.overgroupProperty"),
    "I": (1, 2, "4", r"Lemma {lem:aut}", r"$\Aut(\cD)=\PGaL(2,q)$", "lem_4_2_of_overgroup lem_4_2"),
    "J": (2, 2, "4m", r"Theorem {thm:noniso}\\Corollary {cor:codes}", r"$\cD_\sigma\not\cong\cD_4$",
          "thm_1_2_of_overgroup thm_1_2 cor_4_4_of_overgroup cor_4_4"),
    "K": (3, 2, "c", None, r"certificate of\\Section {sec:certificate}", "Computed.trinomialCertificate"),
    "U": (4, 2, "5", r"Lemmas {lem:induced}--{lem:closed}\\Proposition {prop:twists}", r"invariant codes\\are twists",
          "lem_5_1 lem_5_2 lem_5_3 prop_5_4"),
    "X": (5, 2, "c", None, r"invariant codes\\{CITE:DTT21}", "Cited.dtt21Theorem11"),
}
NUMBERS = {"lem:sigma": "2.5", "lem:Wbasic": "2.8", "lem:curves": "3.1", "cor:never5": "3.2", "lem:zeros": "3.3",
           "prop:zerosets": "3.4", "eq:count": "(3)", "prop:N5": "3.5", "thm:main": "1.1", "thm:shells": "3.7",
           "cor:weights": "3.8", "prop:blocks": "4.1", "thm:fivesets": "4.5", "prop:differ": "4.3", "lem:aut": "4.2",
           "thm:noniso": "1.2", "cor:codes": "4.4", "prop:cyclic": "3.9", "eq:Gs": "(1)", "prop:mobius": "6.1",
           "thm:nmdstwists": "5.9", "thm:unique": "1.3", "lem:edgetwists": "5.5", "lem:progressions": "5.8",
           "lem:induced": "5.1", "lem:closed": "5.3", "prop:twists": "5.4", "sec:certificate": "5.3"}
ROUTES = [  # (used, user, path)
    ("A", "B", "(A) -- (B)"), ("B", "C", "(B) -- (C)"), ("C", "D", "(C) -- (D)"), ("D", "E", "(D) -- (E)"),
    ("C", "F", f"([xshift=6mm]C.north) |- ({px(5):.2f},1.65) -- (F.north)"),
    ("C", "H", "(C) -- (H)"), ("M", "G", "(M) -- (G)"), ("G", "H", "(G) -- (H)"), ("H", "J", "(H) -- (J)"),
    ("N", "I", "(N) -- (I)"), ("I", "J", "(I) -- (J)"),
    ("D", "T", "(D) -- (T)"), ("H", "T", "(H) -- (T)"),
    ("S", "T", "([yshift=3mm]S.west) -- ([yshift=3mm]T.east)"), ("Y", "S", "(Y) -- (S)"),
    ("K", "T", "(K) -- (T)"),
    ("U", "T", f"(U.west) -- ({XM:.2f},{py(2):.2f}) -- ({XM:.2f},{py(1) - 0.3:.2f}) -- ([yshift=-3mm]T.east)"),
    ("X", "U", "(X) -- (U)"),
]
GROUP = {s: g for g, v in BOXES.items() for s in v[5].split()}
FILL = {"2": "SecTwo", "3": "SecThree", "3m": "SecThree", "4": "SecFour", "4m": "SecFour", "5": "SecFive",
        "5m": "SecFive"}


def reach_all(succ):
    R = {}
    for n in succ:
        seen, todo = set(), list(succ[n])
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo.extend(succ.get(m, ()))
        R[n] = seen
    return R


def computed():
    stmt_edges, edges = set(), set()
    for line in (HERE / "formal_dag_edges.txt").read_text().splitlines():
        p = line.split()
        if p and p[0] in ("EDGE", "CITED"):
            used = p[2].replace("NMDSFourDesigns.", "").replace("Formal.", "")
            stmt_edges.add((used, p[1]))
            if GROUP[used] != GROUP[p[1]]:
                edges.add((GROUP[used], GROUP[p[1]]))
    R = reach_all({n: {b for a, b in edges if a == n} for n in BOXES})
    red = {(a, b) for a, b in edges if not any(c != b and b in R[c] for c in R[a])}
    RS = reach_all({s: {b for a, b in stmt_edges if a == s} for s in GROUP})
    axioms = [s for s in GROUP if s.startswith(("Cited.", "Computed."))]
    cited = {GROUP[s] for a in axioms for s in RS[a]}
    return red, cited


def tikz(paper, cited_users):
    def num(key):
        if not paper:
            return NUMBERS[key]
        return rf"\eqref{{{key}}}" if key.startswith("eq") else rf"\ref{{{key}}}"

    def cite(keys):
        return rf"\cite{{{keys}}}" if paper else "{[" + keys.replace(",", ", ") + "]}"
    L = [r"""\definecolor{SecTwo}{HTML}{5C6F8A}\definecolor{SecThree}{HTML}{2E7D5B}\definecolor{SecFour}{HTML}{B5651D}%
\definecolor{SecFive}{HTML}{6A4C93}%
\begin{tikzpicture}[x=1cm,y=1cm,font=\fontsize{8}{9.4}\selectfont,
  box/.style={rectangle,rounded corners=2pt,align=flush center,text width=2.5cm,minimum height=1.2cm,inner sep=2.5pt,
    line width=.6pt,execute at begin node={\thinmuskip=3mu\medmuskip=4mu\thickmuskip=5mu}},
  arr/.style={-{Stealth[length=1.8mm,width=1.3mm]},line width=.6pt,draw=black!60,rounded corners=2pt},
  astmark/.style={anchor=south west,inner sep=0.6pt,font=\fontsize{9}{9}\selectfont}]"""]
    for label, side, c0, c1, r0, r1, top, bot in PANELS:
        x0, x1 = px(c0) - HW - 0.3, px(c1) + HW + 0.3
        y0, y1 = py(r0) + top, py(r1) - bot
        L.append(rf"\fill[black!4,rounded corners=4pt] ({x0:.2f},{y0:.2f}) rectangle ({x1:.2f},{y1:.2f});")
        anchor, lx = ("north west", x0 + 0.2) if side == "left" else ("north east", x1 - 0.2)
        L.append(rf"\node[anchor={anchor},inner sep=0pt,font=\fontsize{{8.5}}{{10}}\selectfont\itshape,text=black!65] "
                 rf"at ({lx:.2f},{y0 - 0.16:.2f}) {{{label}}};")
    for g, (c, r, sec, title, desc, _) in BOXES.items():
        x, y = px(c), py(r)
        if sec == "c":
            body = re.sub(r"\{CITE:([^}]*)\}", lambda m: cite(m.group(1)), desc)
            body = re.sub(r"\{([a-z]+:[A-Za-z0-9]+)\}", lambda m: num(m.group(1)), body)
            L.append(rf"\node[box,draw=black!45,dashed,fill=black!3,text=black!75] ({g}) at ({x:.2f},{y:.2f}) "
                     rf"{{\itshape {body}}};")
            continue
        head = r"\textbf{" + re.sub(r"\{([a-z]+:[A-Za-z0-9]+)\}", lambda m: num(m.group(1)), title) + "}"
        head = head.replace(r"\\", r"}\\\textbf{")
        col = FILL[sec]
        lw = "line width=1.2pt" if sec.endswith("m") else "line width=.6pt"
        L.append(rf"\node[box,draw={col},{lw},fill={col}!8] ({g}) at ({x:.2f},{y:.2f}) {{{head}\\{desc}}};")
        if g in cited_users:
            L.append(rf"\node[astmark] at ([xshift=-0.4pt,yshift=-1.6pt]{g}.north east) {{$\ast$}};")
    for a, b, path in ROUTES:
        L.append(rf"\draw[arr] {path};")
    L.append(r"\end{tikzpicture}")
    return "\n".join(L)


def main():
    red, cited_users = computed()
    drawn = {(a, b) for a, b, _ in ROUTES}
    assert drawn == red, f"drawn arrows differ from the proof terms: missing {red - drawn}, extra {drawn - red}"
    if "--paper" in sys.argv:
        s = PAPER.read_text()
        a = s.index("% BEGIN formal DAG\n") + len("% BEGIN formal DAG\n")
        b = s.index("% END formal DAG")
        PAPER.write_text(s[:a] + r"\resizebox{\textwidth}{!}{%" + "\n" + tikz(True, cited_users) + "}\n" + s[b:])
        print("paper.tex: Figure body replaced")
        return
    doc = (r"""\documentclass[border=6pt]{standalone}
\usepackage{amsmath,amssymb}
\usepackage{tikz}
\usetikzlibrary{arrows.meta}
\newcommand{\cC}{\mathcal C}\newcommand{\cD}{\mathcal D}
\newcommand{\PGL}{\mathrm{PGL}}\newcommand{\PGaL}{\mathrm{P\Gamma L}}\DeclareMathOperator{\Aut}{Aut}
\begin{document}
\begin{minipage}{22.8cm}
\centering
""" + tikz(False, cited_users) + r"""

\medskip
\raggedright
{\fontsize{8}{9.6}\selectfont \textbf{Figure 4.} Dependencies among the formal proofs of \emph{A second infinite family of near-MDS
codes holding $4$-designs} (Figure 4; legend in Section 7.2). All """ + str(len(GROUP) - sum(1 for k in GROUP if k.startswith(("Cited.", "Computed.")))) + r""" Lean statements are certified by the
Lean Comparator, run """ + RUN + r""".\par}
\end{minipage}
\end{document}
""")
    (HERE / "formal_dag.tex").write_text(doc)
    print(f"formal_dag.tex: {len(BOXES)} boxes, {len(ROUTES)} arrows = transitive reduction of the proof terms; "
          f"cited: {sorted(cited_users)}")


if __name__ == "__main__":
    main()
