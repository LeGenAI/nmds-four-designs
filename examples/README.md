# Programs and data of Section 6 and equation (1)

Python 3 with `numpy`; run from `scripts/`.

| program | output |
|---|---|
| `gf.py` | GF(2^h), PG(1,q), Möbius maps, the codes C_tau, blocks through a 4-set (library) |
| `genpoly.py` | equation (1): the closed form of the generator polynomials G_s, checked against the product of minimal polynomials, and the designs of the codes they generate (`python3 genpoly.py 5 7 9`) |
| `twist_table.py` | Table 1 (uses `../../twists/scripts/twist_pencil.py`) |
| `codes32.py` | Section 6.2: generator matrices and weight distributions for q = 32 |
| `compare.py` | Sections 6.3-6.4: derived packings, the invariants n_k, orbits, Möbius test (`python3 compare.py 5 7 9`) |
| `fig_small_q.py`, `fig_incidence.py`, `fig_delta.py` | Figures 1-3 (TikZ) |
| `make_tables.py` | LaTeX of Tables 1 and 2 and of the values n_k |

`data/*.log` are the outputs used in the paper; `figures/*.tex` is the generated LaTeX.
