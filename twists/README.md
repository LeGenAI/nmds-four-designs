# Section 5: Frobenius twists and the certificate for h <= 100

For `tau = 2^j` let `C_tau` be the evaluation code on `PG(1,q)`, `q = 2^h`, of the forms `A + t^tau B` with
`deg A, deg B <= 2`. Theorem 1.3 of the paper: every `[q+1,6]` code with a monomial `PGL(2,q)` action inducing the
natural action on `PG(1,q)` is a Frobenius twist of some `C_(2^j)`, and for `h <= 100` only `j = 2` and
`j = (h+1)/2` (`h` odd) give near-MDS codes. A twist fails to be near-MDS exactly when the trinomial
`x^(2^j) + a x^2 + b x` has a 3-dimensional kernel over `F_2` for some `a, b`, that is, when
`g_j(x) = (x^(2^j) + x)/(x^2 + x)` takes some value at least 6 times (Section 5.3).

| file | what it does |
|---|---|
| `scripts/collide.py HMIN HMAX` | exhaustive fibre test of `g_j` for `h <= 27` (`data/collide_5_27.log`; needs `numba`) |
| `scripts/witness.py HMIN HMAX TRIES OUT.json` | randomised witnesses for `28 <= h <= 100`; writes the certificate |
| `scripts/verify_certificate.py CERT.json HMIN HMAX` | independent check of the certificate (`python3 -I`) |
| `scripts/scaleinv.py H TRIALS` | the invariance tests of Remark 5.10 |
| `scripts/design_check.py`, `scripts/twist_pencil.py` | 4-design test of all twists for `5 <= h <= 13` |
| `scripts/uniqueness/classify6.py H` | all 6-dimensional `GL(2,2^H)`-submodules of every `M_d` and their near-MDS test (`data/uniqueness/`, `H = 5..8`) |
| `scripts/uniqueness/closedsets.py HMAX` | the check of Lemma 5.3 (closed 6-sets are twists) |
| `scripts/uniqueness/completion.py H` | 6-sets all of whose 5-subsets lie in no block (none for `q = 32, 128`) |

Reproduce the certificate: `cd scripts && python3 witness.py 5 100 2000 ../data/witnesses_5_100.json` and check it with
`python3 -I verify_certificate.py ../data/witnesses_5_100.json 5 100`.
