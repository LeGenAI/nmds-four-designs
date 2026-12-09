# A second infinite family of near-MDS codes holding 4-designs: formalisation, certificate and programs

Companion repository of the paper

> J.-H. Baek and J.-L. Kim, *A second infinite family of near-MDS codes holding 4-designs*,
> [arXiv:2611.39596](https://arxiv.org/abs/2611.39596) [cs.IT], 2026.

[![Paperlane Lean: builds](https://pragyaangaur.dev/Paperlane/lean/LeGenAI/nmds-four-designs.svg)](https://pragyaangaur.dev/Paperlane/lean/LeGenAI/nmds-four-designs.html)

The badge records that `lake build` succeeds without `sorry` on a clean machine. What was proved, and under which
assumptions, is in the verification report [`verification/`](verification/): the Lean Comparator checked 59
statements against a challenge file that follows the paper, with the cited theorems and the computer certificate as
named axioms (`Cited.*`, `Computed.*`). These six assumed inputs, with their sources, are listed in
[`AXIOMS.md`](AXIOMS.md). All Comparator runs of the project are listed in
[`verification/CERTIFICATES.md`](verification/CERTIFICATES.md).

For `q = 2^h` with `h >= 5` odd, the paper shows that the cyclic code of length `q+1` over `F_q` with zeros
`beta^(±(s-1)), beta^(±s), beta^(±(s+1))`, `s = 2^((h-1)/2)`, is near-MDS and that its minimum-weight codewords hold
`4-(q+1, 6, (q-8)/2)` designs, not isomorphic to those of Tang and Ding (`s = 2`).

| folder | content | paper |
|---|---|---|
| `lean/` | Lean 4 formalisation (59 statements), Comparator challenge, solution and suites | all numbered results |
| `verification/` | verification report: Comparator receipts of run `20261128-section5b`, the axioms and the statements that use them, dependency DAG of the formal proofs | Section 7.2, Figure 4 |
| `twists/` | certificate for `h <= 100` and the programs that produce and check it | Theorem 1.3, Section 5.3 |
| `examples/` | programs and data for the tables, figures and examples | Equation (1), Section 6 |
| `figures/` | Figures 1-4 of the paper, as shown below | |

## Figures

**Figure 1.** The projective line `PG(1,q)` and the group `PΓL(2,q)` for `q = 2, 3, 4` (Section 2.4). Program:
`examples/scripts/fig_small_q.py`.

![Figure 1: the projective line PG(1,q) and the group PΓL(2,q) for q = 2, 3, 4](figures/figure1.png)

**Figure 2.** The twelve blocks through a 4-set `T` of the Tang-Ding design `D_4` and of the new design `D_8`, for
`q = 32` (Section 6.3). Program: `examples/scripts/fig_incidence.py`.

![Figure 2: incidence matrices of the twelve blocks of D_4 and of D_8 that contain T, for q = 32](figures/figure2.png)

**Figure 3.** The invariants that tell the two designs apart, for `q = 32, 128, 512` (Section 6.4). Programs:
`examples/scripts/compare.py`, `examples/scripts/fig_delta.py`.

![Figure 3: the differences Delta_k = n_k(D_sigma) - n_k(D_4) for q = 32, 128 and 512](figures/figure3.png)

**Figure 4.** Dependencies among the formal proofs (Section 7.2). The boxes are grouped by theme: the new family, the
comparison with `D_4` and uniqueness. An arrow points from a box to a box whose formal proofs use one of its Lean
statements, as read off the proof terms (`verification/formal_dag.lean`); arrows implied by other arrows are omitted.
Dashed boxes are the cited results and the computation that enter the formalisation as axioms, an asterisk marks a
box with a result whose formal proof uses one of them, and thick frames mark the main theorems.

![Figure 4: dependencies among the formal proofs of the numbered results of the paper](figures/figure4.png)

## Formal verification (`lean/`)

Lean `v4.29.0-rc6`, Mathlib `1ea3462986d06c85c98fb18c10082274043405e4`. In `lean/`:

```
lake exe cache get
lake build
lake env lean ComparatorChallenges/NMDSFourDesignsAudit.lean   # axioms of every statement
```

The statements are in `lean/ComparatorChallenges/NMDSFourDesignsChallenge.lean`, written to follow the paper, and are
named after the paper's numbering (`lem_3_1` is Lemma 3.1, `thm_1_1_2` is Theorem 1.1(2); `eq_3_1` is equation (3)).
All 59 were certified by the Lean Comparator (kernel replay; the proved statements coincide with the challenge and
use only permitted axioms): 48 use only the standard axioms. Cited theorems that are not in Mathlib, and the
certificate of Section 5.3, are named axioms, one for each: in `Cited.lean` the bialternant formula and the overgroups
of `PGL(2,q)` (which rest on the classification of finite simple groups), used by 6 statements of Section 4; in
`CitedUnique.lean` Ding-Tang-Tonchev [DTT21, Thm 11], Gow-Quinlan [GQ09] and Bartoli-Zhou [BZ20, Thm 3.2, Rem 3.3],
and in `Computed.lean` the certificate (checked by `twists/scripts/verify_certificate.py`), used by 5 statements of
Section 5 and Theorem 1.3. Lemma 4.2, Theorem 1.2 and Corollary 4.4 are also certified with the overgroup property as
a hypothesis. See the verification report `verification/README.md`, and `lean/README.md`.

Not formalised (Section 7.2 of the paper): the example of Section 2.4, Remark 5.10, the computations of Section 6
(tables, figures, invariants) and the remarks between numbered results. Proposition 3.9 identifies `D_4` (the
dependent 6-sets of `C_4`) formally with the design of Tang and Ding.

## Certificate for `h <= 100` (`twists/`)

```
cd twists/scripts
python3 -I verify_certificate.py ../data/witnesses_5_100.json 5 100
```

checks every entry of the certificate independently (Rabin's irreducibility test for each modulus, independence of the
roots, vanishing of the trinomials, no missing pair). `witness.py` produces it and `collide.py` treats `h <= 27`
exhaustively (needs `numba`); `uniqueness/` contains the direct checks of Section 5.3.

## Examples (`examples/`)

Python 3 with `numpy`. See `examples/README.md`.

## Licence

Apache License 2.0 (`LICENSE`).
