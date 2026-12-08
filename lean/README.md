# Formal verification: a second infinite family of near-MDS codes holding 4-designs

Lean 4 formalization of Theorems 1.1–1.3, equations (1) and (3) and every numbered lemma, proposition, theorem and
corollary of the paper *A second infinite family of near-MDS codes holding 4-designs* (J.-H. Baek and J.-L. Kim), for
an arbitrary finite field `F` with `|F| = q = 2^h` (`h = 2e + 1 ≥ 5` in Sections 2–4 and 6, `h ≥ 5` in Section 5).
Theorems of other papers that are not in Mathlib, and the computer certificate of Section 5.3, enter as named axioms,
one for each. Proposition 3.9 identifies `D_4` (the dependent 6-sets of `C_4`) with the design of Tang and Ding.

* Lean `leanprover/lean4:v4.29.0-rc6`, Mathlib `1ea3462986d06c85c98fb18c10082274043405e4` (pinned in `lakefile.lean` and
  `lake-manifest.json`).
* `lake exe cache get && lake build` builds the default target, which contains no `sorry`.
* `lake env lean ComparatorChallenges/NMDSFourDesignsAudit.lean` prints the axioms of every result.

## Layout

| path | content |
|---|---|
| `CodingTheoryLib/research/NMDSFourDesigns/Defs.lean` | definitions: forms on `PG(1,q)`, the codes `C_τ`, designs, groups |
| `CodingTheoryLib/research/NMDSFourDesigns/DefsUnique.lean` | definitions of Section 5: `M_d`, the action of `GL(2,q)`, `m_a`, `⪯`, `T_j`, monomial actions |
| `CodingTheoryLib/research/NMDSFourDesigns/Cited.lean` | the two cited theorems of Sections 3–4 not in Mathlib, as named axioms |
| `CodingTheoryLib/research/NMDSFourDesigns/CitedUnique.lean` | the three cited theorems of Section 5 ([DTT21, Thm 11], [GQ09], [BZ20, Thm 3.2]), as named axioms |
| `CodingTheoryLib/research/NMDSFourDesigns/Computed.lean` | the certificate of Section 5.3, as one named axiom |
| `CodingTheoryLib/research/NMDSFourDesigns/*.lean` | the proofs, in namespace `NMDSFourDesigns.Formal` |
| `ComparatorChallenges/NMDSFourDesignsChallenge.lean` | the statements, written from the paper, with `sorry` (input of the Comparator) |
| `ComparatorChallenges/NMDSFourDesignsSolution.lean` | the same statements, proved |
| `ComparatorChallenges/NMDSFourDesigns*.json` | the three Comparator suites |
| `ComparatorChallenges/NMDSFourDesignsAudit.lean` | `#print axioms` for every result |

Each statement is named after its number in the paper: `lem_3_1` is Lemma 3.1, `thm_1_1_2` is Theorem 1.1(2), and so on;
`eq_3_1` and `eq_3_1_members` are equation (3) (numbered (3.1) in an earlier draft), and a name ending in
`_of_overgroup` is the result with the cited overgroup property as a hypothesis.

## Axioms

Two cited results of Sections 3–4 are not in Mathlib and are axioms in `Cited.lean`: the bialternant formula for
Schur polynomials (`Cited.bialternant`) and the description of the overgroups of `PGL(2,q)` in the symmetric group,
which rests on the classification of finite simple groups (`Cited.overgroupProperty`). Lemma 4.2, Theorem 1.2 and
Corollary 4.4 are also proved with the overgroup property as an explicit hypothesis (`*_of_overgroup`), without the
axiom. Section 5 uses three cited theorems, axioms in `CitedUnique.lean` (`Cited.dtt21Theorem11`: the only
`PGL(2,q)`-invariant codes under the permutation action are the four trivial ones; `Cited.gowQuinlan`: a nonzero
`c₀x + c₁x^θ + c₂x^(θ²)` has at most 4 roots; `Cited.bartoliZhou`: `{0, i, J}` with `J ≠ 2i` is not a Moore exponent
set when `n > 4J + 2`), and the certificate of Section 5.3 as one axiom in `Computed.lean`
(`Computed.trinomialCertificate`), which the program `twists/scripts/verify_certificate.py` of this
repository checks.

| theorem | axioms |
|---|---|
| `NMDSFourDesigns.lem_2_5_arith` | standard axioms |
| `NMDSFourDesigns.lem_2_5_field` | standard axioms |
| `NMDSFourDesigns.lem_2_8_1` | standard axioms |
| `NMDSFourDesigns.lem_2_8_2` | standard axioms |
| `NMDSFourDesigns.lem_2_8_2_stable` | standard axioms |
| `NMDSFourDesigns.lem_3_1` | standard axioms |
| `NMDSFourDesigns.cor_3_2` | standard axioms |
| `NMDSFourDesigns.lem_3_3_1` | standard axioms |
| `NMDSFourDesigns.lem_3_3_2` | standard axioms |
| `NMDSFourDesigns.prop_3_4_1` | standard axioms |
| `NMDSFourDesigns.prop_3_4` | standard axioms |
| `NMDSFourDesigns.prop_3_4_4_blocks` | standard axioms |
| `NMDSFourDesigns.eq_3_1` | standard axioms |
| `NMDSFourDesigns.eq_3_1_members` | standard axioms |
| `NMDSFourDesigns.prop_3_5` | standard axioms |
| `NMDSFourDesigns.prop_3_5_N5` | standard axioms |
| `NMDSFourDesigns.thm_1_1_1` | standard axioms |
| `NMDSFourDesigns.thm_1_1_2` | standard axioms |
| `NMDSFourDesigns.thm_3_7` | standard axioms |
| `NMDSFourDesigns.thm_1_2_of_overgroup` | standard axioms |
| `NMDSFourDesigns.cor_4_4_of_overgroup` | standard axioms |
| `NMDSFourDesigns.prop_4_1_1` | standard axioms |
| `NMDSFourDesigns.prop_4_1_2` | standard axioms |
| `NMDSFourDesigns.prop_4_1_tau4` | standard axioms |
| `NMDSFourDesigns.prop_4_1_3` | standard axioms |
| `NMDSFourDesigns.prop_4_3` | standard axioms |
| `NMDSFourDesigns.thm_1_1_3` | standard axioms |
| `NMDSFourDesigns.lem_4_2_of_overgroup` | standard axioms |
| `NMDSFourDesigns.thm_4_5_1` | standard axioms |
| `NMDSFourDesigns.thm_4_5_2` | standard axioms |
| `NMDSFourDesigns.cor_3_8_1` | standard axioms |
| `NMDSFourDesigns.cor_3_8_2` | standard axioms |
| `NMDSFourDesigns.prop_4_3_1` | standard axioms |
| `NMDSFourDesigns.prop_4_3_2` | standard axioms |
| `NMDSFourDesigns.prop_3_9_1` | standard axioms |
| `NMDSFourDesigns.prop_3_9_2` | standard axioms |
| `NMDSFourDesigns.eq_1` | standard axioms |
| `NMDSFourDesigns.prop_6_1` | standard axioms |
| `NMDSFourDesigns.lem_5_1` | standard axioms |
| `NMDSFourDesigns.lem_5_2` | standard axioms |
| `NMDSFourDesigns.lem_5_3` | standard axioms |
| `NMDSFourDesigns.lem_5_5_1` | standard axioms |
| `NMDSFourDesigns.lem_5_5_2` | standard axioms |
| `NMDSFourDesigns.lem_5_5_3` | standard axioms |
| `NMDSFourDesigns.lem_5_6` | standard axioms |
| `NMDSFourDesigns.lem_5_7_1` | standard axioms |
| `NMDSFourDesigns.lem_5_7_2` | standard axioms |
| `NMDSFourDesigns.lem_5_8_1` | standard axioms |
| `NMDSFourDesigns.prop_4_1` | standard axioms and `NMDSFourDesigns.Cited.bialternant` |
| `NMDSFourDesigns.prop_4_1_tau4_schur` | standard axioms and `NMDSFourDesigns.Cited.bialternant` |
| `NMDSFourDesigns.prop_4_1_3_schur` | standard axioms and `NMDSFourDesigns.Cited.bialternant` |
| `NMDSFourDesigns.lem_4_2` | standard axioms and `NMDSFourDesigns.Cited.overgroupProperty` |
| `NMDSFourDesigns.thm_1_2` | standard axioms and `NMDSFourDesigns.Cited.overgroupProperty` |
| `NMDSFourDesigns.cor_4_4` | standard axioms and `NMDSFourDesigns.Cited.overgroupProperty` |
| `NMDSFourDesigns.prop_5_4` | standard axioms and `NMDSFourDesigns.Cited.dtt21Theorem11` |
| `NMDSFourDesigns.lem_5_8_2` | standard axioms and `NMDSFourDesigns.Cited.gowQuinlan` |
| `NMDSFourDesigns.thm_5_9` | standard axioms and `NMDSFourDesigns.Cited.bartoliZhou`, `NMDSFourDesigns.Computed.trinomialCertificate` |
| `NMDSFourDesigns.thm_1_3_1` | standard axioms and `NMDSFourDesigns.Cited.dtt21Theorem11` |
| `NMDSFourDesigns.thm_1_3_2` | standard axioms and `NMDSFourDesigns.Cited.bartoliZhou`, `NMDSFourDesigns.Computed.trinomialCertificate` |

## Comparator

The statements were checked with the Comparator (`lake env comparator ComparatorChallenges/NMDSFourDesigns.json`,
`...Cited.json` and `...Section5.json`), which replays the proofs in the Lean kernel and checks that the proved statements coincide with the
challenge statements and use only the permitted axioms. Receipts of the runs:

The table lists every Comparator run of the project, as history. Only the logs of the final run, `20261128-section5b`, are in
this repository (`verification/comparator-20261128-section5b/`); the logs of the earlier runs are not included. A statement
is certified when the Linux Comparator (Lean 4.29.0-rc6, Mathlib 1ea3462, default kernel replay) accepts the
solution for it with the listed axioms.

| run | suite | statements | result |
|---|---|---|---|
| 20261103-lem2_5 | standard | lem_2_5_arith, lem_2_5_field | PASS (pipeline check; the local post-run steps did not run) |
| 20261103-batch1 | standard | lem_2_5_arith, lem_2_5_field, lem_2_8_1, lem_2_8_2, lem_2_8_2_stable, lem_3_1, cor_3_2, prop_4_1_1, prop_4_1_2, prop_4_1_tau4, prop_4_1_3, prop_4_3, thm_1_1_3, lem_4_2_of_overgroup | PASS, 14 statements |
| 20261103-batch1 | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2 | FAIL: the challenge did not import `Cited.lean`, so the Comparator could not export the permitted axioms; fixed by importing it |
| 20261103-batch1b | standard | the 14 statements of batch1 | PASS (local tree unchanged: 20 files identical) |
| 20261103-batch1b | cited (`Cited.bialternant`, `Cited.overgroupProperty`) | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2 | PASS |
| 20261103-batch2 | standard | batch1 + lem_3_3_1, lem_3_3_2, prop_3_4_1, prop_3_4, prop_3_4_4_blocks, eq_3_1, eq_3_1_members (21) | PASS (local tree unchanged: 22 files identical) |
| 20261103-batch2 | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2 | PASS |
| **20261103-full** | standard | all 28 statements that need no cited theorem | **PASS** (local tree unchanged: 29 files identical) |
| **20261103-full** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261104-final** | standard | all 30 statements that need no cited theorem, including thm_4_5_1, thm_4_5_2 (Theorem 4.5) | **PASS** (local tree unchanged: 33 files identical) |
| **20261104-final** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261104-revision** | standard | all 32 statements that need no cited theorem, including cor_3_8_1, cor_3_8_2 (Corollary 3.8) | **PASS** (local tree unchanged: 34 files identical) |
| **20261104-revision** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261104-revision2** | standard | all 34 statements that need no cited theorem, including prop_4_3_1, prop_4_3_2 (Proposition 4.3: D_σ ∩ D_4 = ∅, union a 4-design) | **PASS** (local tree unchanged: 35 files identical) |
| **20261104-revision2** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261127-arxiv** | standard | the 34 statements of revision2, sources unchanged (35 files identical to revision2) | **PASS** (local tree unchanged: 35 files identical) |
| **20261127-arxiv** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261127-arxiv2** | standard | all 34 statements, with three strengthened after an exactness review: thm_3_7 (also the closed form of λ₇), cor_3_8_1 (also b = &#124;D_σ&#124;), prop_4_3_2 (one block of each design) | **PASS** (local tree unchanged: 35 files identical) |
| **20261127-arxiv2** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261128-prop39** | standard | all 36 statements without cited axioms, adding prop_3_9_1 (C_{2s}^⊥ is the cyclic code with defining set ±{s-1,s,s+1}) and prop_3_9_2 (D_4 is the design of Tang and Ding) | **PASS** (local tree unchanged: 36 files identical) |
| **20261128-prop39** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261128-eq1-p61** | standard | all 38 statements without cited axioms, adding eq_1 (equation (1): G_s as a product, coefficients in F_q, divides x^{q+1} - 1) and prop_6_1 (Proposition 6.1: the blocks of D_4 through {∞,0,1,c}) | **PASS** (local tree unchanged: 37 files identical) |
| **20261128-eq1-p61** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261128-section5** | standard | all 48 statements without axioms of cited results, adding lem_5_1, lem_5_2, lem_5_3, lem_5_5_1, lem_5_5_2, lem_5_5_3, lem_5_6, lem_5_7_1, lem_5_7_2, lem_5_8_1 | **PASS** (local tree unchanged: 47 files identical) |
| **20261128-section5** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261128-section5** | Section 5 (`Cited.dtt21Theorem11`, `Cited.gowQuinlan`, `Cited.bartoliZhou`, `Computed.trinomialCertificate`) | prop_5_4, lem_5_8_2, thm_5_9, thm_1_3_1, thm_1_3_2 | **PASS** |
| **20261128-section5b** | standard | the 48 statements of section5, final sources | **PASS** (local tree unchanged: 47 files identical) |
| **20261128-section5b** | cited | prop_4_1, prop_4_1_tau4_schur, prop_4_1_3_schur, lem_4_2, thm_1_2, cor_4_4 | **PASS** |
| **20261128-section5b** | Section 5 | prop_5_4, lem_5_8_2, thm_5_9, thm_1_3_1, thm_1_3_2 | **PASS** |

Run `20261103-full` certified the 34 statements of the first version; run `20261104-final` certifies all 36
statements of the next version, which adds Theorem 4.5; run `20261104-revision` certifies all 38 statements of
a revised version, which adds Corollary 3.8; run `20261104-revision2` certifies all 40 statements of a second
revised version, which also adds Proposition 4.3 (disjointness). Definition nodes of the DAG count as
certified with it: they are the definitions the certified statements are written in.

Run `20261127-arxiv` replayed the unchanged revision2 sources for the arXiv version. Run `20261127-arxiv2` certifies the
40 statements of the arXiv version: an independent review of the statements against the paper found three formal
statements weaker than the text (the closed form of λ₇ in Theorem 3.7(1), the claim that b is the number of blocks in
Corollary 3.8, and "one of D_σ and one of D_4" in Proposition 4.3(2)); they were strengthened and proved. The paper's
wording was made to match the formal statements in Lemma 3.1(3) and Proposition 4.1(3), and Section 7.2 now names
what is outside the formalisation (Theorem 1.3, Sections 5 and 6, equation (1), the identification of D_4 with the
design of Tang and Ding, and the remarks between numbered results).

Run `20261128-prop39` certifies the 42 statements of the arXiv version: Proposition 3.9 (new in the paper) formalises
the cyclic representation for every power s with 2 <= s <= q/4 (`Cyclic.lean`) and the identification of D_4 with the
design of Tang and Ding (`TangDing.lean`), which the earlier version left outside the formalisation.

Run `20261128-eq1-p61` certifies 44 statements: equation (1) (`GenPoly.lean`) and Proposition 6.1 (end of
`FiveSetsTau4.lean`), both with the standard axioms only.

Run `20261128-section5` certifies all 59 statements, adding Section 5 and Theorem 1.3 with a third suite that also
permits the three cited theorems of Section 5 (`CitedUnique.lean`) and the certificate of Section 5.3
(`Computed.lean`). `#print axioms`: prop_5_4 and thm_1_3_1 use `Cited.dtt21Theorem11`, lem_5_8_2 `Cited.gowQuinlan`,
thm_5_9 and thm_1_3_2 `Cited.bartoliZhou` and `Computed.trinomialCertificate`; every other Section 5 statement uses
only the standard axioms.

Run `20261128-section5b` certifies the final sources of the 59 statements: after `section5` the proof of Theorem 5.9
was changed to take a block of D_4 from Theorem 4.5(1) (statements unchanged).

`SHA256SUMS` lists the hashes of the files of this package.
