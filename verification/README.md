# Verification report

Formal verification of the paper *A second infinite family of near-MDS codes holding 4-designs* (J.-H. Baek and
J.-L. Kim, [arXiv:2611.39596](https://arxiv.org/abs/2611.39596)). The Lean sources are in [`lean/`](../lean/).

## Summary

Comparator run `20261128-section5b` certifies the 59 formal statements that cover all numbered results of the
paper, including Theorems 1.1–1.3 and equations (1) and (3). It used the Lean Comparator with kernel replay, Lean
`v4.29.0-rc6` and Mathlib `1ea3462`. The statements form three suites, according to the axioms they may use, and all
three pass: 48 statements with the standard axioms only, 6 that may also use the two cited axioms of
Sections 3–4, and 5 of Section 5 and Theorem 1.3 that may also use the three cited axioms of Section 5 and the
certificate. The Comparator printed `Your solution is okay!` once for each suite, at lines [577](comparator-20261128-section5b/linux-run.log#L577),
[986](comparator-20261128-section5b/linux-run.log#L986) and [1395](comparator-20261128-section5b/linux-run.log#L1395) of [`comparator-20261128-section5b/linux-run.log`](comparator-20261128-section5b/linux-run.log).

| suite | file | statements | permitted axioms | result |
|---|---|---|---|---|
| standard | [`NMDSFourDesigns.json`](../lean/ComparatorChallenges/NMDSFourDesigns.json) | 48 | standard | PASS ([line 577](comparator-20261128-section5b/linux-run.log#L577)) |
| cited | [`NMDSFourDesignsCited.json`](../lean/ComparatorChallenges/NMDSFourDesignsCited.json) | 6 | standard, `Cited.bialternant`, `Cited.overgroupProperty` | PASS ([line 986](comparator-20261128-section5b/linux-run.log#L986)) |
| Section 5 | [`NMDSFourDesignsSection5.json`](../lean/ComparatorChallenges/NMDSFourDesignsSection5.json) | 5 | standard, `Cited.dtt21Theorem11`, `Cited.gowQuinlan`, `Cited.bartoliZhou`, `Computed.trinomialCertificate` | PASS ([line 1395](comparator-20261128-section5b/linux-run.log#L1395)) |

## `lake build` and the Comparator

`lake build`, which the Paperlane badge records, checks that the sources compile and contain no `sorry`. The
Comparator also checks that each proved statement coincides with the statement in
[`ComparatorChallenges/NMDSFourDesignsChallenge.lean`](../lean/ComparatorChallenges/NMDSFourDesignsChallenge.lean),
written separately to follow the paper, and that its proof, replayed in the Lean kernel, uses only the axioms its
suite permits.

## Axioms beyond the standard three

Besides `propext`, `Classical.choice` and `Quot.sound`, the formalisation uses six named axioms: five cited theorems
that are not in Mathlib, each stated in the special case the paper uses, and the computer certificate of Section 5.3.
The last column is read off the `#print axioms` output of
[`ComparatorChallenges/NMDSFourDesignsAudit.lean`](../lean/ComparatorChallenges/NMDSFourDesignsAudit.lean) in the run
log (lines [80](comparator-20261128-section5b/linux-run.log#L80)-[168](comparator-20261128-section5b/linux-run.log#L168)). The other 48 statements use only the standard axioms.

| axiom | content | source | used by |
|---|---|---|---|
| `NMDSFourDesigns.Cited.bialternant` | the bialternant formula for Schur polynomials, `a_(λ+δ) = a_δ · s_λ` | [Mac95, Ch. I, (3.1) and (3.4)]; [`Cited.lean`](../lean/CodingTheoryLib/research/NMDSFourDesigns/Cited.lean) | `prop_4_1` (Proposition 4.1(1)(2), Schur form), `prop_4_1_tau4_schur` (Proposition 4.1, τ = 4, Schur form), `prop_4_1_3_schur` (Proposition 4.1(3), Schur form) |
| `NMDSFourDesigns.Cited.overgroupProperty` | for `q = 2^h`, `h ≥ 5` odd, every subgroup of `Sym(PG(1,q))` containing `PGL(2,q)` lies in `PΓL(2,q)` or contains the alternating group (rests on the classification of finite simple groups) | [DM96, Thm 4.1B], [Cam81]; [`Cited.lean`](../lean/CodingTheoryLib/research/NMDSFourDesigns/Cited.lean) | `lem_4_2` (Lemma 4.2), `thm_1_2` (Theorem 1.2), `cor_4_4` (Corollary 4.4) |
| `NMDSFourDesigns.Cited.dtt21Theorem11` | for `q` a power of 2, the only codes of length `q+1` invariant under `PGL(2,q)` acting by permutations on `PG(1,q)` are the zero code, the whole space, the repetition code and its dual | [DTT21, Thm 11]; [`CitedUnique.lean`](../lean/CodingTheoryLib/research/NMDSFourDesigns/CitedUnique.lean) | `prop_5_4` (Proposition 5.4), `thm_1_3_1` (Theorem 1.3(1)) |
| `NMDSFourDesigns.Cited.gowQuinlan` | if `gcd(δ,h) = 1`, a nonzero `c₀x + c₁x^(2^δ) + c₂x^(2^(2δ))` has at most 4 roots in the field of order `2^h` | [GQ09]; [`CitedUnique.lean`](../lean/CodingTheoryLib/research/NMDSFourDesigns/CitedUnique.lean) | `lem_5_8_2` (Lemma 5.8, bound on the roots) |
| `NMDSFourDesigns.Cited.bartoliZhou` | if `0 < i < J`, `J ≠ 2i` and `n > 4J + 2`, then `{0, i, J}` is not a Moore exponent set: some nonzero `c₀x + c₁x^(2^i) + c₂x^(2^J)` has at least 8 roots in the field of order `2^n` | [BZ20, Thm 3.2 and Rem 3.3]; [`CitedUnique.lean`](../lean/CodingTheoryLib/research/NMDSFourDesigns/CitedUnique.lean) | `thm_5_9` (Theorem 5.9), `thm_1_3_2` (Theorem 1.3(2)) |
| `NMDSFourDesigns.Computed.trinomialCertificate` | for `5 ≤ h ≤ 100` and `2 ≤ j ≤ h-2` with `{0, 1, j}` not an arithmetic progression mod `h`, `gcd(j,h) = 1` and `gcd(j-1,h) ≤ 2`, some `x^(2^j) + a x² + b x` has at least 8 roots in the field of order `2^h` | the certificate of Section 5.3, [`twists/data/witnesses_5_100.json`](../twists/data/witnesses_5_100.json), checked without Lean by `cd twists/scripts && python3 -I verify_certificate.py ../data/witnesses_5_100.json 5 100`; [`Computed.lean`](../lean/CodingTheoryLib/research/NMDSFourDesigns/Computed.lean) | `thm_5_9` (Theorem 5.9), `thm_1_3_2` (Theorem 1.3(2)) |

Lemma 4.2, Theorem 1.2 and Corollary 4.4 are also certified without the overgroup axiom, with the overgroup property
as an explicit hypothesis (`lem_4_2_of_overgroup`, `thm_1_2_of_overgroup`, `cor_4_4_of_overgroup`), and the
conditions of Proposition 4.1 also without the bialternant formula, in determinant form (`prop_4_1_1`, `prop_4_1_2`,
`prop_4_1_3`) and for `τ = 4` (`prop_4_1_tau4`); these are in the standard suite.

Cited works:

[Mac95] I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press, 1995.

[DM96] J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer, 1996.

[Cam81] P. J. Cameron, Finite permutation groups and finite simple groups, *Bull. London Math. Soc.* 13 (1981) 1-22.

[DTT21] C. Ding, C. Tang and V. D. Tonchev, The projective general linear group PGL(2,2^m) and linear codes of length
2^m+1, *Des. Codes Cryptogr.* 89 (2021) 1713-1734.

[GQ09] R. Gow and R. Quinlan, Galois extensions and subspaces of alternating bilinear forms with special rank
properties, *Linear Algebra Appl.* 430 (2009) 2212-2224.

[BZ20] D. Bartoli and Y. Zhou, Asymptotics of Moore exponent sets, *J. Combin. Theory Ser. A* 175 (2020) 105281.

## Not formalised

As stated in Section 7.2 of the paper: the example of Section 2.4, Remark 5.10, the computations of Section 6 (tables,
figures, invariants) and the remarks between numbered results, such as the expanded weight distributions after
Corollary 3.8. Equation (1) and Proposition 6.1 are formalised.

## Reproduce

In [`lean/`](../lean/):

```
lake exe cache get
lake build
lake env lean ComparatorChallenges/NMDSFourDesignsAudit.lean            # #print axioms of every statement
lake env comparator ComparatorChallenges/NMDSFourDesigns.json           # standard suite
lake env comparator ComparatorChallenges/NMDSFourDesignsCited.json      # cited suite
lake env comparator ComparatorChallenges/NMDSFourDesignsSection5.json   # Section 5 suite
```

The Comparator ([leanprover/comparator](https://github.com/leanprover/comparator)) runs on Linux and needs the
`comparator`, `landrun` and `lean4export` binaries; the run log records their SHA-256 hashes.

## Files

* `comparator-20261128-section5b/`: the receipts of the certified run: the log of the environment, the build, the `#print axioms`
  output and the three Comparator suites (`linux-run.log`), the SHA-256 hashes of the sources before the run
  (`sources.sha256`, the same hashes as `lean/SHA256SUMS`), the check that the sources were unchanged afterwards
  (`local-sources-after.log`) and the exit code (`exit-code.txt`).
* `CERTIFICATES.md`: all Comparator runs of the project, as history; only the logs of run `20261128-section5b` are in this
  repository.
* `formal_dag.pdf`: the dependency DAG of the formal proofs (Figure 4 of the paper). `formal_dag.lean` reads the edges
  off the proof terms (`lake env lean formal_dag.lean` inside a build of the formalisation; output
  `formal_dag_edges.txt`), and `formal_dag_tikz.py` draws them and checks that the drawn arrows are exactly their
  transitive reduction.
