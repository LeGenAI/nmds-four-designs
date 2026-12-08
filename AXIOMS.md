# Axioms beyond the standard three

Besides `propext`, `Classical.choice` and `Quot.sound`, the Lean formalisation in [`lean/`](lean/) assumes six named
axioms: five theorems that the paper cites and Mathlib does not contain, and one computed certificate. The other 48
formal statements use only the standard axioms. The full statements, the cited works and the Comparator suites that
permit each axiom are in [`verification/README.md`](verification/README.md#axioms-beyond-the-standard-three).

| axiom | what it states | source | used by |
|---|---|---|---|
| `NMDSFourDesigns.Cited.bialternant` | the bialternant formula for Schur polynomials | [Mac95, Ch. I, (3.1) and (3.4)] | Proposition 4.1, Schur form |
| `NMDSFourDesigns.Cited.overgroupProperty` | for `q = 2^h`, `h ≥ 5` odd, a subgroup of `Sym(PG(1,q))` containing `PGL(2,q)` lies in `PΓL(2,q)` or contains the alternating group (rests on the classification of finite simple groups) | [DM96, Thm 4.1B], [Cam81] | Lemma 4.2, Theorem 1.2, Corollary 4.4 |
| `NMDSFourDesigns.Cited.dtt21Theorem11` | the only `PGL(2,q)`-invariant codes of length `q + 1`, `q` a power of 2, are the trivial ones, the repetition code and its dual | [DTT21, Thm 11] | Proposition 5.4, Theorem 1.3(1) |
| `NMDSFourDesigns.Cited.gowQuinlan` | if `gcd(δ,h) = 1`, a nonzero `c₀x + c₁x^(2^δ) + c₂x^(2^(2δ))` has at most 4 roots in the field of order `2^h` | [GQ09] | Lemma 5.8 |
| `NMDSFourDesigns.Cited.bartoliZhou` | if `0 < i < J`, `J ≠ 2i` and `n > 4J + 2`, then `{0, i, J}` is not a Moore exponent set | [BZ20, Thm 3.2 and Rem 3.3] | Theorem 5.9, Theorem 1.3(2) |
| `NMDSFourDesigns.Computed.trinomialCertificate` | for `5 ≤ h ≤ 100`, the trinomials of Section 5.3 have at least 8 roots in the field of order `2^h` | the certificate [`twists/data/witnesses_5_100.json`](twists/data/witnesses_5_100.json), checked without Lean by [`twists/scripts/verify_certificate.py`](twists/scripts/verify_certificate.py) | Theorem 5.9, Theorem 1.3(2) |

The axioms are declared in [`Cited.lean`](lean/CodingTheoryLib/research/NMDSFourDesigns/Cited.lean),
[`CitedUnique.lean`](lean/CodingTheoryLib/research/NMDSFourDesigns/CitedUnique.lean) and
[`Computed.lean`](lean/CodingTheoryLib/research/NMDSFourDesigns/Computed.lean). Lemma 4.2, Theorem 1.2 and
Corollary 4.4 are also proved with the overgroup property as an explicit hypothesis instead of an axiom
(`lem_4_2_of_overgroup`, `thm_1_2_of_overgroup`, `cor_4_4_of_overgroup`).
