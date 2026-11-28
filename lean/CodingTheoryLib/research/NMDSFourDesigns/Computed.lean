import CodingTheoryLib.research.NMDSFourDesigns.Defs

/-!
# Computed facts, taken as axioms

The certificate of Section 5.3 of the manuscript, stated as one axiom. It is produced by
`papers/nmds_four_designs/twists/scripts/witness.py` (and `collide.py` for `h ≤ 27`) and checked independently by
`papers/nmds_four_designs/twists/scripts/verify_certificate.py` on `twists/data/witnesses_5_100.json`: for each of the
4608 pairs `(h, j)` with `5 ≤ h ≤ 100`, `2 ≤ j ≤ h - 2` and `{0, 1, j}` not an arithmetic progression modulo `h`, the
certificate records either that `gcd(j, h) ≥ 2` or `gcd(j - 1, h) ≥ 3` (2044 pairs), or an irreducible polynomial of
degree `h` over `F₂`, an element `a` and three `F₂`-independent roots of `x^(2^j) + a x² + (a + 1) x` (2564 pairs).
-/

namespace NMDSFourDesigns.Computed

open Finset

/-- The certificate of Section 5.3: for `5 ≤ h ≤ 100`, `2 ≤ j ≤ h - 2` with `{0, 1, j}` not an arithmetic progression
modulo `h`, `gcd(j, h) = 1` and `gcd(j - 1, h) ≤ 2`, some trinomial `x^(2^j) + a x² + b x` has at least `8` roots in
the field of order `2^h`. -/
axiom trinomialCertificate {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h j : ℕ)
    (hq : Fintype.card F = 2 ^ h) (hh5 : 5 ≤ h) (hh100 : h ≤ 100) (hj2 : 2 ≤ j) (hjh : j ≤ h - 2)
    (hap : ¬ ∃ b d : ZMod h, ({b, b + d, b + 2 * d} : Finset (ZMod h)) = {0, 1, (j : ZMod h)})
    (hg1 : Nat.gcd j h = 1) (hg2 : Nat.gcd (j - 1) h ≤ 2) :
    ∃ a b : F, 8 ≤ (univ.filter fun x : F => x ^ 2 ^ j + a * x ^ 2 + b * x = 0).card

end NMDSFourDesigns.Computed
