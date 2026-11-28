import CodingTheoryLib.research.NMDSFourDesigns.Defs

/-!
# Cited theorems used in Section 5, taken as axioms

Three results of other papers that Section 5 of the manuscript cites and Mathlib does not contain. Each axiom states
the cited theorem in the special case the manuscript uses, over a finite field `F` of characteristic two.
-/

namespace NMDSFourDesigns.Cited

open Finset

/-- [DTT21, Theorem 11] (Ding, Tang, Tonchev, Des. Codes Cryptogr. 89 (2021)): for `q = |F|` a power of two, the only
linear codes of length `q + 1` over `F` that are invariant under `PGL(2,q)` acting by coordinate permutations on
`PG(1,q)` are the zero code, the whole space, the repetition code and its dual. -/
axiom dtt21Theorem11 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 2 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (W : Submodule F (Option F → F))
    (hW : ∀ π ∈ PGL2 F, ∀ x ∈ W, (fun P => x (π.symm P)) ∈ W) :
    W = ⊥ ∨ W = ⊤ ∨ W = Submodule.span F {fun _ => (1 : F)} ∨
      W = dualCode (Submodule.span F {fun _ => (1 : F)})

/-- [GQ09] (Gow, Quinlan, Linear Algebra Appl. 430 (2009)), in the case used in Lemma 5.8: if `x ↦ x^(2^δ)` generates
the Galois group of `F` over `F₂` (`gcd(δ, h) = 1`), a nonzero polynomial `c₀ x + c₁ x^(2^δ) + c₂ x^(2^(2δ))` has an
`F₂`-kernel of dimension at most `2`, so at most `4` roots in `F`. -/
axiom gowQuinlan {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h δ : ℕ)
    (hq : Fintype.card F = 2 ^ h) (hδ : Nat.Coprime δ h) (c₀ c₁ c₂ : F) (hc : ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)) :
    (univ.filter fun x : F => c₀ * x + c₁ * x ^ 2 ^ δ + c₂ * x ^ 2 ^ (2 * δ) = 0).card ≤ 4

/-- [BZ20, Theorem 3.2 and Remark 3.3] (Bartoli, Zhou, J. Combin. Theory Ser. A 175 (2020)), for `q = 2`: if
`0 < i < J`, `J ≠ 2i` and `n > 4J + 2`, then `{0, i, J}` is not a Moore exponent set, that is, some nonzero
`c₀ x + c₁ x^(2^i) + c₂ x^(2^J)` has at least `8` roots in the field of order `2^n` (an `F₂`-kernel of dimension at
least `3`). -/
axiom bartoliZhou {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (n i J : ℕ)
    (hq : Fintype.card F = 2 ^ n) (hi : 0 < i) (hiJ : i < J) (hJ : J ≠ 2 * i) (hn : 4 * J + 2 < n) :
    ∃ c₀ c₁ c₂ : F, ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ∧
      8 ≤ (univ.filter fun x : F => c₀ * x + c₁ * x ^ 2 ^ i + c₂ * x ^ 2 ^ J = 0).card

end NMDSFourDesigns.Cited
