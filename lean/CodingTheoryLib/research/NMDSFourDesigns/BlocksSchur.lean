import CodingTheoryLib.research.NMDSFourDesigns.Blocks
import CodingTheoryLib.research.NMDSFourDesigns.Schur

/-!
# Proposition 4.1 with Schur polynomials

The determinant criteria of `Blocks.lean`, rewritten with the bialternant formula
(`Cited.bialternant`): on distinct points the block determinants vanish iff `s_{(k,k,k)}` resp.
`s_{(k,k)}` does, `k = τ - 3`.
-/

namespace NMDSFourDesigns.Formal

open Finset MvPolynomial

theorem schur_sum_six (k : ℕ) : ∑ i, (![k, k, k, 0, 0, 0] : Fin 6 → ℕ) i = 3 * k := by
  simp [Fin.sum_univ_six]; ring

theorem schur_sum_four (k : ℕ) : ∑ i, (![k, k, 0, 0] : Fin 4 → ℕ) i = 2 * k := by
  simp [Fin.sum_univ_four]; ring

theorem prop_4_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (τ : ℕ) (hτ : τ = 4 ∨ τ = 2 ^ (e + 1)) :
    (∀ t : Fin 6 → F, Function.Injective t →
        (Dependent τ (univ.image fun i => some (t i)) ↔
          MvPolynomial.eval t (schur 6 F ![τ - 3, τ - 3, τ - 3, 0, 0, 0]) = 0)) ∧
      (∀ x : Fin 4 → F, Function.Injective x → (∀ i, x i ≠ 0) →
        (Dependent τ (insert none (insert (some 0) (univ.image fun i => some (x i)))) ↔
          MvPolynomial.eval x (schur 4 F ![τ - 3, τ - 3, 0, 0]) = 0)) ∧
      (schur 6 F ![τ - 3, τ - 3, τ - 3, 0, 0, 0]).IsHomogeneous (3 * (τ - 3)) ∧
      (schur 4 F ![τ - 3, τ - 3, 0, 0]).IsHomogeneous (2 * (τ - 3)) := by
  have hτ4 : 4 ≤ τ := by
    rcases hτ with rfl | rfl
    · exact le_rfl
    · calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨fun t ht => ?_, fun x hx hx0 => ?_, ?_, ?_⟩
  · rw [prop_4_1_1 τ hτ4 t ht, det_six_eq τ (by omega) t,
      mul_eq_zero, or_iff_right ((Matrix.det_vandermonde_ne_zero_iff).2 ht)]
  · rw [prop_4_1_2 τ hτ4 x hx hx0, det_four_eq τ (by omega) x,
      mul_eq_zero, or_iff_right ((Matrix.det_vandermonde_ne_zero_iff).2 hx)]
  · simpa [schur_sum_six] using schur_isHomogeneous (R := F) 6 ![τ - 3, τ - 3, τ - 3, 0, 0, 0]
  · simpa [schur_sum_four] using schur_isHomogeneous (R := F) 4 ![τ - 3, τ - 3, 0, 0]

theorem prop_4_1_tau4_schur {F : Type*} [Field F] [CharP F 2] (t : Fin 6 → F)
    (ht : Function.Injective t) (x : Fin 4 → F) (hx : Function.Injective x) :
    (MvPolynomial.eval t (schur 6 F ![1, 1, 1, 0, 0, 0]) = 0 ↔ (univ.val.map t).esymm 3 = 0) ∧
      (MvPolynomial.eval x (schur 4 F ![1, 1, 0, 0]) = 0 ↔ (univ.val.map x).esymm 2 = 0) := by
  obtain ⟨h6, h4⟩ := prop_4_1_tau4 t x
  have s6 := det_six_eq 4 (by norm_num) t
  have s4 := det_four_eq 4 (by norm_num) x
  norm_num at s6 s4
  have hV6 := (Matrix.det_vandermonde_ne_zero_iff).2 ht
  have hV4 := (Matrix.det_vandermonde_ne_zero_iff).2 hx
  constructor
  · have := s6.symm.trans h6
    rw [mul_right_inj' hV6] at this
    rw [this]
  · have := s4.symm.trans h4
    rw [mul_right_inj' hV4] at this
    rw [this]

theorem prop_4_1_3_schur {F K : Type*} [Field F] [Fintype F] [Field K] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (u : Fin 6 → K) (hinj : Function.Injective u)
    (hu : ∀ i, u i ^ (Fintype.card F + 1) = 1) :
    ((Matrix.of fun i j => u i ^ (![2 ^ e - 1, 2 ^ e, 2 ^ e + 1, Fintype.card F + 2 - 2 ^ e,
        Fintype.card F + 1 - 2 ^ e, Fintype.card F - 2 ^ e] j)).det = 0 ↔
      MvPolynomial.eval u (schur 6 K ![2 ^ (e + 1) - 3, 2 ^ (e + 1) - 3, 2 ^ (e + 1) - 3, 0, 0, 0]) = 0) ∧
    ((Matrix.of fun i j => u i ^ (![1, 2, 3, Fintype.card F, Fintype.card F - 1,
        Fintype.card F - 2] j)).det = 0 ↔
      MvPolynomial.eval u (schur 6 K ![1, 1, 1, 0, 0, 0]) = 0) := by
  obtain ⟨hσ, h4⟩ := prop_4_1_3 (F := F) e he hq u hu
  have hV := (Matrix.det_vandermonde_ne_zero_iff).2 hinj
  have hσ3 : 3 ≤ 2 ^ (e + 1) := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, ?_⟩
  · rw [hσ, det_six_eq _ hσ3 u, mul_eq_zero, or_iff_right hV]
  · have s6 := det_six_eq 4 (by norm_num) u
    norm_num at s6
    rw [h4, s6, mul_eq_zero, or_iff_right hV]

end NMDSFourDesigns.Formal
