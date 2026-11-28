import CodingTheoryLib.research.NMDSFourDesigns.Defs

/-!
# Lemma 2.8(2), first sentence: `W_τ` is stable under linear substitution

For `τ = 2^j` in characteristic 2, `(aX + b)^τ = a^τ X^τ + b^τ`, so each term
`(aX + b)^e (cX + d)^(τ+2-e)` of the substituted form is a quadratic times `αX^τ + β`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

variable {F : Type*} [Field F]

@[simp] theorem wExp_zero (τ : ℕ) : wExp τ 0 = 0 := rfl
@[simp] theorem wExp_one (τ : ℕ) : wExp τ 1 = 1 := rfl
@[simp] theorem wExp_two (τ : ℕ) : wExp τ 2 = 2 := rfl
@[simp] theorem wExp_three (τ : ℕ) : wExp τ 3 = τ := rfl
@[simp] theorem wExp_four (τ : ℕ) : wExp τ 4 = τ + 1 := rfl
@[simp] theorem wExp_five (τ : ℕ) : wExp τ 5 = τ + 2 := rfl

theorem wForm_eq_stable (τ : ℕ) (c : Fin 6 → F) : wForm τ c = partA c + X ^ τ * partB c := by
  simp only [wForm, partA, partB, Fin.sum_univ_six, wExp_zero, wExp_one, wExp_two, wExp_three,
    wExp_four, wExp_five, pow_zero, pow_one, pow_add]
  ring

theorem coeff_wForm (τ : ℕ) (hτ : 3 ≤ τ) (c : Fin 6 → F) (i : ℕ) :
    (wForm τ c).coeff i = ∑ k, if wExp τ k = i then c k else 0 := by
  simp only [wForm, finset_sum_coeff, coeff_C_mul_X_pow]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : wExp τ k = i
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem wExp_le_stable (τ : ℕ) (k : Fin 6) : wExp τ k ≤ τ + 2 := by
  fin_cases k <;> simp [wExp] <;> omega

theorem frob_linear [CharP F 2] (j : ℕ) (a b : F) :
    (C a * X + C b) ^ 2 ^ j = C (a ^ 2 ^ j) * X ^ 2 ^ j + C (b ^ 2 ^ j) := by
  rw [add_pow_char_pow (R := F[X]) (p := 2), mul_pow, C_pow, C_pow]

theorem lem_2_8_2_stable {F : Type*} [Field F] [CharP F 2] (τ j : ℕ) (hj : 2 ≤ j) (hτ : τ = 2 ^ j)
    (cv : Fin 6 → F) :
    (∀ a b c d : F, ∃ c' : Fin 6 → F, substForm (τ + 2) a b c d (wForm τ cv) = wForm τ c') ∧
      ∀ φ : F ≃+* F, (wForm τ cv).map φ.toRingHom = wForm τ fun i => φ (cv i) := by
  have hτ3 : 3 ≤ τ := by
    subst hτ
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  refine ⟨fun a b c d => ?_, fun φ => ?_⟩
  · -- The substituted form, one term per exponent of `W_τ`.
    have hsum : substForm (τ + 2) a b c d (wForm τ cv) =
        ∑ k, C (cv k) * (C a * X + C b) ^ wExp τ k * (C c * X + C d) ^ (τ + 2 - wExp τ k) := by
      rw [substForm]
      simp_rw [coeff_wForm τ hτ3, map_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_eq_single (wExp τ k)]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact absurd (mem_range.2 (Nat.lt_succ_of_le (wExp_le_stable τ k))) h
    set La := C a * X + C b
    set Lc := C c * X + C d
    have hLa : La ^ τ = C (a ^ τ) * X ^ τ + C (b ^ τ) := by subst hτ; exact frob_linear j a b
    have hLc : Lc ^ τ = C (c ^ τ) * X ^ τ + C (d ^ τ) := by subst hτ; exact frob_linear j c d
    set R1 := C (cv 0) * Lc ^ 2 + C (cv 1) * (La * Lc) + C (cv 2) * La ^ 2
    set R2 := C (cv 3) * Lc ^ 2 + C (cv 4) * (La * Lc) + C (cv 5) * La ^ 2
    have hR : substForm (τ + 2) a b c d (wForm τ cv) =
        (C (d ^ τ) * R1 + C (b ^ τ) * R2) + X ^ τ * (C (c ^ τ) * R1 + C (a ^ τ) * R2) := by
      rw [hsum]
      simp only [Fin.sum_univ_six, wExp_zero, wExp_one, wExp_two, wExp_three, wExp_four,
        wExp_five]
      have e0 : τ + 2 - 0 = τ + 2 := rfl
      have e1 : τ + 2 - 1 = τ + 1 := by omega
      have e2 : τ + 2 - 2 = τ := by omega
      have e3 : τ + 2 - τ = 2 := by omega
      have e4 : τ + 2 - (τ + 1) = 1 := by omega
      have e5 : τ + 2 - (τ + 2) = 0 := by omega
      rw [e0, e1, e2, e3, e4, e5, pow_add La τ 1, pow_add La τ 2, pow_add Lc τ 1, pow_add Lc τ 2,
        hLa, hLc]
      ring
    -- Both brackets are quadratics; read off their coefficients.
    have hdeg : ∀ R : F[X], R.natDegree ≤ 2 → R = C (R.coeff 0) + C (R.coeff 1) * X + C (R.coeff 2) * X ^ 2 := by
      intro R hR
      conv_lhs => rw [R.as_sum_range' 3 (by omega)]
      simp [sum_range_succ, ← C_mul_X_pow_eq_monomial]
    have hq1 : (C (d ^ τ) * R1 + C (b ^ τ) * R2).natDegree ≤ 2 := by
      simp only [R1, R2, La, Lc]; compute_degree
    have hq2 : (C (c ^ τ) * R1 + C (a ^ τ) * R2).natDegree ≤ 2 := by
      simp only [R1, R2, La, Lc]; compute_degree
    set P1 := C (d ^ τ) * R1 + C (b ^ τ) * R2
    set P2 := C (c ^ τ) * R1 + C (a ^ τ) * R2
    refine ⟨![P1.coeff 0, P1.coeff 1, P1.coeff 2, P2.coeff 0, P2.coeff 1, P2.coeff 2], ?_⟩
    rw [hR, wForm_eq_stable]
    have hA : partA ![P1.coeff 0, P1.coeff 1, P1.coeff 2, P2.coeff 0, P2.coeff 1, P2.coeff 2] = P1 := by
      conv_rhs => rw [hdeg P1 hq1]
      rfl
    have hB : partB ![P1.coeff 0, P1.coeff 1, P1.coeff 2, P2.coeff 0, P2.coeff 1, P2.coeff 2] = P2 := by
      conv_rhs => rw [hdeg P2 hq2]
      rfl
    rw [hA, hB]
  · simp only [wForm, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
    rfl

end NMDSFourDesigns.Formal
