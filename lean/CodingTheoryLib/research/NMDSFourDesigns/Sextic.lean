import CodingTheoryLib.research.NMDSFourDesigns.Sigma
import CodingTheoryLib.research.NMDSFourDesigns.Forms

/-!
# Lemma 3.1 and Corollary 3.2: the sextic of a member of `W_σ`

`q = 2^(2e+1)`, `s = 2^e`, `σ = 2s`, `P = A + X^σ B = wForm σ c`, `G = sextic σ c`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

section Basic

variable {F : Type*} [Field F]

theorem wForm_eq (τ : ℕ) (c : Fin 6 → F) : wForm τ c = partA c + X ^ τ * partB c := by
  simp [wForm, wExp, partA, partB, Fin.sum_univ_six]
  ring

theorem natDegree_partA_le (c : Fin 6 → F) : (partA c).natDegree ≤ 2 := by
  unfold partA; compute_degree

theorem natDegree_partB_le (c : Fin 6 → F) : (partB c).natDegree ≤ 2 := by
  unfold partB; compute_degree

@[simp] theorem coeff_partA_two (c : Fin 6 → F) : (partA c).coeff 2 = c 2 := by
  simp [partA]

@[simp] theorem coeff_partB_two (c : Fin 6 → F) : (partB c).coeff 2 = c 5 := by
  simp [partB]

@[simp] theorem coeff_partB_one (c : Fin 6 → F) : (partB c).coeff 1 = c 4 := by
  simp [partB]

@[simp] theorem coeff_partB_zero (c : Fin 6 → F) : (partB c).coeff 0 = c 3 := by
  simp [partB]

theorem coeff_wForm_add {τ : ℕ} (hτ : 3 ≤ τ) (c : Fin 6 → F) (j : ℕ) :
    (wForm τ c).coeff (τ + j) = (partB c).coeff j := by
  rw [wForm_eq, coeff_add, coeff_X_pow_mul', if_pos (by omega),
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_partA_le c) (by omega)), zero_add]
  congr 1
  omega

theorem coeff_wForm_two {τ : ℕ} (hτ : 3 ≤ τ) (c : Fin 6 → F) : (wForm τ c).coeff 2 = c 2 := by
  rw [wForm_eq, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero, coeff_partA_two]

theorem natDegree_wForm_le' (τ : ℕ) (c : Fin 6 → F) : (wForm τ c).natDegree ≤ τ + 2 := by
  rw [wForm_eq]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_partA_le c).trans (by omega)) ?_)
  refine (natDegree_mul_le).trans ?_
  have := natDegree_partB_le c
  have : (X ^ τ : F[X]).natDegree ≤ τ := natDegree_X_pow_le τ
  omega

theorem wForm_ne_zero {τ : ℕ} (hτ : 3 ≤ τ) {c : Fin 6 → F} (hc : c 2 ≠ 0 ∨ c 5 ≠ 0) :
    wForm τ c ≠ 0 := by
  intro h
  rcases hc with h2 | h5
  · apply h2; rw [← coeff_wForm_two hτ c, h, coeff_zero]
  · apply h5; rw [← coeff_partB_two c, ← coeff_wForm_add hτ c 2, h, coeff_zero]

theorem natDegree_sextic_le (σ : ℕ) (c : Fin 6 → F) : (sextic σ c).natDegree ≤ 6 := by
  unfold sextic partA partB; compute_degree

end Basic

section CharTwo

variable {F : Type*} [Field F] [CharP F 2]

theorem quad_frob (n : ℕ) (q0 q1 q2 : F) :
    (C q0 + C q1 * X + C q2 * X ^ 2) ^ 2 ^ n =
      C (q0 ^ 2 ^ n) + C (q1 ^ 2 ^ n) * X ^ 2 ^ n + C (q2 ^ 2 ^ n) * (X ^ 2 ^ n) ^ 2 := by
  rw [add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow,
    pow_right_comm X 2]

/-- The polynomial identity behind Lemma 3.1(2):
`G = B² P^σ + B² (X^q + X)² B^σ + P B (b₁^σ X² + a₁^σ) + P² (b₂^σ X² + a₂^σ)`. -/
theorem sextic_eq_frob (e : ℕ) (c : Fin 6 → F) :
    sextic (2 ^ (e + 1)) c =
      partB c ^ 2 * wForm (2 ^ (e + 1)) c ^ 2 ^ (e + 1) +
        partB c ^ 2 * (X ^ 2 ^ (2 * e + 1) + X) ^ 2 * partB c ^ 2 ^ (e + 1) +
        wForm (2 ^ (e + 1)) c * partB c * (C (c 4 ^ 2 ^ (e + 1)) * X ^ 2 + C (c 1 ^ 2 ^ (e + 1))) +
        wForm (2 ^ (e + 1)) c ^ 2 * (C (c 5 ^ 2 ^ (e + 1)) * X ^ 2 + C (c 2 ^ 2 ^ (e + 1))) := by
  have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hP := wForm_eq (2 ^ (e + 1)) c
  have hA : partA c ^ 2 ^ (e + 1) = C (c 0 ^ 2 ^ (e + 1)) + C (c 1 ^ 2 ^ (e + 1)) * X ^ 2 ^ (e + 1) +
      C (c 2 ^ 2 ^ (e + 1)) * (X ^ 2 ^ (e + 1)) ^ 2 := quad_frob (e + 1) _ _ _
  have hB : partB c ^ 2 ^ (e + 1) = C (c 3 ^ 2 ^ (e + 1)) + C (c 4 ^ 2 ^ (e + 1)) * X ^ 2 ^ (e + 1) +
      C (c 5 ^ 2 ^ (e + 1)) * (X ^ 2 ^ (e + 1)) ^ 2 := quad_frob (e + 1) _ _ _
  have hPσ : wForm (2 ^ (e + 1)) c ^ 2 ^ (e + 1) =
      partA c ^ 2 ^ (e + 1) + (X ^ 2 ^ (e + 1)) ^ 2 ^ (e + 1) * partB c ^ 2 ^ (e + 1) := by
    rw [hP, add_pow_char_pow, mul_pow]
  have hXX : (X ^ 2 ^ (e + 1) : F[X]) ^ 2 ^ (e + 1) = X ^ 2 ^ (2 * e + 1) * X ^ 2 ^ (2 * e + 1) := by
    rw [← pow_mul, ← pow_add]
    ring
  have hsq : (X ^ 2 ^ (2 * e + 1) + X : F[X]) ^ 2 = X ^ 2 ^ (2 * e + 1) * X ^ 2 ^ (2 * e + 1) + X ^ 2 := by
    rw [CharTwo.add_sq, sq]
  rw [hPσ, hXX, hsq, hA, hB, hP]
  unfold sextic
  generalize partA c = A
  generalize partB c = B
  generalize (X ^ 2 ^ (e + 1) : F[X]) = Y
  generalize (X ^ 2 ^ (2 * e + 1) : F[X]) = Z
  generalize C (c 0 ^ 2 ^ (e + 1)) = α0
  generalize C (c 1 ^ 2 ^ (e + 1)) = α1
  generalize C (c 2 ^ 2 ^ (e + 1)) = α2
  generalize C (c 3 ^ 2 ^ (e + 1)) = β0
  generalize C (c 4 ^ 2 ^ (e + 1)) = β1
  generalize C (c 5 ^ 2 ^ (e + 1)) = β2
  linear_combination (-(Z * Z * B ^ 2 * (β0 + β1 * Y + β2 * Y ^ 2) +
    B ^ 2 * (α1 * Y + α2 * Y ^ 2 + β1 * X ^ 2 * Y + β2 * X ^ 2 * Y ^ 2) +
    A * Y * B * (β2 * X ^ 2 + α2))) * h2

/-- `G = (L₀ B + L₂ A)² + L₁² A B` with `Lⱼ = bⱼ^s X + aⱼ^s`, `L₁² = b₁^σ X² + a₁^σ`. -/
theorem sextic_eq_sq_add (e : ℕ) (c : Fin 6 → F) :
    sextic (2 ^ (e + 1)) c =
      ((C (c 3 ^ 2 ^ e) * X + C (c 0 ^ 2 ^ e)) * partB c +
          (C (c 5 ^ 2 ^ e) * X + C (c 2 ^ 2 ^ e)) * partA c) ^ 2 +
        (C (c 4 ^ 2 ^ (e + 1)) * X ^ 2 + C (c 1 ^ 2 ^ (e + 1))) * (partA c * partB c) := by
  have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hsq : ∀ y : F, y ^ 2 ^ (e + 1) = (y ^ 2 ^ e) ^ 2 := fun y => by
    rw [← pow_mul, pow_succ]
  unfold sextic
  rw [hsq (c 3), hsq (c 0), hsq (c 5), hsq (c 2), map_pow C (c 3 ^ 2 ^ e) 2, map_pow C (c 0 ^ 2 ^ e) 2,
    map_pow C (c 5 ^ 2 ^ e) 2, map_pow C (c 2 ^ 2 ^ e) 2]
  generalize partA c = A
  generalize partB c = B
  generalize C (c 0 ^ 2 ^ e) = a0
  generalize C (c 2 ^ 2 ^ e) = a2
  generalize C (c 3 ^ 2 ^ e) = b0
  generalize C (c 5 ^ 2 ^ e) = b2
  linear_combination (-(b0 * a0 * X * B ^ 2 + (b0 * X + a0) * (b2 * X + a2) * A * B +
    b2 * a2 * X * A ^ 2)) * h2

theorem derivative_sextic (e : ℕ) (c : Fin 6 → F) :
    derivative (sextic (2 ^ (e + 1)) c) =
      (C (c 4 ^ 2 ^ (e + 1)) * X ^ 2 + C (c 1 ^ 2 ^ (e + 1))) * (C (c 1) * partB c + C (c 4) * partA c) := by
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [sextic_eq_sq_add]
  simp only [partA, partB, derivative_add, derivative_mul, derivative_sq, derivative_C, derivative_X,
    h2', C_0, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- `G ≠ 0` (Lemma 3.1(1)). -/
theorem sextic_ne_zero (e : ℕ) {c : Fin 6 → F} (hc : FormsCoprime c) : sextic (2 ^ (e + 1)) c ≠ 0 := by
  have hσ0 : (2 : ℕ) ^ (e + 1) ≠ 0 := by positivity
  have hs0 : (2 : ℕ) ^ e ≠ 0 := by positivity
  have hA0 : ∀ {y : F}, y ^ 2 ^ (e + 1) = 0 → y = 0 := fun h => pow_eq_zero_iff hσ0 |>.1 h
  have hA0' : ∀ {y : F}, y ^ 2 ^ e = 0 → y = 0 := fun h => pow_eq_zero_iff hs0 |>.1 h
  have hdegA : c 2 ≠ 0 → 2 ≤ (partA c).natDegree := fun h =>
    le_natDegree_of_ne_zero (by rwa [coeff_partA_two])
  have hdegB : c 5 ≠ 0 → 2 ≤ (partB c).natDegree := fun h =>
    le_natDegree_of_ne_zero (by rwa [coeff_partB_two])
  have hAne : c 2 ≠ 0 → partA c ≠ 0 := fun h hA => by
    have := hdegA h; rw [hA, natDegree_zero] at this; omega
  have hBne : c 5 ≠ 0 → partB c ≠ 0 := fun h hB => by
    have := hdegB h; rw [hB, natDegree_zero] at this; omega
  intro hG
  -- Step 1: `a₁ = b₁ = 0`, from the derivative.
  have hder0 : (C (c 4 ^ 2 ^ (e + 1)) * X ^ 2 + C (c 1 ^ 2 ^ (e + 1))) *
      (C (c 1) * partB c + C (c 4) * partA c) = 0 := by
    rw [← derivative_sextic, hG, derivative_zero]
  have h14 : c 1 = 0 ∧ c 4 = 0 := by
    rcases mul_eq_zero.1 hder0 with hL | hlin
    · have h0 := congrArg (coeff · 0) hL
      have h2 := congrArg (coeff · 2) hL
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero] at h0 h2
      norm_num at h0 h2
      exact ⟨h0, h2⟩
    · obtain ⟨u, v, huv⟩ := hc.1
      have hAd : partA c ∣ C (c 1) :=
        ⟨C (c 1) * u - C (c 4) * v, by linear_combination (-C (c 1)) * huv + v * hlin⟩
      have hBd : partB c ∣ C (c 4) :=
        ⟨C (c 4) * v - C (c 1) * u, by linear_combination (-C (c 4)) * huv + u * hlin⟩
      rcases hc.2 with ha2 | hb2
      · have h1 : c 1 = 0 := by
          by_contra h1
          have := natDegree_le_of_dvd hAd (C_ne_zero.2 h1)
          rw [natDegree_C] at this
          have := hdegA ha2; omega
        rw [h1, C_0, zero_mul, zero_add] at hlin
        exact ⟨h1, C_eq_zero.1 ((mul_eq_zero.1 hlin).resolve_right (hAne ha2))⟩
      · have h4 : c 4 = 0 := by
          by_contra h4
          have := natDegree_le_of_dvd hBd (C_ne_zero.2 h4)
          rw [natDegree_C] at this
          have := hdegB hb2; omega
        rw [h4, C_0, zero_mul, add_zero] at hlin
        exact ⟨C_eq_zero.1 ((mul_eq_zero.1 hlin).resolve_right (hBne hb2)), h4⟩
  -- Step 2: `G = M²`, so `M = L₀ B + L₂ A = 0`, impossible by coprimality and degrees.
  rw [sextic_eq_sq_add, h14.1, h14.2, zero_pow hσ0, C_0, zero_mul, zero_add, zero_mul, add_zero]
    at hG
  have hM := pow_eq_zero_iff (two_ne_zero) |>.1 hG
  set L0 := C (c 3 ^ 2 ^ e) * X + C (c 0 ^ 2 ^ e) with hL0
  set L2 := C (c 5 ^ 2 ^ e) * X + C (c 2 ^ 2 ^ e) with hL2
  have hAL0 : partA c ∣ L0 := hc.1.dvd_of_dvd_mul_right ⟨-L2, by linear_combination hM⟩
  have hBL2 : partB c ∣ L2 := hc.1.symm.dvd_of_dvd_mul_right ⟨-L0, by linear_combination hM⟩
  have hL0deg : L0.natDegree ≤ 1 := natDegree_linear_le
  have hL2deg : L2.natDegree ≤ 1 := natDegree_linear_le
  rcases hc.2 with ha2 | hb2
  · have hL0z : L0 = 0 := by
      by_contra h
      have := natDegree_le_of_dvd hAL0 h
      have := hdegA ha2; omega
    rw [hL0z, zero_mul, zero_add] at hM
    have hL2z := (mul_eq_zero.1 hM).resolve_right (hAne ha2)
    have := congrArg (coeff · 0) hL2z
    simp only [hL2, coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, mul_zero, zero_add,
      coeff_zero] at this
    exact ha2 (hA0' this)
  · have hL2z : L2 = 0 := by
      by_contra h
      have := natDegree_le_of_dvd hBL2 h
      have := hdegB hb2; omega
    have := congrArg (coeff · 1) hL2z
    simp only [hL2, coeff_add, coeff_C_mul, coeff_X_one, coeff_C, mul_one, one_ne_zero, if_false,
      add_zero, coeff_zero] at this
    exact hb2 (hA0' this)

end CharTwo

/-! ## Coefficients of the sextic -/

section Coeffs

variable {F : Type*} [Field F]

/-- The sextic written out in the monomial basis. -/
theorem sextic_expand (σ : ℕ) (c : Fin 6 → F) :
    sextic σ c =
      C (c 0 ^ σ * c 3 ^ 2 + c 1 ^ σ * c 0 * c 3 + c 2 ^ σ * c 0 ^ 2) +
      C (2 * c 0 ^ σ * c 3 * c 4 + c 1 ^ σ * (c 0 * c 4 + c 1 * c 3) + 2 * c 2 ^ σ * c 0 * c 1) * X +
      C (c 0 ^ σ * (c 4 ^ 2 + 2 * c 3 * c 5) + c 1 ^ σ * (c 0 * c 5 + c 1 * c 4 + c 2 * c 3) +
          c 2 ^ σ * (c 1 ^ 2 + 2 * c 0 * c 2) +
          c 3 ^ σ * c 3 ^ 2 + c 4 ^ σ * c 0 * c 3 + c 5 ^ σ * c 0 ^ 2) * X ^ 2 +
      C (2 * c 0 ^ σ * c 4 * c 5 + c 1 ^ σ * (c 1 * c 5 + c 2 * c 4) + 2 * c 2 ^ σ * c 1 * c 2 +
          2 * c 3 ^ σ * c 3 * c 4 + c 4 ^ σ * (c 0 * c 4 + c 1 * c 3) + 2 * c 5 ^ σ * c 0 * c 1) * X ^ 3 +
      C (c 0 ^ σ * c 5 ^ 2 + c 1 ^ σ * c 2 * c 5 + c 2 ^ σ * c 2 ^ 2 +
          c 3 ^ σ * (c 4 ^ 2 + 2 * c 3 * c 5) + c 4 ^ σ * (c 0 * c 5 + c 1 * c 4 + c 2 * c 3) +
          c 5 ^ σ * (c 1 ^ 2 + 2 * c 0 * c 2)) * X ^ 4 +
      C (2 * c 3 ^ σ * c 4 * c 5 + c 4 ^ σ * (c 1 * c 5 + c 2 * c 4) + 2 * c 5 ^ σ * c 1 * c 2) * X ^ 5 +
      C (c 3 ^ σ * c 5 ^ 2 + c 4 ^ σ * c 2 * c 5 + c 5 ^ σ * c 2 ^ 2) * X ^ 6 := by
  unfold sextic partA partB
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem coeff_sextic_six (σ : ℕ) (c : Fin 6 → F) :
    (sextic σ c).coeff 6 = c 3 ^ σ * c 5 ^ 2 + c 4 ^ σ * c 2 * c 5 + c 5 ^ σ * c 2 ^ 2 := by
  rw [sextic_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem coeff_sextic_five (σ : ℕ) (c : Fin 6 → F) :
    (sextic σ c).coeff 5 =
      2 * c 3 ^ σ * c 4 * c 5 + c 4 ^ σ * (c 1 * c 5 + c 2 * c 4) + 2 * c 5 ^ σ * c 1 * c 2 := by
  rw [sextic_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem coeff_sextic_four (σ : ℕ) (c : Fin 6 → F) :
    (sextic σ c).coeff 4 =
      c 0 ^ σ * c 5 ^ 2 + c 1 ^ σ * c 2 * c 5 + c 2 ^ σ * c 2 ^ 2 +
          c 3 ^ σ * (c 4 ^ 2 + 2 * c 3 * c 5) + c 4 ^ σ * (c 0 * c 5 + c 1 * c 4 + c 2 * c 3) +
          c 5 ^ σ * (c 1 ^ 2 + 2 * c 0 * c 2) := by
  rw [sextic_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

end Coeffs

/-! ## Lemma 3.1(2): multiplicities at the zeros of `P` -/

section Mult

variable {F : Type*} [Field F]

/-- Coprime `A`, `B` have no common zero in `F`. -/
theorem not_common_root {c : Fin 6 → F} (hc : IsCoprime (partA c) (partB c)) (t : F) :
    ¬ ((partA c).eval t = 0 ∧ (partB c).eval t = 0) := by
  rintro ⟨hA, hB⟩
  obtain ⟨u, v, huv⟩ := hc
  have := congrArg (eval t) huv
  simp [hA, hB] at this

theorem partB_ne_zero {c : Fin 6 → F} (hc : FormsCoprime c) : partB c ≠ 0 := by
  intro hB
  have h1 := hc.1
  rw [hB, isCoprime_zero_right] at h1
  have h0 := natDegree_eq_zero_of_isUnit h1
  rcases hc.2 with h2 | h5
  · have := le_natDegree_of_ne_zero (p := partA c) (n := 2) (by rwa [coeff_partA_two])
    omega
  · apply h5; rw [← coeff_partB_two c, hB, coeff_zero]

variable [Fintype F] [CharP F 2]

/-- `X^q + X` has simple roots on `F`. -/
theorem rootMultiplicity_X_pow_card_add_X (t : F) :
    (X ^ Fintype.card F + X : F[X]).rootMultiplicity t = 1 := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hne : (X ^ Fintype.card F + X : F[X]) ≠ 0 := by
    intro h
    have := congrArg (coeff · 1) h
    simp [coeff_X_pow, coeff_X, show (1 : ℕ) ≠ Fintype.card F by omega] at this
  have hroot : (X ^ Fintype.card F + X : F[X]).IsRoot t := by
    simp [FiniteField.pow_card, CharTwo.add_self_eq_zero]
  have hder : ¬ (derivative (X ^ Fintype.card F + X : F[X])).IsRoot t := by
    simp [derivative_X_pow]
  apply le_antisymm
  · by_contra h
    exact hder ((one_lt_rootMultiplicity_iff_isRoot hne).1 (by omega)).2
  · exact (rootMultiplicity_pos hne).2 hroot

omit [Fintype F] in
theorem eval_derivative_wForm (e : ℕ) (c : Fin 6 → F) (t : F) :
    (derivative (wForm (2 ^ (e + 1)) c)).eval t = c 1 + c 4 * t ^ 2 ^ (e + 1) := by
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [wForm_eq]
  simp [partA, partB, derivative_X_pow, h2']
  linear_combination (c 2 * t + t * t ^ 2 ^ (e + 1) * c 5) * h2'

/-- Lemma 3.1(2) at a finite zero of `P`. -/
theorem rootMultiplicity_sextic (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    {c : Fin 6 → F} (hc : FormsCoprime c) (t : F) (hPt : (wForm (2 ^ (e + 1)) c).eval t = 0) :
    (sextic (2 ^ (e + 1)) c).rootMultiplicity t =
      min ((wForm (2 ^ (e + 1)) c).rootMultiplicity t) 2 := by
  obtain ⟨hpow, φ, hφ⟩ := lem_2_5_field e he hq
  have hσ3 : 3 ≤ 2 ^ (e + 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ e + 1))
  have hP0 : wForm (2 ^ (e + 1)) c ≠ 0 := wForm_ne_zero hσ3 hc.2
  have hBt : (partB c).eval t ≠ 0 := by
    intro hB
    apply not_common_root hc.1 t
    refine ⟨?_, hB⟩
    have := hPt
    rwa [wForm_eq, eval_add, eval_mul, hB, mul_zero, add_zero] at this
  have hB0 : partB c ≠ 0 := fun h => hBt (by rw [h, eval_zero])
  have hm1 : 1 ≤ (wForm (2 ^ (e + 1)) c).rootMultiplicity t := (rootMultiplicity_pos hP0).2 hPt
  have hXt : X - C t ∣ wForm (2 ^ (e + 1)) c := dvd_iff_isRoot.2 hPt
  have hXX := rootMultiplicity_X_pow_card_add_X t
  rw [hq] at hXX
  have hXX0 : (X ^ 2 ^ (2 * e + 1) + X : F[X]) ≠ 0 := by
    intro h; rw [h, rootMultiplicity_zero] at hXX; omega
  have hXXt : X - C t ∣ (X ^ 2 ^ (2 * e + 1) + X : F[X]) :=
    dvd_iff_isRoot.2 ((rootMultiplicity_pos hXX0).1 (by omega))
  -- the value of `L₁ = b₁^σ X² + a₁^σ` at `t` is `P'(t)^σ`
  have hL1t : (C (c 4 ^ 2 ^ (e + 1)) * X ^ 2 + C (c 1 ^ 2 ^ (e + 1))).eval t =
      ((derivative (wForm (2 ^ (e + 1)) c)).eval t) ^ 2 ^ (e + 1) := by
    have hφσ : ∀ y : F, y ^ 2 ^ (e + 1) = φ y := fun y => ((hφ y).1).symm
    rw [eval_derivative_wForm]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [← (hpow t).2.2]
    simp only [hφσ, map_add, map_mul]
    ring
  rw [sextic_eq_frob]
  set P := wForm (2 ^ (e + 1)) c with hPdef
  set B := partB c with hBdef
  set L1 := C (c 4 ^ 2 ^ (e + 1)) * X ^ 2 + C (c 1 ^ 2 ^ (e + 1)) with hL1def
  set L2 := C (c 5 ^ 2 ^ (e + 1)) * X ^ 2 + C (c 2 ^ 2 ^ (e + 1)) with hL2def
  set XX := (X ^ 2 ^ (2 * e + 1) + X : F[X]) with hXXdef
  set m := P.rootMultiplicity t with hm
  have hBtσ : ¬ (B ^ 2 ^ (e + 1)).IsRoot t := by
    simp only [IsRoot, eval_pow]; exact pow_ne_zero _ hBt
  have hBt2 : ¬ (B ^ 2).IsRoot t := by
    simp only [IsRoot, eval_pow]; exact pow_ne_zero _ hBt
  have hT1 : ∀ k ≤ 2 ^ (e + 1), (X - C t) ^ k ∣ B ^ 2 * P ^ 2 ^ (e + 1) := fun k hk =>
    ((pow_dvd_pow _ hk).trans (pow_dvd_pow_of_dvd hXt _)).mul_left _
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · -- simple zero: `ord G = 1`, carried by `P B L₁`
    have hm1' : m = 1 := by omega
    have hP't : (derivative P).eval t ≠ 0 := by
      intro h
      have := (one_lt_rootMultiplicity_iff_isRoot hP0).2 ⟨hPt, h⟩
      omega
    have hL1ne : ¬ L1.IsRoot t := by
      rw [IsRoot, hL1t]; exact pow_ne_zero _ hP't
    have hL10 : L1 ≠ 0 := fun h => hL1ne (by rw [h]; simp)
    have hT30 : P * B * L1 ≠ 0 := mul_ne_zero (mul_ne_zero hP0 hB0) hL10
    have hT3 : (P * B * L1).rootMultiplicity t = 1 := by
      rw [rootMultiplicity_mul hT30, rootMultiplicity_mul (mul_ne_zero hP0 hB0),
        rootMultiplicity_eq_zero hL1ne, rootMultiplicity_eq_zero hBt, ← hm, hm1']
    have hdvd : (X - C t) ^ (1 + 1) ∣
        B ^ 2 * P ^ 2 ^ (e + 1) + B ^ 2 * XX ^ 2 * B ^ 2 ^ (e + 1) + P ^ 2 * L2 := by
      refine dvd_add (dvd_add (hT1 2 (by omega)) ?_) ?_
      · exact ((pow_dvd_pow_of_dvd hXXt 2).mul_left _).mul_right _
      · exact (pow_dvd_pow_of_dvd hXt 2).mul_right _
    rw [show B ^ 2 * P ^ 2 ^ (e + 1) + B ^ 2 * XX ^ 2 * B ^ 2 ^ (e + 1) + P * B * L1 + P ^ 2 * L2 =
        (B ^ 2 * P ^ 2 ^ (e + 1) + B ^ 2 * XX ^ 2 * B ^ 2 ^ (e + 1) + P ^ 2 * L2) + P * B * L1 by ring,
      rootMultiplicity_add_of_dvd hT30 hT3 hdvd]
    omega
  · -- multiple zero: `ord G = 2`, carried by `B² (X^q + X)² B^σ`
    have hP't : (derivative P).eval t = 0 :=
      ((one_lt_rootMultiplicity_iff_isRoot hP0).1 (by omega)).2
    have hL1d : X - C t ∣ L1 := by
      rw [dvd_iff_isRoot, IsRoot, hL1t, hP't, zero_pow (by positivity)]
    have h2P : (X - C t) ^ 2 ∣ P := (le_rootMultiplicity_iff hP0).1 hm2
    have hT20 : B ^ 2 * XX ^ 2 * B ^ 2 ^ (e + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ hXX0)) (pow_ne_zero _ hB0)
    have hT2 : (B ^ 2 * XX ^ 2 * B ^ 2 ^ (e + 1)).rootMultiplicity t = 2 := by
      rw [rootMultiplicity_mul hT20, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hB0)
        (pow_ne_zero _ hXX0)), rootMultiplicity_eq_zero hBtσ, rootMultiplicity_eq_zero hBt2, sq XX,
        rootMultiplicity_mul (mul_ne_zero hXX0 hXX0), hXX]
    have hdvd : (X - C t) ^ (2 + 1) ∣ B ^ 2 * P ^ 2 ^ (e + 1) + P * B * L1 + P ^ 2 * L2 := by
      refine dvd_add (dvd_add (hT1 3 hσ3) ?_) ?_
      · have := mul_dvd_mul h2P hL1d
        rw [← pow_succ] at this
        exact this.trans ⟨B, by ring⟩
      · have := pow_dvd_pow_of_dvd h2P 2
        rw [← pow_mul] at this
        exact ((pow_dvd_pow _ (by norm_num)).trans this).mul_right _
    rw [show B ^ 2 * P ^ 2 ^ (e + 1) + B ^ 2 * XX ^ 2 * B ^ 2 ^ (e + 1) + P * B * L1 + P ^ 2 * L2 =
        (B ^ 2 * P ^ 2 ^ (e + 1) + P * B * L1 + P ^ 2 * L2) + B ^ 2 * XX ^ 2 * B ^ 2 ^ (e + 1) by ring,
      rootMultiplicity_add_of_dvd hT20 hT2 hdvd]
    omega

omit [Fintype F] in
/-- Lemma 3.1(2) at `∞`. -/
theorem mult_sextic_none (e : ℕ) (he : 2 ≤ e) {c : Fin 6 → F} (hc : FormsCoprime c)
    (hP : formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) none = 0) :
    mult 6 (sextic (2 ^ (e + 1)) c) none =
      min (mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) none) 2 := by
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  have hσ0 : 2 ^ (e + 1) ≠ 0 := by positivity
  have hσ3 : 3 ≤ 2 ^ (e + 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ e + 1))
  have hcoeff := coeff_wForm_add hσ3 c
  have h5 : c 5 = 0 := by
    rw [formEval_none, hcoeff 2, coeff_partB_two] at hP; exact hP
  have h2 : c 2 ≠ 0 := hc.2.resolve_right (not_not.2 h5)
  have hPdeg := natDegree_wForm_le' (2 ^ (e + 1)) c
  have hGdeg := natDegree_sextic_le (2 ^ (e + 1)) c
  have hG6 : (sextic (2 ^ (e + 1)) c).coeff (6 - 0) = 0 := by
    rw [Nat.sub_zero, coeff_sextic_six, h5]; simp
  have hP0 : (wForm (2 ^ (e + 1)) c).coeff (2 ^ (e + 1) + 2 - 0) = 0 := by
    rw [Nat.sub_zero, hcoeff 2, coeff_partB_two, h5]
  by_cases h4 : c 4 = 0
  · -- `B = b₀`: both multiplicities are `2`
    have h3 : c 3 ≠ 0 := by
      intro h3
      apply partB_ne_zero hc
      simp [partB, h3, h4, h5]
    have hP2 : mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) none = 2 := by
      refine mult_none_eq hPdeg (by omega) (fun j hj => ?_) ?_
      · interval_cases j
        · exact hP0
        · rw [show 2 ^ (e + 1) + 2 - 1 = 2 ^ (e + 1) + 1 by omega, hcoeff 1, coeff_partB_one, h4]
      · rwa [show 2 ^ (e + 1) + 2 - 2 = 2 ^ (e + 1) + 0 by omega, hcoeff 0, coeff_partB_zero]
    have hG2 : mult 6 (sextic (2 ^ (e + 1)) c) none = 2 := by
      refine mult_none_eq hGdeg (by omega) (fun j hj => ?_) ?_
      · interval_cases j
        · exact hG6
        · rw [show 6 - 1 = 5 from rfl, coeff_sextic_five, h4, h5]; simp
      · rw [show 6 - 2 = 4 from rfl, coeff_sextic_four, h4, h5]
        have : c 2 ^ 2 ^ (e + 1) * c 2 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h2)
        simpa [hσ0, h2'] using this
    rw [hP2, hG2]; rfl
  · -- `b₁ ≠ 0`: both multiplicities are `1`
    have hP1 : mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) none = 1 := by
      refine mult_none_eq hPdeg (by omega) (fun j hj => ?_) ?_
      · interval_cases j; exact hP0
      · rwa [show 2 ^ (e + 1) + 2 - 1 = 2 ^ (e + 1) + 1 by omega, hcoeff 1, coeff_partB_one]
    have hG1 : mult 6 (sextic (2 ^ (e + 1)) c) none = 1 := by
      refine mult_none_eq hGdeg (by omega) (fun j hj => ?_) ?_
      · interval_cases j; exact hG6
      · rw [show 6 - 1 = 5 from rfl, coeff_sextic_five, h5]
        have : c 4 ^ 2 ^ (e + 1) * (c 2 * c 4) ≠ 0 := mul_ne_zero (pow_ne_zero _ h4) (mul_ne_zero h2 h4)
        simpa [hσ0] using this
    rw [hP1, hG1]; rfl

end Mult

/-! ## Lemma 3.1(3): the involution, in homogeneous coordinates -/

section Involution

variable {F : Type*} [Field F]

/-- The binary quadratic form `q₀ v² + q₁ u v + q₂ u²`. -/
def quadH (q0 q1 q2 u v : F) : F := q0 * v ^ 2 + q1 * u * v + q2 * u ^ 2

/-- The sextic as a binary form: `u² B^σ(A_h, B_h) + v² A^σ(A_h, B_h)`. -/
def sexticH (σ : ℕ) (c : Fin 6 → F) (u v : F) : F :=
  u ^ 2 * (c 3 ^ σ * quadH (c 3) (c 4) (c 5) u v ^ 2 +
      c 4 ^ σ * quadH (c 0) (c 1) (c 2) u v * quadH (c 3) (c 4) (c 5) u v +
      c 5 ^ σ * quadH (c 0) (c 1) (c 2) u v ^ 2) +
    v ^ 2 * (c 0 ^ σ * quadH (c 3) (c 4) (c 5) u v ^ 2 +
      c 1 ^ σ * quadH (c 0) (c 1) (c 2) u v * quadH (c 3) (c 4) (c 5) u v +
      c 2 ^ σ * quadH (c 0) (c 1) (c 2) u v ^ 2)

theorem quadH_smul (q0 q1 q2 l u v : F) :
    quadH q0 q1 q2 (l * u) (l * v) = l ^ 2 * quadH q0 q1 q2 u v := by
  unfold quadH; ring

theorem sexticH_smul (σ : ℕ) (c : Fin 6 → F) (l u v : F) :
    sexticH σ c (l * u) (l * v) = l ^ 6 * sexticH σ c u v := by
  unfold sexticH; simp only [quadH_smul]; ring

theorem formEval_partA_of_homRep (c : Fin 6 → F) {x : Option F} {u v : F} (hx : homRep x = (u, v)) :
    formEval 2 (partA c) x = quadH (c 0) (c 1) (c 2) u v := by
  cases x with
  | none => simp only [homRep_none, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp [quadH]
  | some t =>
    simp only [homRep_some, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
    simp [partA, quadH]

theorem formEval_partB_of_homRep (c : Fin 6 → F) {x : Option F} {u v : F} (hx : homRep x = (u, v)) :
    formEval 2 (partB c) x = quadH (c 3) (c 4) (c 5) u v := by
  cases x with
  | none => simp only [homRep_none, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp [quadH]
  | some t =>
    simp only [homRep_some, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
    simp [partB, quadH]

theorem formEval_sextic_of_homRep (σ : ℕ) (c : Fin 6 → F) {x : Option F} {u v : F}
    (hx : homRep x = (u, v)) : formEval 6 (sextic σ c) x = sexticH σ c u v := by
  cases x with
  | none =>
    simp only [homRep_none, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
    rw [formEval_none, coeff_sextic_six]
    simp [sexticH, quadH]
  | some t =>
    simp only [homRep_some, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
    simp [sextic, sexticH, partA, partB, quadH]

theorem formEval_wForm_of_homRep {σ : ℕ} (hσ : 3 ≤ σ) (c : Fin 6 → F) {x : Option F} {u v : F}
    (hx : homRep x = (u, v)) :
    formEval (σ + 2) (wForm σ c) x =
      v ^ σ * quadH (c 0) (c 1) (c 2) u v + u ^ σ * quadH (c 3) (c 4) (c 5) u v := by
  cases x with
  | none =>
    simp only [homRep_none, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
    rw [formEval_none, coeff_wForm_add hσ c 2, coeff_partB_two]
    simp [quadH, show σ ≠ 0 by omega]
  | some t =>
    simp only [homRep_some, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
    simp [wForm_eq, partA, partB, quadH]

theorem homRep_eq (x : Option F) : homRep x = ((homRep x).1, (homRep x).2) := rfl

variable [DecidableEq F]

/-- `partner s c x = [A(x)^s : B(x)^s]`. -/
theorem partner_eq_ofHom {s : ℕ} (hs : s ≠ 0) (c : Fin 6 → F) (x : Option F) :
    partner s c x = ofHom (formEval 2 (partA c) x ^ s) (formEval 2 (partB c) x ^ s) := by
  unfold partner ratR ofHom
  by_cases h : formEval 2 (partB c) x = 0
  · simp [h, zero_pow hs]
  · simp [h, pow_eq_zero_iff hs, div_pow]

omit [DecidableEq F] in
/-- `A` and `B` have no common zero in `PG(1,F)`. -/
theorem not_common_zero {c : Fin 6 → F} (hc : FormsCoprime c) (x : Option F) :
    ¬ (formEval 2 (partA c) x = 0 ∧ formEval 2 (partB c) x = 0) := by
  cases x with
  | none =>
    simp only [formEval_none, coeff_partA_two, coeff_partB_two]
    rintro ⟨h2, h5⟩
    rcases hc.2 with h | h
    exacts [h h2, h h5]
  | some t => exact not_common_root hc.1 t

theorem quadH_not_common_zero {c : Fin 6 → F} (hc : FormsCoprime c) {u v : F}
    (huv : ¬ (u = 0 ∧ v = 0)) :
    ¬ (quadH (c 0) (c 1) (c 2) u v = 0 ∧ quadH (c 3) (c 4) (c 5) u v = 0) := by
  obtain ⟨l, hl, hrep⟩ := homRep_ofHom huv
  rintro ⟨h1, h2⟩
  apply not_common_zero hc (ofHom u v)
  rw [formEval_partA_of_homRep c hrep, formEval_partB_of_homRep c hrep, quadH_smul, quadH_smul, h1, h2,
    mul_zero]
  exact ⟨rfl, rfl⟩

variable [Fintype F] [CharP F 2]

omit [DecidableEq F] [CharP F 2] in
/-- Raising the sextic form to the power `s`. -/
theorem sexticH_pow (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : Fin 6 → F)
    {u v A B : F} (hA : quadH (c 0) (c 1) (c 2) u v = A) (hB : quadH (c 3) (c 4) (c 5) u v = B) :
    sexticH (2 ^ (e + 1)) c u v ^ 2 ^ e =
      u ^ 2 ^ (e + 1) * quadH (c 3) (c 4) (c 5) (A ^ 2 ^ e) (B ^ 2 ^ e) +
        v ^ 2 ^ (e + 1) * quadH (c 0) (c 1) (c 2) (A ^ 2 ^ e) (B ^ 2 ^ e) := by
  obtain ⟨-, φ, hφ⟩ := lem_2_5_field e he hq
  have hφσ : ∀ y : F, y ^ 2 ^ (e + 1) = φ y := fun y => ((hφ y).1).symm
  have hψs : ∀ y : F, y ^ 2 ^ e = φ.symm y := fun y => ((hφ y).2).symm
  have hsq : ∀ y : F, φ.symm y ^ 2 = φ y := fun y => by
    rw [← hψs, ← hφσ, ← pow_mul, pow_succ]
  unfold sexticH
  rw [hA, hB]
  simp only [hψs, hφσ, map_add, map_mul, map_pow, RingEquiv.symm_apply_apply, hsq u, hsq v]
  unfold quadH
  ring

omit [DecidableEq F] [CharP F 2] in
/-- The `σ`-th power of a binary quadratic form. -/
theorem quadH_pow (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (q0 q1 q2 u v : F) :
    quadH (q0 ^ 2 ^ (e + 1)) (q1 ^ 2 ^ (e + 1)) (q2 ^ 2 ^ (e + 1)) (u ^ 2 ^ (e + 1)) (v ^ 2 ^ (e + 1)) =
      quadH q0 q1 q2 u v ^ 2 ^ (e + 1) := by
  obtain ⟨-, φ, hφ⟩ := lem_2_5_field e he hq
  have hφσ : ∀ y : F, y ^ 2 ^ (e + 1) = φ y := fun y => ((hφ y).1).symm
  unfold quadH
  simp only [hφσ, map_add, map_mul, map_pow]

/-- On a zero `[u : v]` of the sextic, `[A(A^s, B^s) : B(A^s, B^s)] = [u^σ : v^σ]`. -/
theorem partner_relation (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c : Fin 6 → F}
    (hc : FormsCoprime c) {u v A B : F} (huv : ¬ (u = 0 ∧ v = 0))
    (hA : quadH (c 0) (c 1) (c 2) u v = A) (hB : quadH (c 3) (c 4) (c 5) u v = B)
    (hG : sexticH (2 ^ (e + 1)) c u v = 0) :
    ∃ μ : F, μ ≠ 0 ∧ quadH (c 0) (c 1) (c 2) (A ^ 2 ^ e) (B ^ 2 ^ e) = μ * u ^ 2 ^ (e + 1) ∧
      quadH (c 3) (c 4) (c 5) (A ^ 2 ^ e) (B ^ 2 ^ e) = μ * v ^ 2 ^ (e + 1) := by
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  have hs0 : 2 ^ e ≠ 0 := by positivity
  have hσ0 : 2 ^ (e + 1) ≠ 0 := by positivity
  have hfr := sexticH_pow e he hq c hA hB
  rw [hG, zero_pow hs0] at hfr
  have hAB : ¬ (A = 0 ∧ B = 0) := by rw [← hA, ← hB]; exact quadH_not_common_zero hc huv
  have hAB' : ¬ (A ^ 2 ^ e = 0 ∧ B ^ 2 ^ e = 0) := fun h =>
    hAB ⟨(pow_eq_zero_iff hs0).1 h.1, (pow_eq_zero_iff hs0).1 h.2⟩
  have huvσ : ¬ (u ^ 2 ^ (e + 1) = 0 ∧ v ^ 2 ^ (e + 1) = 0) := fun h =>
    huv ⟨(pow_eq_zero_iff hσ0).1 h.1, (pow_eq_zero_iff hσ0).1 h.2⟩
  refine exists_smul_of_cross (quadH_not_common_zero hc hAB') huvσ ?_
  linear_combination (-1 : F) * hfr +
    (-(quadH (c 3) (c 4) (c 5) (A ^ 2 ^ e) (B ^ 2 ^ e) * u ^ 2 ^ (e + 1))) * h2'

omit [DecidableEq F] in
/-- The partner of a zero of the sextic is again a zero. -/
theorem sexticH_partner (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c : Fin 6 → F}
    {u v A B μ : F} (hA : quadH (c 0) (c 1) (c 2) u v = A) (hB : quadH (c 3) (c 4) (c 5) u v = B)
    (hU : quadH (c 0) (c 1) (c 2) (A ^ 2 ^ e) (B ^ 2 ^ e) = μ * u ^ 2 ^ (e + 1))
    (hV : quadH (c 3) (c 4) (c 5) (A ^ 2 ^ e) (B ^ 2 ^ e) = μ * v ^ 2 ^ (e + 1)) :
    sexticH (2 ^ (e + 1)) c (A ^ 2 ^ e) (B ^ 2 ^ e) = 0 := by
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  have hqa := quadH_pow e he hq (c 0) (c 1) (c 2) u v
  have hqb := quadH_pow e he hq (c 3) (c 4) (c 5) u v
  rw [hA] at hqa
  rw [hB] at hqb
  have hAs : (A ^ 2 ^ e) ^ 2 = A ^ 2 ^ (e + 1) := by rw [← pow_mul, pow_succ]
  have hBs : (B ^ 2 ^ e) ^ 2 = B ^ 2 ^ (e + 1) := by rw [← pow_mul, pow_succ]
  unfold sexticH
  rw [hU, hV]
  unfold quadH at hqa hqb
  linear_combination (μ ^ 2 * (A ^ 2 ^ e) ^ 2) * hqb + (μ ^ 2 * B ^ 2 ^ (e + 1)) * hAs +
    (μ ^ 2 * (B ^ 2 ^ e) ^ 2) * hqa + (μ ^ 2 * A ^ 2 ^ (e + 1)) * hBs +
    (μ ^ 2 * A ^ 2 ^ (e + 1) * B ^ 2 ^ (e + 1)) * h2'

/-- Lemma 3.1(3). -/
theorem partner_props (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c : Fin 6 → F}
    (hc : FormsCoprime c) (x : Option F) (hx : formEval 6 (sextic (2 ^ (e + 1)) c) x = 0) :
    formEval 6 (sextic (2 ^ (e + 1)) c) (partner (2 ^ e) c x) = 0 ∧
      partner (2 ^ e) c (partner (2 ^ e) c x) = x ∧
      (partner (2 ^ e) c x = x ↔ formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x = 0) := by
  obtain ⟨hpow, -, -⟩ := lem_2_5_field e he hq
  have h2' : (2 : F) = 0 := CharTwo.two_eq_zero
  have hs0 : 2 ^ e ≠ 0 := by positivity
  have hσ3 : 3 ≤ 2 ^ (e + 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ e + 1))
  rcases hrx : homRep x with ⟨u, v⟩
  have huv : ¬ (u = 0 ∧ v = 0) := by have := homRep_ne_zero x; rwa [hrx] at this
  obtain ⟨A, hA⟩ : ∃ A, quadH (c 0) (c 1) (c 2) u v = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, quadH (c 3) (c 4) (c 5) u v = B := ⟨_, rfl⟩
  have hAx : formEval 2 (partA c) x = A := (formEval_partA_of_homRep c hrx).trans hA
  have hBx : formEval 2 (partB c) x = B := (formEval_partB_of_homRep c hrx).trans hB
  have hpx : partner (2 ^ e) c x = ofHom (A ^ 2 ^ e) (B ^ 2 ^ e) := by
    rw [partner_eq_ofHom hs0, hAx, hBx]
  have hAB : ¬ (A = 0 ∧ B = 0) := by rw [← hAx, ← hBx]; exact not_common_zero hc x
  have hAB' : ¬ (A ^ 2 ^ e = 0 ∧ B ^ 2 ^ e = 0) := fun h =>
    hAB ⟨(pow_eq_zero_iff hs0).1 h.1, (pow_eq_zero_iff hs0).1 h.2⟩
  have hG : sexticH (2 ^ (e + 1)) c u v = 0 := (formEval_sextic_of_homRep _ c hrx).symm.trans hx
  obtain ⟨μ, hμ, hU, hV⟩ := partner_relation e he hq hc huv hA hB hG
  obtain ⟨l, hl, hrep⟩ := homRep_ofHom hAB'
  refine ⟨?_, ?_, ?_⟩
  · rw [hpx, formEval_sextic_of_homRep _ c hrep, sexticH_smul, sexticH_partner e he hq hA hB hU hV,
      mul_zero]
  · rw [hpx, partner_eq_ofHom hs0, formEval_partA_of_homRep c hrep, formEval_partB_of_homRep c hrep,
      quadH_smul, quadH_smul, hU, hV]
    have hu : (l ^ 2 * (μ * u ^ 2 ^ (e + 1))) ^ 2 ^ e = (l ^ 2 * μ) ^ 2 ^ e * u := by
      rw [← mul_assoc, mul_pow, (hpow u).1]
    have hv : (l ^ 2 * (μ * v ^ 2 ^ (e + 1))) ^ 2 ^ e = (l ^ 2 * μ) ^ 2 ^ e * v := by
      rw [← mul_assoc, mul_pow, (hpow v).1]
    rw [hu, hv, ofHom_smul (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hl) hμ))]
    have := ofHom_homRep x
    rwa [hrx] at this
  · rw [hpx, ofHom_eq_iff hAB', hrx, formEval_wForm_of_homRep hσ3 c hrx, hA, hB]
    dsimp only
    constructor
    · intro h
      have h' := congrArg (· ^ 2 ^ (e + 1)) h
      simp only [mul_pow, (hpow A).2.1, (hpow B).2.1] at h'
      linear_combination h' + (B * u ^ 2 ^ (e + 1)) * h2'
    · intro h
      have h' : A * v ^ 2 ^ (e + 1) = B * u ^ 2 ^ (e + 1) := by
        linear_combination h + (-(B * u ^ 2 ^ (e + 1))) * h2'
      have h'' := congrArg (· ^ 2 ^ e) h'
      simpa only [mul_pow, (hpow u).1, (hpow v).1] using h''

end Involution

/-! ## Lemma 3.1 and Corollary 3.2 -/

/-- Lemma 3.1, read on the graph `C₁` of `R = A/B` (see `sextic`): (1) `C₁` and `C₂` have no common
component; (2) at a zero of `P` the intersection multiplicity is `min(m, 2)`; (3) `Φ` is an involution
of the rational points of `C₁ ∩ C₂` whose fixed points are the points of `Γ`. -/
theorem lem_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : Fin 6 → F) (hc : FormsCoprime c) :
    sextic (2 ^ (e + 1)) c ≠ 0 ∧
      (∀ x : Option F, formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x = 0 →
        mult 6 (sextic (2 ^ (e + 1)) c) x = min (mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x) 2) ∧
      ∀ x : Option F, formEval 6 (sextic (2 ^ (e + 1)) c) x = 0 →
        formEval 6 (sextic (2 ^ (e + 1)) c) (partner (2 ^ e) c x) = 0 ∧
          partner (2 ^ e) c (partner (2 ^ e) c x) = x ∧
          (partner (2 ^ e) c x = x ↔ formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x = 0) := by
  refine ⟨sextic_ne_zero e hc, fun x hx => ?_, fun x hx => partner_props e he hq hc x hx⟩
  cases x with
  | none => exact mult_sextic_none e he hc hx
  | some t => exact rootMultiplicity_sextic e he hq hc t hx

/-- Corollary 3.2. -/
theorem cor_3_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : Fin 6 → F) (hc : FormsCoprime c) :
    cappedZeros (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ≠ 5 := by
  intro h5
  obtain ⟨hG0, hmult, hinv⟩ := lem_3_1 e he hq c hc
  have hPdeg := natDegree_wForm_le' (2 ^ (e + 1)) c
  have hGdeg := natDegree_sextic_le (2 ^ (e + 1)) c
  set P := wForm (2 ^ (e + 1)) c with hPdef
  set G := sextic (2 ^ (e + 1)) c with hGdef
  -- on the zero set `Z` of `P`, the multiplicities of `G` add up to `5`
  have hZ : ∑ x ∈ univ.filter (fun x => formEval (2 ^ (e + 1) + 2) P x = 0), mult 6 G x = 5 := by
    rw [← h5, cappedZeros,
      ← sum_filter_add_sum_filter_not univ (fun x => formEval (2 ^ (e + 1) + 2) P x = 0)]
    have hout : ∑ x ∈ univ.filter (fun x => ¬ formEval (2 ^ (e + 1) + 2) P x = 0),
        min (mult (2 ^ (e + 1) + 2) P x) 2 = 0 :=
      sum_eq_zero fun x hx => by
        rw [mult_eq_zero_of_formEval_ne_zero hPdeg (mem_filter.1 hx).2]; rfl
    rw [hout, add_zero]
    exact sum_congr rfl fun x hx => hmult x (mem_filter.1 hx).2
  -- a form of degree `6` has `6` zeros counted with multiplicity, not `5`, so `G` has a zero off `Z`
  have htot := sum_mult_le hGdeg
  have hne := sum_mult_ne_pred hG0 hGdeg (by norm_num)
  have hsplit := sum_filter_add_sum_filter_not univ
    (fun x => formEval (2 ^ (e + 1) + 2) P x = 0) (mult 6 G)
  have hcomp : ∑ x ∈ univ.filter (fun x => ¬ formEval (2 ^ (e + 1) + 2) P x = 0), mult 6 G x = 1 := by
    omega
  obtain ⟨p, hpmem, hp⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hcomp]; exact one_ne_zero)
  have hpP : formEval (2 ^ (e + 1) + 2) P p ≠ 0 := (mem_filter.1 hpmem).2
  have hGp : formEval 6 G p = 0 := (formEval_eq_zero_iff_mult_ne_zero hG0 hGdeg p).2 hp
  -- its partner is a second zero of `G` off `Z`
  obtain ⟨hGp', hpp, hfix⟩ := hinv p hGp
  have hne' : partner (2 ^ e) c p ≠ p := fun h => hpP (hfix.1 h)
  have hp'P : formEval (2 ^ (e + 1) + 2) P (partner (2 ^ e) c p) ≠ 0 := by
    intro h
    have := ((hinv _ hGp').2.2).2 h
    rw [hpp] at this
    exact hne' this.symm
  have hp' : mult 6 G (partner (2 ^ e) c p) ≠ 0 :=
    (formEval_eq_zero_iff_mult_ne_zero hG0 hGdeg _).1 hGp'
  have hsub : ({p, partner (2 ^ e) c p} : Finset (Option F)) ⊆
      univ.filter (fun x => ¬ formEval (2 ^ (e + 1) + 2) P x = 0) := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rw [mem_filter]
    rcases hx with rfl | rfl
    exacts [⟨mem_univ _, hpP⟩, ⟨mem_univ _, hp'P⟩]
  have hle := sum_le_sum_of_subset (f := mult 6 G) hsub
  rw [sum_pair hne'.symm] at hle
  omega

end NMDSFourDesigns.Formal
