import CodingTheoryLib.research.NMDSFourDesigns.Defs

/-!
# Proposition 4.1: the blocks of `D_τ` as determinants

* `prop_4_1_1`: six finite points are dependent iff `det[t_i^a]_{a ∈ {0,1,2,τ,τ+1,τ+2}} = 0`;
* `prop_4_1_2`: `{∞, 0, x₁, …, x₄}` is dependent iff `det[x_i^μ]_{μ ∈ {0,1,τ-1,τ}} = 0`;
* `prop_4_1_tau4`: for `τ = 4` these determinants are `V(t) e₃(t)` and `V(x) e₂(x)`
  (`det_vandermonde_minor`, valid over any commutative ring);
* `prop_4_1_3`: the cyclic model, by scaling the rows by `u_i^(s+1)` (resp. `u_i^3`).
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial Matrix

/-- Six points are dependent iff the `6 × 6` matrix whose rows are their columns is singular. -/
theorem dependent_image_iff_det {F : Type*} [Field F] [Fintype F] [DecidableEq F] (τ : ℕ)
    (p : Fin 6 → Option F) (hp : Function.Injective p) :
    Dependent τ (univ.image p) ↔ (Matrix.of fun i j => column τ (p i) j).det = 0 := by
  let e : Fin 6 ≃ (univ.image p : Finset (Option F)) :=
    Equiv.ofBijective (fun i => ⟨p i, mem_image_of_mem p (mem_univ i)⟩)
      ⟨fun a b h => hp (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hy
        exact ⟨i, rfl⟩⟩
  unfold Dependent
  rw [← linearIndependent_equiv e]
  have : ((fun x : (univ.image p : Finset (Option F)) => column τ (x : Option F)) ∘ e) =
      (Matrix.of fun i j => column τ (p i) j).row := rfl
  rw [this, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- Proposition 4.1(1). -/
theorem prop_4_1_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (τ : ℕ) (hτ : 4 ≤ τ)
    (t : Fin 6 → F) (ht : Function.Injective t) :
    Dependent τ (univ.image fun i => some (t i)) ↔ (Matrix.of fun i j => t i ^ wExp τ j).det = 0 :=
  dependent_image_iff_det τ _ ((Option.some_injective F).comp ht)

/-- A generalized Vandermonde minor: deleting the column of `X^k` from the `n × (n+1)` matrix
`[t_i^j]` gives `det(vandermonde t) · e_{n-k}(t)`. Proof: expand `det(vandermonde (X, t))` over
`R[X]` along its first row and compare the coefficients of `X^k` with
`∏ (t_j - X) · det(vandermonde t)`. -/
theorem det_vandermonde_minor {R : Type*} [CommRing R] (n : ℕ) (t : Fin n → R) (k : Fin (n + 1)) :
    (Matrix.of fun i j => t i ^ ((k.succAbove j : Fin (n + 1)) : ℕ)).det =
      (Matrix.vandermonde t).det * (univ.val.map t).esymm (n - k) := by
  set v : Fin (n + 1) → R[X] := Fin.cons X (fun i => C (t i)) with hv
  have h1 : (vandermonde v).det = (∏ j, (C (t j) - X)) * C (vandermonde t).det := by
    rw [det_vandermonde, det_vandermonde, Fin.prod_univ_succ]
    simp only [Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, hv, Fin.cons_zero, Fin.cons_succ, map_prod,
      map_sub]
  have h2 : (vandermonde v).det = ∑ j : Fin (n + 1),
      C ((-1) ^ (j : ℕ) * (Matrix.of fun i l => t i ^ ((j.succAbove l : Fin (n + 1)) : ℕ)).det) *
        X ^ (j : ℕ) := by
    rw [det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (vandermonde v).submatrix Fin.succ j.succAbove =
        (Polynomial.C : R →+* R[X]).mapMatrix
          (Matrix.of fun i l => t i ^ ((j.succAbove l : Fin (n + 1)) : ℕ)) := by
      refine Matrix.ext fun i l => ?_
      simp only [Matrix.submatrix_apply, vandermonde_apply, hv, Fin.cons_succ,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow]
    rw [hsub, ← RingHom.map_det]
    simp only [vandermonde_apply, hv, Fin.cons_zero, map_mul, map_pow, map_neg, map_one]
    ring
  have hprod : (∏ j, (C (t j) - X) : R[X]) =
      C ((-1) ^ n) * ((univ.val.map t).map fun a => X - C a).prod := by
    rw [Multiset.map_map]
    have : ∀ j, (C (t j) - X : R[X]) = -(X - C (t j)) := fun j => (neg_sub _ _).symm
    simp_rw [this]
    rw [Finset.prod_neg, card_univ, Fintype.card_fin, map_pow, map_neg, map_one]
    rfl
  have h3 := congrArg (fun p => p.coeff k) (h1.symm.trans h2)
  simp only at h3
  rw [finset_sum_coeff, hprod, coeff_mul_C, coeff_C_mul, Multiset.prod_X_sub_C_coeff] at h3
  · simp only [coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq, mem_univ, if_true,
      Multiset.card_map, card_val, card_univ, Fintype.card_fin] at h3
    obtain ⟨m, hm⟩ : ∃ m, n = (k : ℕ) + m := ⟨n - k, by have := k.isLt; omega⟩
    have hsign : ((-1 : R) ^ (k : ℕ)) * ((-1) ^ n * (-1) ^ (n - k)) = 1 := by
      rw [show n - (k : ℕ) = m by omega, show ((-1 : R) ^ n) = (-1) ^ ((k : ℕ) + m) by rw [← hm],
        ← pow_add, ← pow_add,
        show (k : ℕ) + ((k : ℕ) + m + m) = 2 * ((k : ℕ) + m) by ring, pow_mul]
      simp
    have hsq : ((-1 : R) ^ (k : ℕ)) * (-1) ^ (k : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-(-1 : R) ^ (k : ℕ)) * h3 +
      ((vandermonde t).det * (Multiset.map t univ.val).esymm (n - k)) * hsign -
      (of fun i j => t i ^ ((k.succAbove j : Fin (n + 1)) : ℕ)).det * hsq
  · simpa using Nat.lt_succ_iff.mp k.isLt

/-- Proposition 4.1, the case `τ = 4`. -/
theorem prop_4_1_tau4 {F : Type*} [Field F] [CharP F 2] (t : Fin 6 → F) (x : Fin 4 → F) :
    (Matrix.of fun i j => t i ^ wExp 4 j).det =
        (Matrix.vandermonde t).det * (univ.val.map t).esymm 3 ∧
      (Matrix.of fun i j => x i ^ (![0, 1, 3, 4] j)).det =
        (Matrix.vandermonde x).det * (univ.val.map x).esymm 2 := by
  constructor
  · have h := det_vandermonde_minor 6 t 3
    have he : ∀ j : Fin 6, wExp 4 j = (((3 : Fin 7).succAbove j : Fin 7) : ℕ) := by decide
    simp only [he]
    exact h
  · have h := det_vandermonde_minor 4 x 2
    have he : ∀ j : Fin 4,
        (![0, 1, 3, 4] : Fin 4 → ℕ) j = (((2 : Fin 5).succAbove j : Fin 5) : ℕ) := by
      decide
    simp only [he]
    exact h

/-- Proposition 4.1(2). -/
theorem prop_4_1_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (τ : ℕ) (hτ : 4 ≤ τ)
    (x : Fin 4 → F) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) :
    Dependent τ (insert none (insert (some 0) (univ.image fun i => some (x i)))) ↔
      (Matrix.of fun i j => x i ^ (![0, 1, τ - 1, τ] j)).det = 0 := by
  set p : Fin 6 → Option F := ![none, some 0, some (x 0), some (x 1), some (x 2), some (x 3)] with hp
  have hpinj : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [hp, hx.eq_iff, hx0, (hx0 _).symm] at h ⊢
  have himg : insert none (insert (some 0) (univ.image fun i => some (x i))) = univ.image p := by
    ext y
    simp [hp, Fin.exists_fin_succ, eq_comm (a := y)]
  obtain ⟨m, rfl⟩ : ∃ m, τ = m + 1 := ⟨τ - 1, by omega⟩
  have hdet : (Matrix.of fun i j => column (m + 1) (p i) j).det =
      -((∏ i, x i) * (Matrix.of fun i j => x i ^ (![0, 1, m + 1 - 1, m + 1] j)).det) := by
    set M := Matrix.of fun i j => column (m + 1) (p i) j with hM
    have hw5 : ∀ j : Fin 5,
        wExp (m + 1) ((5 : Fin 6).succAbove j) = ![0, 1, 2, m + 1, m + 2] j := by
      intro j; fin_cases j <;> rfl
    have hw : ∀ j : Fin 4, wExp (m + 1) ((5 : Fin 6).succAbove ((0 : Fin 5).succAbove j)) =
        ![1, 2, m + 1, m + 2] j := by
      intro j; fin_cases j <;> rfl
    have hpi : ∀ i : Fin 4, p (Fin.succ (Fin.succ i)) = some (x i) := by
      intro i; fin_cases i <;> rfl
    have hp0 : p 0 = none := rfl
    have hp1 : p 1 = some 0 := rfl
    rw [det_succ_row_zero, Finset.sum_eq_single (5 : Fin 6)]
    rotate_left
    · intro j _ hj
      simp [hM, hp0, column, hj]
    · simp
    set M1 := M.submatrix Fin.succ (Fin.succAbove 5) with hM1
    rw [det_succ_row_zero, Finset.sum_eq_single (0 : Fin 5)]
    rotate_left
    · intro j _ hj
      have : wExp (m + 1) ((5 : Fin 6).succAbove j) ≠ 0 := by
        rw [hw5]; fin_cases j <;> simp_all
      simp [hM1, hM, hp1, column, this]
    · simp
    have h2 : M1.submatrix Fin.succ (Fin.succAbove 0) =
        Matrix.of fun i j =>
          x i * (Matrix.of fun i j => x i ^ (![0, 1, m + 1 - 1, m + 1] j)) i j := by
      refine Matrix.ext fun i j => ?_
      simp only [hM1, hM, submatrix_apply, of_apply, hpi, column, hw]
      fin_cases j <;> simp <;> ring
    have hc5 : M 0 5 = 1 := rfl
    have hc0 : M1 0 0 = 1 := by
      show (0 : F) ^ 0 = 1
      exact pow_zero _
    rw [h2, det_mul_column, hc5, hc0, show ((5 : Fin 6) : ℕ) = 5 from rfl,
      show ((0 : Fin 5) : ℕ) = 0 from rfl]
    ring
  rw [himg, dependent_image_iff_det _ p hpinj, hdet, neg_eq_zero, mul_eq_zero,
    or_iff_right (prod_ne_zero_iff.mpr fun i _ => hx0 i)]

/-- Multiplying row `i` by `u_i^r` turns the exponents `a` into the exponents `b ∘ π`. -/
private theorem det_pow_eq_zero_iff_of_shift {K : Type*} [Field K] (u : Fin 6 → K)
    (hu0 : ∀ i, u i ≠ 0)
    (a b : Fin 6 → ℕ) (r : ℕ) (π : Equiv.Perm (Fin 6))
    (h : ∀ i j, u i ^ (a j + r) = u i ^ b (π j)) :
    (Matrix.of fun i j => u i ^ a j).det = 0 ↔ (Matrix.of fun i j => u i ^ b j).det = 0 := by
  have h1 : (Matrix.of fun i j => u i ^ r * (Matrix.of fun i j => u i ^ a j) i j) =
      (Matrix.of fun i j => u i ^ b j).submatrix id π := by
    refine Matrix.ext fun i j => ?_
    simp only [of_apply, submatrix_apply, id, ← h i j, pow_add, mul_comm]
  have h2 := congrArg Matrix.det h1
  rw [det_mul_column, det_permute'] at h2
  have hne : (∏ i, u i ^ r) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have hs : ((Equiv.Perm.sign π : ℤ) : K) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  constructor
  · intro hA
    rw [hA, mul_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hs
  · intro hB
    rw [hB, mul_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hne

/-- The column permutation `(3 4 5 2 1 0)`. -/
private def permRev : Equiv.Perm (Fin 6) where
  toFun := ![3, 4, 5, 2, 1, 0]
  invFun := ![5, 4, 3, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- Proposition 4.1(3). -/
theorem prop_4_1_3 {F K : Type*} [Field F] [Fintype F] [Field K] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (u : Fin 6 → K)
    (hu : ∀ i, u i ^ (Fintype.card F + 1) = 1) :
    ((Matrix.of fun i j => u i ^ (![2 ^ e - 1, 2 ^ e, 2 ^ e + 1, Fintype.card F + 2 - 2 ^ e,
        Fintype.card F + 1 - 2 ^ e, Fintype.card F - 2 ^ e] j)).det = 0 ↔
      (Matrix.of fun i j => u i ^ wExp (2 ^ (e + 1)) j).det = 0) ∧
    ((Matrix.of fun i j => u i ^ (![1, 2, 3, Fintype.card F, Fintype.card F - 1,
        Fintype.card F - 2] j)).det = 0 ↔
      (Matrix.of fun i j => u i ^ wExp 4 j).det = 0) := by
  set q := Fintype.card F with hqdef
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by
    have := hu i
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at this
    exact zero_ne_one this
  have hpow : ∀ i k, u i ^ (q + 1 + k) = u i ^ k := fun i k => by rw [pow_add, hu i, one_mul]
  have hσ : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
  have hs1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hsq : 2 ^ e + 2 ≤ q := by
    rw [hq, show 2 * e + 1 = e + (e + 1) by ring, pow_add]
    have : 4 ≤ 2 ^ (e + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  rw [hσ]
  generalize 2 ^ e = s at hs1 hsq ⊢
  constructor
  · refine det_pow_eq_zero_iff_of_shift u hu0 _ _ (s + 1) permRev fun i j => ?_
    fin_cases j
    · show u i ^ (s - 1 + (s + 1)) = u i ^ (2 * s)
      congr 1; omega
    · show u i ^ (s + (s + 1)) = u i ^ (2 * s + 1)
      congr 1; omega
    · show u i ^ (s + 1 + (s + 1)) = u i ^ (2 * s + 2)
      congr 1; omega
    · show u i ^ (q + 2 - s + (s + 1)) = u i ^ 2
      rw [show q + 2 - s + (s + 1) = q + 1 + 2 by omega, hpow]
    · show u i ^ (q + 1 - s + (s + 1)) = u i ^ 1
      rw [show q + 1 - s + (s + 1) = q + 1 + 1 by omega, hpow]
    · show u i ^ (q - s + (s + 1)) = u i ^ 0
      rw [show q - s + (s + 1) = q + 1 + 0 by omega, hpow]
  · refine det_pow_eq_zero_iff_of_shift u hu0 _ _ 3 permRev fun i j => ?_
    fin_cases j
    · rfl
    · rfl
    · rfl
    · show u i ^ (q + 3) = u i ^ 2
      rw [show q + 3 = q + 1 + 2 by omega, hpow]
    · show u i ^ (q - 1 + 3) = u i ^ 1
      rw [show q - 1 + 3 = q + 1 + 1 by omega, hpow]
    · show u i ^ (q - 2 + 3) = u i ^ 0
      rw [show q - 2 + 3 = q + 1 + 0 by omega, hpow]

end NMDSFourDesigns.Formal
