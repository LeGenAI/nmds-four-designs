import Mathlib

/-!
# Equation (1): the generator polynomials `G_s`

For `β ≠ 0` in a field of characteristic two, `γ = β + β⁻¹` and a power `s = 2^k` of two,
`G_s = (x² + γ^s x + 1)(x⁴ + γ^{s+1} x³ + (γ^{2s} + γ²) x² + γ^{s+1} x + 1)` is the product of
`(x - β^j)(x - β^{-j})` over `j ∈ {s-1, s, s+1}`. With `D_j = β^j + β^{-j}` this is
`D_s = γ^s`, `D_{s-1} + D_{s+1} = D_s D_1 = γ^{s+1}` and `D_{s-1} D_{s+1} = D_{2s} + D_2 = γ^{2s} + γ²`.
-/

namespace NMDSFourDesigns.Formal

open Polynomial

section GenPoly

variable {K : Type*} [Field K] [CharP K 2]

/-- `(x - u)(x - u⁻¹) = x² + (u + u⁻¹) x + 1` in characteristic two. -/
private theorem pair_factor (u : K) (hu : u ≠ 0) :
    (X - C u) * (X - C u⁻¹) = X ^ 2 + C (u + u⁻¹) * X + 1 := by
  have h2 : (2 : K[X]) = 0 := CharTwo.two_eq_zero
  have h1 : C u * C u⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hu, C_1]
  rw [C_add]
  linear_combination h1 - (C u + C u⁻¹) * X * h2

/-- The product of two quadratics in characteristic two. -/
private theorem quad_mul (a c : K[X]) :
    (X ^ 2 + a * X + 1) * (X ^ 2 + c * X + 1) =
      X ^ 4 + (a + c) * X ^ 3 + a * c * X ^ 2 + (a + c) * X + 1 := by
  have h2 : (2 : K[X]) = 0 := CharTwo.two_eq_zero
  linear_combination X ^ 2 * h2

/-- Equation (1) for any `s ≥ 1` with `γ^s = D_s` and `γ^{2s} = D_{2s}`. -/
private theorem eq_1_core (β : K) (hβ : β ≠ 0) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : β ^ s + (β ^ s)⁻¹ = (β + β⁻¹) ^ s)
    (h2s : β ^ (2 * s) + (β ^ (2 * s))⁻¹ = (β + β⁻¹) ^ (2 * s))
    (h2 : β ^ 2 + (β ^ 2)⁻¹ = (β + β⁻¹) ^ 2) :
    (X ^ 2 + C ((β + β⁻¹) ^ s) * X + 1) *
        (X ^ 4 + C ((β + β⁻¹) ^ (s + 1)) * X ^ 3 +
          C ((β + β⁻¹) ^ (2 * s) + (β + β⁻¹) ^ 2) * X ^ 2 +
          C ((β + β⁻¹) ^ (s + 1)) * X + 1) =
      (X - C (β ^ (s - 1))) * (X - C (β ^ (s - 1))⁻¹) * ((X - C (β ^ s)) *
        (X - C (β ^ s)⁻¹)) * ((X - C (β ^ (s + 1))) * (X - C (β ^ (s + 1))⁻¹)) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hb : ∀ n : ℕ, β ^ n ≠ 0 := fun n => pow_ne_zero n hβ
  rw [pair_factor _ (hb _), pair_factor _ (hb _), pair_factor _ (hb _), Nat.add_sub_cancel]
  /- `D_{s-1} + D_{s+1} = D_s D_1` and `D_{s-1} D_{s+1} = D_{2s} + D_2` -/
  have hsum : β ^ m + (β ^ m)⁻¹ + (β ^ (m + 1 + 1) + (β ^ (m + 1 + 1))⁻¹) =
      (β + β⁻¹) ^ (m + 1 + 1) := by
    rw [pow_succ (β + β⁻¹) (m + 1), ← hs]
    field_simp
    ring
  have hprod : (β ^ m + (β ^ m)⁻¹) * (β ^ (m + 1 + 1) + (β ^ (m + 1 + 1))⁻¹) =
      (β + β⁻¹) ^ (2 * (m + 1)) + (β + β⁻¹) ^ 2 := by
    rw [← h2s, ← h2]
    field_simp
    ring
  rw [show ∀ A B D : K[X], A * B * D = B * (A * D) from fun A B D => by ring, quad_mul,
    ← C_add, hsum, ← C_mul, hprod, hs]

/-- Equation (1): `G_s` is the product of `(x - β^j)(x - β^{-j})` over `j ∈ {s-1, s, s+1}`, `s = 2^k`. -/
theorem eq_1_product (β : K) (hβ : β ≠ 0) (k : ℕ) :
    (X ^ 2 + C ((β + β⁻¹) ^ 2 ^ k) * X + 1) *
        (X ^ 4 + C ((β + β⁻¹) ^ (2 ^ k + 1)) * X ^ 3 +
          C ((β + β⁻¹) ^ (2 * 2 ^ k) + (β + β⁻¹) ^ 2) * X ^ 2 +
          C ((β + β⁻¹) ^ (2 ^ k + 1)) * X + 1) =
      (X - C (β ^ (2 ^ k - 1))) * (X - C (β ^ (2 ^ k - 1))⁻¹) * ((X - C (β ^ 2 ^ k)) *
        (X - C (β ^ 2 ^ k)⁻¹)) * ((X - C (β ^ (2 ^ k + 1))) * (X - C (β ^ (2 ^ k + 1))⁻¹)) := by
  have frob : ∀ n : ℕ, β ^ 2 ^ n + (β ^ 2 ^ n)⁻¹ = (β + β⁻¹) ^ 2 ^ n := fun n => by
    rw [← inv_pow, add_pow_char_pow]
  refine eq_1_core β hβ (2 ^ k) (Nat.one_le_two_pow) (frob k) ?_ ?_
  · rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring]
    exact frob (k + 1)
  · simpa using frob 1

end GenPoly

/-- An element of `K` fixed by `x ↦ x^q` lies in (the image of) `F`. -/
private theorem exists_algebraMap_eq_of_pow_card' {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (x : K) (hx : x ^ Fintype.card F = x) : ∃ c : F, algebraMap F K c = x := by
  classical
  by_contra hne
  push_neg at hne
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hroot : ∀ z : K, z ^ Fintype.card F = z → z ∈ (X ^ Fintype.card F - X : K[X]).roots := by
    intro z hz
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K h1)]
    simp [hz]
  have hZ : (insert x (Finset.univ.image (algebraMap F K))).val ⊆
      (X ^ Fintype.card F - X : K[X]).roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨c, -, rfl⟩
    · exact hroot _ hx
    · exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
  have hcard := card_le_degree_of_subset_roots hZ
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq K h1, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ] at hcard
  · omega
  · simpa using hne

/-- Equation (1) and the sentences after it: for `s = 2^k` with `2 ≤ s ≤ q/4` and a primitive `(q+1)`-th root of
unity `β`, `G_s` is the product of `(x - β^j)(x - β^{-j})` over `j ∈ {s-1, s, s+1}`, its coefficients lie in `F`
(because `γ = β + β⁻¹` does), and it divides `x^{q+1} - 1` (its six roots are distinct `(q+1)`-th roots of unity). -/
theorem eq_1 {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [CharP F 2]
    (k : ℕ) (hk : 1 ≤ k) (hkq : 4 * 2 ^ k ≤ Fintype.card F) (β : K)
    (hβ : IsPrimitiveRoot β (Fintype.card F + 1)) :
    (X ^ 2 + C ((β + β⁻¹) ^ 2 ^ k) * X + 1) *
        (X ^ 4 + C ((β + β⁻¹) ^ (2 ^ k + 1)) * X ^ 3 +
          C ((β + β⁻¹) ^ (2 * 2 ^ k) + (β + β⁻¹) ^ 2) * X ^ 2 +
          C ((β + β⁻¹) ^ (2 ^ k + 1)) * X + 1) =
      (X - C (β ^ (2 ^ k - 1))) * (X - C (β ^ (2 ^ k - 1))⁻¹) * ((X - C (β ^ 2 ^ k)) *
        (X - C (β ^ 2 ^ k)⁻¹)) * ((X - C (β ^ (2 ^ k + 1))) * (X - C (β ^ (2 ^ k + 1))⁻¹)) ∧
      (∃ g : F, algebraMap F K g = β + β⁻¹) ∧
      (X ^ 2 + C ((β + β⁻¹) ^ 2 ^ k) * X + 1) *
        (X ^ 4 + C ((β + β⁻¹) ^ (2 ^ k + 1)) * X ^ 3 +
          C ((β + β⁻¹) ^ (2 * 2 ^ k) + (β + β⁻¹) ^ 2) * X ^ 2 +
          C ((β + β⁻¹) ^ (2 ^ k + 1)) * X + 1) ∣ X ^ (Fintype.card F + 1) - 1 := by
  classical
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  set n := Fintype.card F + 1 with hn
  have hβ0 : β ≠ 0 := hβ.ne_zero (by omega)
  have hprod := eq_1_product β hβ0 k
  refine ⟨hprod, ?_, ?_⟩
  · /- `γ^q = γ` -/
    obtain ⟨h, hh⟩ := FiniteField.card F 2
    have hq : Fintype.card F = 2 ^ (h : ℕ) := hh.2
    have hβq : β ^ Fintype.card F = β⁻¹ := by
      have h1 := hβ.pow_eq_one
      rw [hn, pow_succ] at h1
      exact eq_inv_of_mul_eq_one_left h1
    apply exists_algebraMap_eq_of_pow_card'
    rw [hq, add_pow_char_pow, ← hq, hβq, inv_pow, hβq, inv_inv, add_comm]
  · rw [hprod]
    /- the six roots as powers of `β` with exponents below `q + 1` -/
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 2 := ⟨2 ^ k - 2, by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega⟩
    have hinv : ∀ j, j ≤ n → (β ^ j)⁻¹ = β ^ (n - j) := fun j hj => by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hβ0), ← pow_add, Nat.sub_add_cancel hj,
        hβ.pow_eq_one]
    have hroots : ∀ r ∈ ({β ^ (m + 1), β ^ (n - (m + 1)), β ^ (m + 2), β ^ (n - (m + 2)), β ^ (m + 3),
        β ^ (n - (m + 3))} : Multiset K), r ^ n = 1 := by
      intro r hr
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [← pow_mul, mul_comm, pow_mul, hβ.pow_eq_one, one_pow]
    have hnd : ({β ^ (m + 1), β ^ (n - (m + 1)), β ^ (m + 2), β ^ (n - (m + 2)), β ^ (m + 3),
        β ^ (n - (m + 3))} : Multiset K).Nodup := by
      have hinj : ∀ a b, a < n → b < n → β ^ a = β ^ b → a = b := fun a b ha hb h =>
        hβ.pow_inj ha hb h
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
        Multiset.mem_singleton, Multiset.nodup_singleton, and_true, not_or]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        intro h <;> have := hinj _ _ (by omega) (by omega) h <;> omega
    rw [hm, show m + 2 - 1 = m + 1 by omega, hinv _ (by omega), hinv _ (by omega),
      hinv _ (by omega)]
    have hne : (X ^ n - 1 : K[X]) ≠ 0 := by
      simpa using X_pow_sub_C_ne_zero (show 0 < n by omega) (1 : K)
    have hle := (Multiset.prod_X_sub_C_dvd_iff_le_roots (p := (X ^ n - 1 : K[X])) hne
      ({β ^ (m + 1), β ^ (n - (m + 1)), β ^ (m + 2), β ^ (n - (m + 2)), β ^ (m + 3),
        β ^ (n - (m + 3))} : Multiset K)).2 ?_
    · simpa [Multiset.insert_eq_cons, mul_assoc, show m + 2 + 1 = m + 3 by omega] using hle
    · rw [Multiset.le_iff_subset hnd]
      intro r hr
      rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X,
        eval_one, hroots r hr, sub_self]

end NMDSFourDesigns.Formal
