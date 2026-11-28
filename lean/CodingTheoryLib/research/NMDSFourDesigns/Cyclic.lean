import CodingTheoryLib.research.NMDSFourDesigns.Codes
import CodingTheoryLib.research.NMDSFourDesigns.Sigma

/-!
# Theorem 1.1(3): `C_σ^⊥` is monomially equivalent to a cyclic code

`q = 2^(2e+1)`, `s = 2^e`, `σ = 2s`, and `β` is a primitive `(q+1)`-th root of unity in an extension
`K` of `F`. For `t ∈ F` put `X = t + β`, `Y = t + β⁻¹`; then `X^q = Y`, `Y^q = X`, the norm
`XY = t² + (β + β⁻¹) t + 1` lies in `F`, and `v(t) = (X/Y)^s` is a `(q+1)`-th root of unity; with
`v(∞) = 1` the map `v` is a bijection of `PG(1,F)` onto the `(q+1)`-th roots of unity. With the scalars
`λ(t) = (XY)^(s+1)`, `λ(∞) = 1`, the six values `λ v^j`, `j ∈ {1, σ-1, σ+1, q, q+2-σ, q-σ}`, are the
six forms `X^σ·XY, Y^σ·Y², X^σ·Y², Y^σ·XY, X^σ·X², Y^σ·X²`, which span the same space as the six
monomials of `W_σ` (a tensor product of two bases). This identifies the parity checks of the cyclic
code with those of `C_σ^⊥`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

/-! ### Linear algebra: two bases of a tensor product -/

private theorem three_basis {V K : Type*} [Field K] [AddCommGroup V] [Module K V] (ψ : V →ₗ[K] K)
    (q0 q1 q2 : V) (c u u' : K) (hc : c ≠ 0) (hu : u ≠ u') :
    (ψ q0 = 0 ∧ ψ q1 = 0 ∧ ψ q2 = 0) ↔
      (ψ (q2 + c • q1 + q0) = 0 ∧ ψ (q2 + u • q0) = 0 ∧ ψ (q2 + u' • q0) = 0) := by
  simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · rintro ⟨h0, h1, h2⟩
    simp [h0, h1, h2]
  · rintro ⟨h1, h2, h3⟩
    have h0 : ψ q0 = 0 := by
      have : (u - u') * ψ q0 = 0 := by linear_combination h2 - h3
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hu)
    have hq2 : ψ q2 = 0 := by linear_combination h2 - u * h0
    refine ⟨h0, ?_, hq2⟩
    have : c * ψ q1 = 0 := by linear_combination h1 - hq2 - h0
    exact (mul_eq_zero.1 this).resolve_left hc

private theorem two_basis {V K : Type*} [Field K] [AddCommGroup V] [Module K V] (ψ : V →ₗ[K] K)
    (one top : V) (a a' : K) (ha : a ≠ a') :
    (ψ one = 0 ∧ ψ top = 0) ↔ (ψ (top + a • one) = 0 ∧ ψ (top + a' • one) = 0) := by
  simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · rintro ⟨h0, h1⟩
    simp [h0, h1]
  · rintro ⟨h1, h2⟩
    have h0 : ψ one = 0 := by
      have : (a - a') * ψ one = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ha)
    exact ⟨h0, by linear_combination h1 - a * h0⟩

private theorem tensor_basis {A K : Type*} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (one top q0 q1 q2 : A) (a a' c u u' : K) (ha : a ≠ a') (hc : c ≠ 0) (hu : u ≠ u') :
    (L (one * q0) = 0 ∧ L (one * q1) = 0 ∧ L (one * q2) = 0 ∧
      L (top * q0) = 0 ∧ L (top * q1) = 0 ∧ L (top * q2) = 0) ↔
    (L ((top + a • one) * (q2 + c • q1 + q0)) = 0 ∧ L ((top + a' • one) * (q2 + u • q0)) = 0 ∧
      L ((top + a • one) * (q2 + u • q0)) = 0 ∧ L ((top + a' • one) * (q2 + c • q1 + q0)) = 0 ∧
      L ((top + a • one) * (q2 + u' • q0)) = 0 ∧ L ((top + a' • one) * (q2 + u' • q0)) = 0) := by
  have hl : ∀ f : A, (L (f * q0) = 0 ∧ L (f * q1) = 0 ∧ L (f * q2) = 0) ↔
      (L (f * (q2 + c • q1 + q0)) = 0 ∧ L (f * (q2 + u • q0)) = 0 ∧
        L (f * (q2 + u' • q0)) = 0) :=
    fun f => three_basis (L ∘ₗ LinearMap.mulLeft K f) q0 q1 q2 c u u' hc hu
  have hr : ∀ Q : A, (L (one * Q) = 0 ∧ L (top * Q) = 0) ↔
      (L ((top + a • one) * Q) = 0 ∧ L ((top + a' • one) * Q) = 0) :=
    fun Q => two_basis (L ∘ₗ LinearMap.mulRight K Q) one top a a' ha
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨n1, b1, c1⟩ := (hl one).1 ⟨h1, h2, h3⟩
    obtain ⟨n2, b2, c2⟩ := (hl top).1 ⟨h4, h5, h6⟩
    obtain ⟨x1, x2⟩ := (hr _).1 ⟨n1, n2⟩
    obtain ⟨y1, y2⟩ := (hr _).1 ⟨b1, b2⟩
    obtain ⟨z1, z2⟩ := (hr _).1 ⟨c1, c2⟩
    exact ⟨x1, y2, y1, x2, z1, z2⟩
  · rintro ⟨x1, y2, y1, x2, z1, z2⟩
    obtain ⟨n1, n2⟩ := (hr _).2 ⟨x1, x2⟩
    obtain ⟨b1, b2⟩ := (hr _).2 ⟨y1, y2⟩
    obtain ⟨c1, c2⟩ := (hr _).2 ⟨z1, z2⟩
    obtain ⟨h1, h2, h3⟩ := (hl one).2 ⟨n1, b1, c1⟩
    obtain ⟨h4, h5, h6⟩ := (hl top).2 ⟨n2, b2, c2⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Exponent identities -/

private theorem pow_helper {K : Type*} [Field K] (X Y v R : K) (hY : Y ≠ 0) (k j : ℕ)
    (hv : v * Y ^ k = X ^ k) (h : (X * Y) ^ (k + 1) * X ^ (k * j) = R * Y ^ (k * j)) :
    (X * Y) ^ (k + 1) * v ^ j = R := by
  apply mul_right_cancel₀ (pow_ne_zero (k * j) hY)
  calc (X * Y) ^ (k + 1) * v ^ j * Y ^ (k * j) = (X * Y) ^ (k + 1) * (v * Y ^ k) ^ j := by ring
    _ = R * Y ^ (k * j) := by rw [hv, ← pow_mul, h]

/-- The six values `λ v^j` as forms, with `s = m + 1`, `q = 2s²`, `σ = 2s`. -/
private theorem six_pow {K : Type*} [Field K] (X Y v : K) (hY : Y ≠ 0) (m : ℕ)
    (hv : v * Y ^ (m + 1) = X ^ (m + 1))
    (hXY : X ^ (2 * (m + 1) ^ 2 + 1) = Y ^ (2 * (m + 1) ^ 2 + 1)) :
    (X * Y) ^ (m + 2) * v ^ 1 = X ^ (2 * (m + 1)) * (X * Y) ∧
    (X * Y) ^ (m + 2) * v ^ (2 * m + 1) = Y ^ (2 * (m + 1)) * Y ^ 2 ∧
    (X * Y) ^ (m + 2) * v ^ (2 * m + 3) = X ^ (2 * (m + 1)) * Y ^ 2 ∧
    (X * Y) ^ (m + 2) * v ^ (2 * (m + 1) ^ 2) = Y ^ (2 * (m + 1)) * (X * Y) ∧
    (X * Y) ^ (m + 2) * v ^ (2 * m ^ 2 + 2 * m + 2) = X ^ (2 * (m + 1)) * X ^ 2 ∧
    (X * Y) ^ (m + 2) * v ^ (2 * m ^ 2 + 2 * m) = Y ^ (2 * (m + 1)) * X ^ 2 := by
  set Q := 2 * (m + 1) ^ 2 + 1 with hQ
  refine ⟨pow_helper X Y v _ hY (m + 1) 1 hv (by ring), pow_helper X Y v _ hY (m + 1) _ hv ?_,
    pow_helper X Y v _ hY (m + 1) _ hv ?_, pow_helper X Y v _ hY (m + 1) _ hv ?_,
    pow_helper X Y v _ hY (m + 1) _ hv ?_, pow_helper X Y v _ hY (m + 1) _ hv ?_⟩
  · calc (X * Y) ^ (m + 1 + 1) * X ^ ((m + 1) * (2 * m + 1)) = X ^ Q * Y ^ (m + 2) := by
          rw [hQ]; ring
      _ = Y ^ Q * Y ^ (m + 2) := by rw [hXY]
      _ = _ := by rw [hQ]; ring
  · calc (X * Y) ^ (m + 1 + 1) * X ^ ((m + 1) * (2 * m + 3)) =
          X ^ Q * X ^ (2 * (m + 1)) * Y ^ (m + 2) := by rw [hQ]; ring
      _ = Y ^ Q * X ^ (2 * (m + 1)) * Y ^ (m + 2) := by rw [hXY]
      _ = _ := by rw [hQ]; ring
  · calc (X * Y) ^ (m + 1 + 1) * X ^ ((m + 1) * (2 * (m + 1) ^ 2)) =
          (X ^ Q) ^ (m + 1) * X * Y ^ (m + 2) := by rw [hQ]; ring
      _ = (Y ^ Q) ^ (m + 1) * X * Y ^ (m + 2) := by rw [hXY]
      _ = _ := by rw [hQ]; ring
  · calc (X * Y) ^ (m + 1 + 1) * X ^ ((m + 1) * (2 * m ^ 2 + 2 * m + 2)) =
          (X ^ Q) ^ m * X ^ (2 * m + 4) * Y ^ (m + 2) := by rw [hQ]; ring
      _ = (Y ^ Q) ^ m * X ^ (2 * m + 4) * Y ^ (m + 2) := by rw [hXY]
      _ = _ := by rw [hQ]; ring
  · calc (X * Y) ^ (m + 1 + 1) * X ^ ((m + 1) * (2 * m ^ 2 + 2 * m)) =
          (X ^ Q) ^ m * X ^ 2 * Y ^ (m + 2) := by rw [hQ]; ring
      _ = (Y ^ Q) ^ m * X ^ 2 * Y ^ (m + 2) := by rw [hXY]
      _ = _ := by rw [hQ]; ring

/-! ### The monomial map onto a cyclic code -/

/-- If `v` is an injective map of `PG(1,F)` into the `(q+1)`-th roots of unity and the parity checks
`∑ₓ wₓ λₓ v(x)^j`, `j ∈ J`, cut out the same space as those of `C_σ^⊥` (over `K`), then `C_σ^⊥` is
monomially equivalent to the cyclic code with defining set `J`. -/
theorem monomial_of_iff {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F K] (σ : ℕ) (J : Finset ℕ) (β : K) (hβ : IsPrimitiveRoot β (Fintype.card F + 1))
    (lam : Option F → F) (hlam : ∀ x, lam x ≠ 0) (v : Option F → K)
    (hv1 : ∀ x, v x ^ (Fintype.card F + 1) = 1) (hvinj : Function.Injective v)
    (hJ : ∀ w : Option F → K,
      (∀ j ∈ J, ∑ x, w x * (algebraMap F K (lam x) * v x ^ j) = 0) ↔
        ∀ i, ∑ x, w x * algebraMap F K (column σ x i) = 0) :
    MonomiallyEquivalent (dualCode (evalCode (F := F) σ))
      (cyclicCode (Fintype.card F + 1) β J) := by
  classical
  have hex : ∀ x, ∃ i < Fintype.card F + 1, β ^ i = v x := fun x =>
    hβ.eq_pow_of_pow_eq_one (hv1 x)
  let ι : Option F → Fin (Fintype.card F + 1) := fun x =>
    ⟨(hex x).choose, (hex x).choose_spec.1⟩
  have hι : ∀ x, β ^ (ι x : ℕ) = v x := fun x => (hex x).choose_spec.2
  have hιinj : Function.Injective ι := by
    intro x y hxy
    apply hvinj
    rw [← hι x, ← hι y, hxy]
  have hbij : Function.Bijective ι := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hιinj, by simp⟩
  let π : Option F ≃ Fin (Fintype.card F + 1) := Equiv.ofBijective ι hbij
  have hπ : ∀ x, β ^ (π x : ℕ) = v x := fun x => hι x
  let scal : Fin (Fintype.card F + 1) → Fˣ := fun k => Units.mk0 (lam (π.symm k)) (hlam _)
  have key : ∀ y : Option F → F,
      semilinearMap π scal (RingEquiv.refl F) y ∈ cyclicCode (Fintype.card F + 1) β J ↔
        y ∈ dualCode (evalCode (F := F) σ) := by
    intro y
    rw [mem_dualCode_evalCode_iff]
    have h1 : (∀ i, ∑ x, y x * column σ x i = 0) ↔
        ∀ i, ∑ x, algebraMap F K (y x) * algebraMap F K (column σ x i) = 0 := by
      refine forall_congr' fun i => ?_
      rw [← map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective, map_sum]
      simp only [map_mul]
    rw [h1, ← hJ]
    show (∀ j ∈ J, ∑ k : Fin (Fintype.card F + 1),
      algebraMap F K (semilinearMap π scal (RingEquiv.refl F) y k) * β ^ ((k : ℕ) * j) = 0) ↔ _
    refine forall₂_congr fun j _ => ?_
    rw [← Equiv.sum_comp π]
    refine Eq.congr_left (Finset.sum_congr rfl fun x _ => ?_)
    simp only [semilinearMap, scal, Equiv.symm_apply_apply, RingEquiv.refl_apply, Units.val_mk0,
      map_mul, pow_mul, hπ]
    ring
  refine ⟨π, scal, ?_⟩
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (key y).2 hy
  · intro hz
    have hM : semilinearMap π scal (RingEquiv.refl F) (fun x => (lam x)⁻¹ * z (π x)) = z := by
      funext k
      simp only [semilinearMap, scal, Units.val_mk0, RingEquiv.refl_apply, Equiv.apply_symm_apply]
      rw [mul_inv_cancel_left₀ (hlam _)]
    refine ⟨fun x => (lam x)⁻¹ * z (π x), ?_, hM⟩
    rw [SetLike.mem_coe, ← key, hM]
    exact hz

/-! ### Characteristic two and the field `F` inside `K` -/

/-- `x ↦ x^(2^n)` is injective in characteristic two. -/
private theorem pow_two_pow_inj {K : Type*} [Field K] [CharP K 2] (n : ℕ) {x y : K}
    (h : x ^ 2 ^ n = y ^ 2 ^ n) : x = y := by
  have : (x - y) ^ 2 ^ n = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero n two_ne_zero)).1 this)

/-- An element of `K` fixed by `x ↦ x^q` lies in (the image of) `F`: the `q` elements of `F` are
already all the roots of `X^q - X`. -/
private theorem exists_algebraMap_eq_of_pow_card {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (x : K) (hx : x ^ Fintype.card F = x) : ∃ c : F, algebraMap F K c = x := by
  classical
  by_contra hne
  push_neg at hne
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hroot : ∀ z : K, z ^ Fintype.card F = z → z ∈ (X ^ Fintype.card F - X : K[X]).roots := by
    intro z hz
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K h1)]
    simp [hz]
  have hZ : (insert x (univ.image (algebraMap F K))).val ⊆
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

/-- A function on `PG(1,F)` given by its value at `∞` and its values at the finite points. -/
def optFn {F K : Type*} (inf : K) (g : F → K) : Option F → K := fun x => Option.elim x inf g

/-! ### Theorem 1.1(3) -/

theorem thm_1_1_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) {K : Type*} [Field K] [Algebra F K] (β : K)
    (hβ : IsPrimitiveRoot β (Fintype.card F + 1)) :
    MonomiallyEquivalent (dualCode (evalCode (F := F) (2 ^ (e + 1))))
      (cyclicCode (Fintype.card F + 1) β
        {1, 2 ^ (e + 1) - 1, 2 ^ (e + 1) + 1, Fintype.card F, Fintype.card F + 2 - 2 ^ (e + 1),
          Fintype.card F - 2 ^ (e + 1)}) := by
  classical
  /- arithmetic: `s = m + 1`, `σ = 2s`, `q = 2s²` -/
  obtain ⟨m, hs⟩ : ∃ m, 2 ^ e = m + 1 :=
    ⟨2 ^ e - 1, by have := Nat.one_le_two_pow (n := e); omega⟩
  have hσ : 2 ^ (e + 1) = 2 * (m + 1) := by rw [pow_succ, hs]; ring
  have hqm : Fintype.card F = 2 * (m + 1) ^ 2 := by
    rw [hq, show 2 * e + 1 = e * 2 + 1 by ring, pow_succ, pow_mul, hs]; ring
  have hj2 : 2 ^ (e + 1) - 1 = 2 * m + 1 := by rw [hσ]; exact Nat.sub_eq_of_eq_add (by ring)
  have hj3 : 2 ^ (e + 1) + 1 = 2 * m + 3 := by rw [hσ]; ring
  have hj5 : Fintype.card F + 2 - 2 ^ (e + 1) = 2 * m ^ 2 + 2 * m + 2 := by
    rw [hqm, hσ]; exact Nat.sub_eq_of_eq_add (by ring)
  have hj6 : Fintype.card F - 2 ^ (e + 1) = 2 * m ^ 2 + 2 * m := by
    rw [hqm, hσ]; exact Nat.sub_eq_of_eq_add (by ring)
  /- `K` has characteristic two; Frobenius -/
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hfrob : ∀ x y : K, (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F :=
    fun x y => by rw [hq, add_pow_char_pow]
  have hfrobF : ∀ t : F, algebraMap F K t ^ Fintype.card F = algebraMap F K t := fun t => by
    rw [← map_pow, FiniteField.pow_card]
  /- `β` -/
  have hβ0 : β ≠ 0 := hβ.ne_zero (Nat.succ_ne_zero _)
  have hβq : β ^ Fintype.card F = β⁻¹ := by
    have h := hβ.pow_eq_one
    rw [pow_succ] at h
    exact eq_inv_of_mul_eq_one_left h
  have hβiq : β⁻¹ ^ Fintype.card F = β := by rw [inv_pow, hβq, inv_inv]
  have hβne : β ≠ β⁻¹ := by
    intro h
    have h2 : β ^ 2 = 1 := by
      calc β ^ 2 = β * β⁻¹ := by rw [sq]; nth_rewrite 2 [h]; rfl
        _ = 1 := mul_inv_cancel₀ hβ0
    have := Nat.le_of_dvd two_pos (hβ.dvd_of_pow_eq_one 2 h2)
    have := Fintype.one_lt_card (α := F)
    omega
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : F, algebraMap F K c₀ = β + β⁻¹ :=
    exists_algebraMap_eq_of_pow_card _ (by rw [hfrob, hβq, hβiq, add_comm])
  /- `X = t + β`, `Y = t + β⁻¹` -/
  have hX0 : ∀ t : F, algebraMap F K t + β ≠ 0 := by
    intro t h
    have hb : β = algebraMap F K (-t) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_right h
    apply hβne
    calc β = β ^ Fintype.card F := by rw [hb, hfrobF]
      _ = β⁻¹ := hβq
  have hY0 : ∀ t : F, algebraMap F K t + β⁻¹ ≠ 0 := by
    intro t h
    have hb : β⁻¹ = algebraMap F K (-t) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_right h
    apply hβne
    calc β = β⁻¹ ^ Fintype.card F := hβiq.symm
      _ = β⁻¹ := by rw [hb, hfrobF]
  have hXY : ∀ t : F, (algebraMap F K t + β) ^ (2 * (m + 1) ^ 2 + 1) =
      (algebraMap F K t + β⁻¹) ^ (2 * (m + 1) ^ 2 + 1) := fun t => by
    rw [← hqm, pow_succ, pow_succ, hfrob, hfrob, hfrobF, hβq, hβiq, mul_comm]
  have hN : ∀ t : F, algebraMap F K (t ^ 2 + c₀ * t + 1) =
      (algebraMap F K t + β) * (algebraMap F K t + β⁻¹) := fun t => by
    rw [map_add, map_add, map_mul, map_pow, map_one, hc₀]
    linear_combination (-1 : K) * mul_inv_cancel₀ hβ0
  /- the scalars `λ` and the Cayley map `v = (X/Y)^s` -/
  let lam : Option F → F := optFn 1 (fun t => (t ^ 2 + c₀ * t + 1) ^ (m + 2))
  let v : Option F → K := optFn 1 (fun t =>
    (algebraMap F K t + β) ^ (m + 1) / (algebraMap F K t + β⁻¹) ^ (m + 1))
  have hlam : ∀ x, lam x ≠ 0 := by
    rintro (_ | t)
    · exact one_ne_zero
    · show (t ^ 2 + c₀ * t + 1) ^ (m + 2) ≠ 0
      apply pow_ne_zero
      intro h0
      have := hN t
      rw [h0, map_zero] at this
      exact mul_ne_zero (hX0 t) (hY0 t) this.symm
  have hv1 : ∀ x, v x ^ (Fintype.card F + 1) = 1 := by
    rintro (_ | t)
    · exact one_pow _
    · show ((algebraMap F K t + β) ^ (m + 1) / (algebraMap F K t + β⁻¹) ^ (m + 1)) ^
          (Fintype.card F + 1) = 1
      rw [div_pow, pow_right_comm _ (m + 1) (Fintype.card F + 1),
        pow_right_comm _ (m + 1) (Fintype.card F + 1), hqm, hXY t,
        div_self (pow_ne_zero _ (pow_ne_zero _ (hY0 t)))]
  have hvinj : Function.Injective v := by
    have hs' : ∀ x y : K, x ^ (m + 1) = y ^ (m + 1) → x = y := fun x y h =>
      pow_two_pow_inj e (by rwa [hs])
    rintro (_ | t₁) (_ | t₂) h
    · rfl
    · exfalso
      change (1 : K) = _ / _ at h
      rw [eq_comm, div_eq_one_iff_eq (pow_ne_zero _ (hY0 t₂))] at h
      exact hβne (add_left_cancel (hs' _ _ h))
    · exfalso
      change _ / _ = (1 : K) at h
      rw [div_eq_one_iff_eq (pow_ne_zero _ (hY0 t₁))] at h
      exact hβne (add_left_cancel (hs' _ _ h))
    · change _ / _ = _ / _ at h
      rw [div_eq_div_iff (pow_ne_zero _ (hY0 t₁)) (pow_ne_zero _ (hY0 t₂)), ← mul_pow,
        ← mul_pow] at h
      have h' := hs' _ _ h
      have : (algebraMap F K t₁ - algebraMap F K t₂) * (β⁻¹ - β) = 0 := by
        linear_combination h'
      rcases mul_eq_zero.1 this with h0 | h0
      · exact congrArg some ((algebraMap F K).injective (sub_eq_zero.1 h0))
      · exact absurd (sub_eq_zero.1 h0).symm hβne
  refine monomial_of_iff (2 ^ (e + 1)) _ β hβ lam hlam v hv1 hvinj ?_
  /- the parity checks -/
  intro w
  let L : (Option F → K) →ₗ[K] K :=
    { toFun := fun g => ∑ x, w x * g x
      map_add' := fun f g => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun x _ => by ring }
  have hL : ∀ g, L g = ∑ x, w x * g x := fun g => rfl
  let one : Option F → K := optFn 0 (fun _ => 1)
  let top : Option F → K := optFn 1 (fun t => algebraMap F K t ^ 2 ^ (e + 1))
  let q1 : Option F → K := optFn 0 (fun t => algebraMap F K t)
  let q2 : Option F → K := optFn 1 (fun t => algebraMap F K t ^ 2)
  have ha : β ^ 2 ^ (e + 1) ≠ β⁻¹ ^ 2 ^ (e + 1) := fun h => hβne (pow_two_pow_inj (e + 1) h)
  have hc0 : β + β⁻¹ ≠ 0 := fun h => hβne (by
    have := eq_neg_of_add_eq_zero_left h
    rwa [CharTwo.neg_eq] at this)
  have hb2 : β⁻¹ ^ 2 ≠ β ^ 2 := fun h => hβne (pow_two_pow_inj 1 (by rw [pow_one]; exact h)).symm
  have hT := tensor_basis L one top one q1 q2 (β ^ 2 ^ (e + 1)) (β⁻¹ ^ 2 ^ (e + 1)) (β + β⁻¹)
    (β⁻¹ ^ 2) (β ^ 2) ha hc0 hb2
  /- the monomial side -/
  have hcol : ∀ (i : Fin 6) (g : Option F → K),
      (∀ x, algebraMap F K (column (2 ^ (e + 1)) x i) = g x) →
      ((∑ x, w x * algebraMap F K (column (2 ^ (e + 1)) x i) = 0) ↔ L g = 0) := by
    intro i g hg
    rw [hL]
    simp only [hg]
  have e0 : ∀ x, algebraMap F K (column (2 ^ (e + 1)) x 0) = (one * one) x := by
    rintro (_ | t) <;> simp [column, one, optFn, wExp]
  have e1 : ∀ x, algebraMap F K (column (2 ^ (e + 1)) x 1) = (one * q1) x := by
    rintro (_ | t) <;> simp [column, one, q1, optFn, wExp]
  have e2 : ∀ x, algebraMap F K (column (2 ^ (e + 1)) x 2) = (one * q2) x := by
    rintro (_ | t) <;> simp [column, one, q2, optFn, wExp]
  have e3 : ∀ x, algebraMap F K (column (2 ^ (e + 1)) x 3) = (top * one) x := by
    rintro (_ | t) <;> simp [column, one, top, optFn, wExp]
  have e4 : ∀ x, algebraMap F K (column (2 ^ (e + 1)) x 4) = (top * q1) x := by
    rintro (_ | t)
    · simp [column, top, q1, optFn]
    · show algebraMap F K (t ^ (2 ^ (e + 1) + 1)) = algebraMap F K t ^ 2 ^ (e + 1) * algebraMap F K t
      rw [map_pow, pow_succ]
  have e5 : ∀ x, algebraMap F K (column (2 ^ (e + 1)) x 5) = (top * q2) x := by
    rintro (_ | t)
    · simp [column, top, q2, optFn]
    · show algebraMap F K (t ^ (2 ^ (e + 1) + 2)) =
        algebraMap F K t ^ 2 ^ (e + 1) * algebraMap F K t ^ 2
      rw [map_pow, pow_add]
  have hRHS : (∀ i, ∑ x, w x * algebraMap F K (column (2 ^ (e + 1)) x i) = 0) ↔
      (L (one * one) = 0 ∧ L (one * q1) = 0 ∧ L (one * q2) = 0 ∧
        L (top * one) = 0 ∧ L (top * q1) = 0 ∧ L (top * q2) = 0) := by
    constructor
    · intro h
      exact ⟨(hcol 0 _ e0).1 (h 0), (hcol 1 _ e1).1 (h 1), (hcol 2 _ e2).1 (h 2),
        (hcol 3 _ e3).1 (h 3), (hcol 4 _ e4).1 (h 4), (hcol 5 _ e5).1 (h 5)⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
      fin_cases i
      · exact (hcol 0 _ e0).2 h0
      · exact (hcol 1 _ e1).2 h1
      · exact (hcol 2 _ e2).2 h2
      · exact (hcol 3 _ e3).2 h3
      · exact (hcol 4 _ e4).2 h4
      · exact (hcol 5 _ e5).2 h5
  /- the cyclic side -/
  have hG : ∀ (f Q : Option F → K) (j : ℕ), f none * Q none = 1 →
      (∀ t, algebraMap F K (lam (some t)) * v (some t) ^ j = f (some t) * Q (some t)) →
      ((∑ x, w x * (algebraMap F K (lam x) * v x ^ j) = 0) ↔ L (f * Q) = 0) := by
    intro f Q j h0 h1
    rw [hL]
    refine Eq.congr_left (Finset.sum_congr rfl fun x _ => congrArg (w x * ·) ?_)
    rcases x with _ | t
    · show algebraMap F K 1 * 1 ^ j = f none * Q none
      rw [map_one, one_pow, one_mul, h0]
    · exact h1 t
  have hval : ∀ t : F, algebraMap F K (lam (some t)) =
      ((algebraMap F K t + β) * (algebraMap F K t + β⁻¹)) ^ (m + 2) := fun t => by
    show algebraMap F K ((t ^ 2 + c₀ * t + 1) ^ (m + 2)) = _
    rw [map_pow, hN]
  have hvv : ∀ t : F, v (some t) * (algebraMap F K t + β⁻¹) ^ (m + 1) =
      (algebraMap F K t + β) ^ (m + 1) := fun t =>
    div_mul_cancel₀ _ (pow_ne_zero _ (hY0 t))
  have hA : ∀ t : F, algebraMap F K t ^ 2 ^ (e + 1) + β ^ 2 ^ (e + 1) * 1 =
      (algebraMap F K t + β) ^ (2 * (m + 1)) := fun t => by
    rw [mul_one, ← hσ, add_pow_char_pow]
  have hA' : ∀ t : F, algebraMap F K t ^ 2 ^ (e + 1) + β⁻¹ ^ 2 ^ (e + 1) * 1 =
      (algebraMap F K t + β⁻¹) ^ (2 * (m + 1)) := fun t => by
    rw [mul_one, ← hσ, add_pow_char_pow]
  have hBN : ∀ t : F, algebraMap F K t ^ 2 + (β + β⁻¹) * algebraMap F K t + 1 =
      (algebraMap F K t + β) * (algebraMap F K t + β⁻¹) := fun t => by
    rw [← hN, map_add, map_add, map_mul, map_pow, map_one, hc₀]
  have hBb : ∀ t : F, algebraMap F K t ^ 2 + β⁻¹ ^ 2 * 1 = (algebraMap F K t + β⁻¹) ^ 2 :=
    fun t => by rw [mul_one, CharTwo.add_sq]
  have hBβ : ∀ t : F, algebraMap F K t ^ 2 + β ^ 2 * 1 = (algebraMap F K t + β) ^ 2 :=
    fun t => by rw [mul_one, CharTwo.add_sq]
  have h6 := fun t : F => six_pow _ _ (v (some t)) (hY0 t) m (hvv t) (hXY t)
  rw [hRHS, hT]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine and_congr (hG _ _ _ (by simp [top, one, q1, q2, optFn]) fun t => ?_)
    (and_congr (hG _ _ _ (by simp [top, one, q2, optFn]) fun t => ?_)
    (and_congr (hG _ _ _ (by simp [top, one, q2, optFn]) fun t => ?_)
    (and_congr (hG _ _ _ (by simp [top, one, q1, q2, optFn]) fun t => ?_)
    (and_congr (hG _ _ _ (by simp [top, one, q2, optFn]) fun t => ?_)
      (hG _ _ _ (by simp [top, one, q2, optFn]) fun t => ?_)))))
  · show _ = (algebraMap F K t ^ 2 ^ (e + 1) + β ^ 2 ^ (e + 1) * 1) *
      (algebraMap F K t ^ 2 + (β + β⁻¹) * algebraMap F K t + 1)
    rw [hval, hA, hBN]
    exact (h6 t).1
  · show _ = (algebraMap F K t ^ 2 ^ (e + 1) + β⁻¹ ^ 2 ^ (e + 1) * 1) *
      (algebraMap F K t ^ 2 + β⁻¹ ^ 2 * 1)
    rw [hval, hA', hBb, hj2]
    exact (h6 t).2.1
  · show _ = (algebraMap F K t ^ 2 ^ (e + 1) + β ^ 2 ^ (e + 1) * 1) *
      (algebraMap F K t ^ 2 + β⁻¹ ^ 2 * 1)
    rw [hval, hA, hBb, hj3]
    exact (h6 t).2.2.1
  · show _ = (algebraMap F K t ^ 2 ^ (e + 1) + β⁻¹ ^ 2 ^ (e + 1) * 1) *
      (algebraMap F K t ^ 2 + (β + β⁻¹) * algebraMap F K t + 1)
    rw [hval, hA', hBN, hqm]
    exact (h6 t).2.2.2.1
  · show _ = (algebraMap F K t ^ 2 ^ (e + 1) + β ^ 2 ^ (e + 1) * 1) *
      (algebraMap F K t ^ 2 + β ^ 2 * 1)
    rw [hval, hA, hBβ, hj5]
    exact (h6 t).2.2.2.2.1
  · show _ = (algebraMap F K t ^ 2 ^ (e + 1) + β⁻¹ ^ 2 ^ (e + 1) * 1) *
      (algebraMap F K t ^ 2 + β ^ 2 * 1)
    rw [hval, hA', hBβ, hj6]
    exact (h6 t).2.2.2.2.2

/-! ### Proposition 3.9: `C_{2s}^⊥` for every power `s ≥ 2` of two

With `v = X/Y` instead of `(X/Y)^s` and `λ = (XY)^(s+1)`, the six values `λ v^j`, `j ∈ ±{s-1, s, s+1}`,
are the six forms `X^(2s)·XY, Y^(2s)·Y², X^(2s)·Y², Y^(2s)·XY, X^(2s)·X², Y^(2s)·X²`. For `s = σ/2` this is
the cyclic code `K_{σ/2}` of the introduction, and for `s = 2` the code of Tang and Ding. -/

/-- `(XY)^(m+2) v^j = R` from `v Y = X` and `(XY)^(m+2) X^j = R Y^j`. -/
private theorem pow_helper₁ {K : Type*} [Field K] (X Y v R : K) (hY : Y ≠ 0) (m j : ℕ)
    (hv : v * Y = X) (h : (X * Y) ^ (m + 2) * X ^ j = R * Y ^ j) :
    (X * Y) ^ (m + 2) * v ^ j = R := by
  apply mul_right_cancel₀ (pow_ne_zero j hY)
  calc (X * Y) ^ (m + 2) * v ^ j * Y ^ j = (X * Y) ^ (m + 2) * (v * Y) ^ j := by ring
    _ = R * Y ^ j := by rw [hv, h]

/-- The six values `λ v^j` with `λ = (XY)^(s+1)`, `v = X/Y`, `s = m + 1` and `q + 1 = m + 2 + d`. -/
private theorem six_pow_gen {K : Type*} [Field K] (X Y v : K) (hY : Y ≠ 0) (m d : ℕ)
    (hv : v * Y = X) (hXY : X ^ (m + 2 + d) = Y ^ (m + 2 + d)) :
    (X * Y) ^ (m + 2) * v ^ (m + 1) = X ^ (2 * (m + 1)) * (X * Y) ∧
    (X * Y) ^ (m + 2) * v ^ d = Y ^ (2 * (m + 1)) * Y ^ 2 ∧
    (X * Y) ^ (m + 2) * v ^ m = X ^ (2 * (m + 1)) * Y ^ 2 ∧
    (X * Y) ^ (m + 2) * v ^ (d + 1) = Y ^ (2 * (m + 1)) * (X * Y) ∧
    (X * Y) ^ (m + 2) * v ^ (m + 2) = X ^ (2 * (m + 1)) * X ^ 2 ∧
    (X * Y) ^ (m + 2) * v ^ (d + 2) = Y ^ (2 * (m + 1)) * X ^ 2 := by
  refine ⟨pow_helper₁ X Y v _ hY m _ hv (by ring), pow_helper₁ X Y v _ hY m _ hv ?_,
    pow_helper₁ X Y v _ hY m _ hv (by ring), pow_helper₁ X Y v _ hY m _ hv ?_,
    pow_helper₁ X Y v _ hY m _ hv (by ring), pow_helper₁ X Y v _ hY m _ hv ?_⟩
  · calc (X * Y) ^ (m + 2) * X ^ d = X ^ (m + 2 + d) * Y ^ (m + 2) := by ring
      _ = Y ^ (m + 2 + d) * Y ^ (m + 2) := by rw [hXY]
      _ = _ := by ring
  · calc (X * Y) ^ (m + 2) * X ^ (d + 1) = X ^ (m + 2 + d) * X * Y ^ (m + 2) := by ring
      _ = Y ^ (m + 2 + d) * X * Y ^ (m + 2) := by rw [hXY]
      _ = _ := by ring
  · calc (X * Y) ^ (m + 2) * X ^ (d + 2) = X ^ (m + 2 + d) * X ^ 2 * Y ^ (m + 2) := by ring
      _ = Y ^ (m + 2 + d) * X ^ 2 * Y ^ (m + 2) := by rw [hXY]
      _ = _ := by ring

/-- Proposition 3.9(1): for `s = 2^k` with `k ≥ 1` and `4s ≤ q`, `C_{2s}^⊥` is monomially equivalent to the
cyclic code of length `q + 1` with defining set `±{s-1, s, s+1}`, for any primitive `(q+1)`-th root of unity
`β` in any extension of `F`. -/
theorem prop_3_9_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (k : ℕ) (hk : 1 ≤ k) (hkq : 4 * 2 ^ k ≤ Fintype.card F)
    {K : Type*} [Field K] [Algebra F K] (β : K) (hβ : IsPrimitiveRoot β (Fintype.card F + 1)) :
    MonomiallyEquivalent (dualCode (evalCode (F := F) (2 ^ (k + 1))))
      (cyclicCode (Fintype.card F + 1) β {2 ^ k - 1, 2 ^ k, 2 ^ k + 1, Fintype.card F + 2 - 2 ^ k,
        Fintype.card F + 1 - 2 ^ k, Fintype.card F - 2 ^ k}) := by
  classical
  /- arithmetic: `s = m + 1`, `q + 1 = m + 2 + d` -/
  obtain ⟨m, hs⟩ : ∃ m, 2 ^ k = m + 1 :=
    ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card F + 1 = m + 2 + d := ⟨Fintype.card F - m - 1, by omega⟩
  have hJ : ({2 ^ k - 1, 2 ^ k, 2 ^ k + 1, Fintype.card F + 2 - 2 ^ k, Fintype.card F + 1 - 2 ^ k,
      Fintype.card F - 2 ^ k} : Finset ℕ) = {m + 1, d, m, d + 1, m + 2, d + 2} := by
    rw [hs]
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hJ]
  have hτ : 2 ^ (k + 1) = 2 * (m + 1) := by rw [pow_succ, hs]; ring
  /- `K` has characteristic two; Frobenius -/
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hfrob : ∀ x y : K, (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F :=
    fun x y => by rw [hq, add_pow_char_pow]
  have hfrobF : ∀ t : F, algebraMap F K t ^ Fintype.card F = algebraMap F K t := fun t => by
    rw [← map_pow, FiniteField.pow_card]
  /- `β` -/
  have hβ0 : β ≠ 0 := hβ.ne_zero (Nat.succ_ne_zero _)
  have hβq : β ^ Fintype.card F = β⁻¹ := by
    have h := hβ.pow_eq_one
    rw [pow_succ] at h
    exact eq_inv_of_mul_eq_one_left h
  have hβiq : β⁻¹ ^ Fintype.card F = β := by rw [inv_pow, hβq, inv_inv]
  have hβne : β ≠ β⁻¹ := by
    intro h
    have h2 : β ^ 2 = 1 := by
      calc β ^ 2 = β * β⁻¹ := by rw [sq]; nth_rewrite 2 [h]; rfl
        _ = 1 := mul_inv_cancel₀ hβ0
    have := Nat.le_of_dvd two_pos (hβ.dvd_of_pow_eq_one 2 h2)
    have := Fintype.one_lt_card (α := F)
    omega
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : F, algebraMap F K c₀ = β + β⁻¹ :=
    exists_algebraMap_eq_of_pow_card _ (by rw [hfrob, hβq, hβiq, add_comm])
  /- `X = t + β`, `Y = t + β⁻¹` -/
  have hX0 : ∀ t : F, algebraMap F K t + β ≠ 0 := by
    intro t h
    have hb : β = algebraMap F K (-t) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_right h
    apply hβne
    calc β = β ^ Fintype.card F := by rw [hb, hfrobF]
      _ = β⁻¹ := hβq
  have hY0 : ∀ t : F, algebraMap F K t + β⁻¹ ≠ 0 := by
    intro t h
    have hb : β⁻¹ = algebraMap F K (-t) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_right h
    apply hβne
    calc β = β⁻¹ ^ Fintype.card F := hβiq.symm
      _ = β⁻¹ := by rw [hb, hfrobF]
  have hXY : ∀ t : F, (algebraMap F K t + β) ^ (m + 2 + d) =
      (algebraMap F K t + β⁻¹) ^ (m + 2 + d) := fun t => by
    rw [← hd, pow_succ, pow_succ, hfrob, hfrob, hfrobF, hβq, hβiq, mul_comm]
  have hN : ∀ t : F, algebraMap F K (t ^ 2 + c₀ * t + 1) =
      (algebraMap F K t + β) * (algebraMap F K t + β⁻¹) := fun t => by
    rw [map_add, map_add, map_mul, map_pow, map_one, hc₀]
    linear_combination (-1 : K) * mul_inv_cancel₀ hβ0
  /- the scalars `λ` and the Cayley map `v = X/Y` -/
  let lam : Option F → F := optFn 1 (fun t => (t ^ 2 + c₀ * t + 1) ^ (m + 2))
  let v : Option F → K := optFn 1 (fun t => (algebraMap F K t + β) / (algebraMap F K t + β⁻¹))
  have hlam : ∀ x, lam x ≠ 0 := by
    rintro (_ | t)
    · exact one_ne_zero
    · show (t ^ 2 + c₀ * t + 1) ^ (m + 2) ≠ 0
      apply pow_ne_zero
      intro h0
      have := hN t
      rw [h0, map_zero] at this
      exact mul_ne_zero (hX0 t) (hY0 t) this.symm
  have hv1 : ∀ x, v x ^ (Fintype.card F + 1) = 1 := by
    rintro (_ | t)
    · exact one_pow _
    · show ((algebraMap F K t + β) / (algebraMap F K t + β⁻¹)) ^ (Fintype.card F + 1) = 1
      rw [div_pow, hd, hXY t, div_self (pow_ne_zero _ (hY0 t))]
  have hvinj : Function.Injective v := by
    rintro (_ | t₁) (_ | t₂) h
    · rfl
    · exfalso
      change (1 : K) = _ / _ at h
      rw [eq_comm, div_eq_one_iff_eq (hY0 t₂)] at h
      exact hβne (add_left_cancel h)
    · exfalso
      change _ / _ = (1 : K) at h
      rw [div_eq_one_iff_eq (hY0 t₁)] at h
      exact hβne (add_left_cancel h)
    · change _ / _ = _ / _ at h
      rw [div_eq_div_iff (hY0 t₁) (hY0 t₂)] at h
      have : (algebraMap F K t₁ - algebraMap F K t₂) * (β⁻¹ - β) = 0 := by
        linear_combination h
      rcases mul_eq_zero.1 this with h0 | h0
      · exact congrArg some ((algebraMap F K).injective (sub_eq_zero.1 h0))
      · exact absurd (sub_eq_zero.1 h0).symm hβne
  refine monomial_of_iff (2 ^ (k + 1)) _ β hβ lam hlam v hv1 hvinj ?_
  /- the parity checks -/
  intro w
  let L : (Option F → K) →ₗ[K] K :=
    { toFun := fun g => ∑ x, w x * g x
      map_add' := fun f g => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun x _ => by ring }
  have hL : ∀ g, L g = ∑ x, w x * g x := fun g => rfl
  let one : Option F → K := optFn 0 (fun _ => 1)
  let top : Option F → K := optFn 1 (fun t => algebraMap F K t ^ 2 ^ (k + 1))
  let q1 : Option F → K := optFn 0 (fun t => algebraMap F K t)
  let q2 : Option F → K := optFn 1 (fun t => algebraMap F K t ^ 2)
  have ha : β ^ 2 ^ (k + 1) ≠ β⁻¹ ^ 2 ^ (k + 1) := fun h => hβne (pow_two_pow_inj (k + 1) h)
  have hc0 : β + β⁻¹ ≠ 0 := fun h => hβne (by
    have := eq_neg_of_add_eq_zero_left h
    rwa [CharTwo.neg_eq] at this)
  have hb2 : β⁻¹ ^ 2 ≠ β ^ 2 := fun h => hβne (pow_two_pow_inj 1 (by rw [pow_one]; exact h)).symm
  have hT := tensor_basis L one top one q1 q2 (β ^ 2 ^ (k + 1)) (β⁻¹ ^ 2 ^ (k + 1)) (β + β⁻¹)
    (β⁻¹ ^ 2) (β ^ 2) ha hc0 hb2
  /- the monomial side -/
  have hcol : ∀ (i : Fin 6) (g : Option F → K),
      (∀ x, algebraMap F K (column (2 ^ (k + 1)) x i) = g x) →
      ((∑ x, w x * algebraMap F K (column (2 ^ (k + 1)) x i) = 0) ↔ L g = 0) := by
    intro i g hg
    rw [hL]
    simp only [hg]
  have e0 : ∀ x, algebraMap F K (column (2 ^ (k + 1)) x 0) = (one * one) x := by
    rintro (_ | t) <;> simp [column, one, optFn, wExp]
  have e1 : ∀ x, algebraMap F K (column (2 ^ (k + 1)) x 1) = (one * q1) x := by
    rintro (_ | t) <;> simp [column, one, q1, optFn, wExp]
  have e2 : ∀ x, algebraMap F K (column (2 ^ (k + 1)) x 2) = (one * q2) x := by
    rintro (_ | t) <;> simp [column, one, q2, optFn, wExp]
  have e3 : ∀ x, algebraMap F K (column (2 ^ (k + 1)) x 3) = (top * one) x := by
    rintro (_ | t) <;> simp [column, one, top, optFn, wExp]
  have e4 : ∀ x, algebraMap F K (column (2 ^ (k + 1)) x 4) = (top * q1) x := by
    rintro (_ | t)
    · simp [column, top, q1, optFn]
    · show algebraMap F K (t ^ (2 ^ (k + 1) + 1)) = algebraMap F K t ^ 2 ^ (k + 1) * algebraMap F K t
      rw [map_pow, pow_succ]
  have e5 : ∀ x, algebraMap F K (column (2 ^ (k + 1)) x 5) = (top * q2) x := by
    rintro (_ | t)
    · simp [column, top, q2, optFn]
    · show algebraMap F K (t ^ (2 ^ (k + 1) + 2)) =
        algebraMap F K t ^ 2 ^ (k + 1) * algebraMap F K t ^ 2
      rw [map_pow, pow_add]
  have hRHS : (∀ i, ∑ x, w x * algebraMap F K (column (2 ^ (k + 1)) x i) = 0) ↔
      (L (one * one) = 0 ∧ L (one * q1) = 0 ∧ L (one * q2) = 0 ∧
        L (top * one) = 0 ∧ L (top * q1) = 0 ∧ L (top * q2) = 0) := by
    constructor
    · intro h
      exact ⟨(hcol 0 _ e0).1 (h 0), (hcol 1 _ e1).1 (h 1), (hcol 2 _ e2).1 (h 2),
        (hcol 3 _ e3).1 (h 3), (hcol 4 _ e4).1 (h 4), (hcol 5 _ e5).1 (h 5)⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
      fin_cases i
      · exact (hcol 0 _ e0).2 h0
      · exact (hcol 1 _ e1).2 h1
      · exact (hcol 2 _ e2).2 h2
      · exact (hcol 3 _ e3).2 h3
      · exact (hcol 4 _ e4).2 h4
      · exact (hcol 5 _ e5).2 h5
  /- the cyclic side -/
  have hG : ∀ (f Q : Option F → K) (j : ℕ), f none * Q none = 1 →
      (∀ t, algebraMap F K (lam (some t)) * v (some t) ^ j = f (some t) * Q (some t)) →
      ((∑ x, w x * (algebraMap F K (lam x) * v x ^ j) = 0) ↔ L (f * Q) = 0) := by
    intro f Q j h0 h1
    rw [hL]
    refine Eq.congr_left (Finset.sum_congr rfl fun x _ => congrArg (w x * ·) ?_)
    rcases x with _ | t
    · show algebraMap F K 1 * 1 ^ j = f none * Q none
      rw [map_one, one_pow, one_mul, h0]
    · exact h1 t
  have hval : ∀ t : F, algebraMap F K (lam (some t)) =
      ((algebraMap F K t + β) * (algebraMap F K t + β⁻¹)) ^ (m + 2) := fun t => by
    show algebraMap F K ((t ^ 2 + c₀ * t + 1) ^ (m + 2)) = _
    rw [map_pow, hN]
  have hvv : ∀ t : F, v (some t) * (algebraMap F K t + β⁻¹) = algebraMap F K t + β := fun t =>
    div_mul_cancel₀ _ (hY0 t)
  have hA : ∀ t : F, algebraMap F K t ^ 2 ^ (k + 1) + β ^ 2 ^ (k + 1) * 1 =
      (algebraMap F K t + β) ^ (2 * (m + 1)) := fun t => by
    rw [mul_one, ← hτ, add_pow_char_pow]
  have hA' : ∀ t : F, algebraMap F K t ^ 2 ^ (k + 1) + β⁻¹ ^ 2 ^ (k + 1) * 1 =
      (algebraMap F K t + β⁻¹) ^ (2 * (m + 1)) := fun t => by
    rw [mul_one, ← hτ, add_pow_char_pow]
  have hBN : ∀ t : F, algebraMap F K t ^ 2 + (β + β⁻¹) * algebraMap F K t + 1 =
      (algebraMap F K t + β) * (algebraMap F K t + β⁻¹) := fun t => by
    rw [← hN, map_add, map_add, map_mul, map_pow, map_one, hc₀]
  have hBb : ∀ t : F, algebraMap F K t ^ 2 + β⁻¹ ^ 2 * 1 = (algebraMap F K t + β⁻¹) ^ 2 :=
    fun t => by rw [mul_one, CharTwo.add_sq]
  have hBβ : ∀ t : F, algebraMap F K t ^ 2 + β ^ 2 * 1 = (algebraMap F K t + β) ^ 2 :=
    fun t => by rw [mul_one, CharTwo.add_sq]
  have h6 := fun t : F => six_pow_gen _ _ (v (some t)) (hY0 t) m d (hvv t) (hXY t)
  rw [hRHS, hT]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine and_congr (hG _ _ _ (by simp [top, one, q1, q2, optFn]) fun t => ?_)
    (and_congr (hG _ _ _ (by simp [top, one, q2, optFn]) fun t => ?_)
    (and_congr (hG _ _ _ (by simp [top, one, q2, optFn]) fun t => ?_)
    (and_congr (hG _ _ _ (by simp [top, one, q1, q2, optFn]) fun t => ?_)
    (and_congr (hG _ _ _ (by simp [top, one, q2, optFn]) fun t => ?_)
      (hG _ _ _ (by simp [top, one, q2, optFn]) fun t => ?_)))))
  · show _ = (algebraMap F K t ^ 2 ^ (k + 1) + β ^ 2 ^ (k + 1) * 1) *
      (algebraMap F K t ^ 2 + (β + β⁻¹) * algebraMap F K t + 1)
    rw [hval, hA, hBN]
    exact (h6 t).1
  · show _ = (algebraMap F K t ^ 2 ^ (k + 1) + β⁻¹ ^ 2 ^ (k + 1) * 1) *
      (algebraMap F K t ^ 2 + β⁻¹ ^ 2 * 1)
    rw [hval, hA', hBb]
    exact (h6 t).2.1
  · show _ = (algebraMap F K t ^ 2 ^ (k + 1) + β ^ 2 ^ (k + 1) * 1) *
      (algebraMap F K t ^ 2 + β⁻¹ ^ 2 * 1)
    rw [hval, hA, hBb]
    exact (h6 t).2.2.1
  · show _ = (algebraMap F K t ^ 2 ^ (k + 1) + β⁻¹ ^ 2 ^ (k + 1) * 1) *
      (algebraMap F K t ^ 2 + (β + β⁻¹) * algebraMap F K t + 1)
    rw [hval, hA', hBN]
    exact (h6 t).2.2.2.1
  · show _ = (algebraMap F K t ^ 2 ^ (k + 1) + β ^ 2 ^ (k + 1) * 1) *
      (algebraMap F K t ^ 2 + β ^ 2 * 1)
    rw [hval, hA, hBβ]
    exact (h6 t).2.2.2.2.1
  · show _ = (algebraMap F K t ^ 2 ^ (k + 1) + β⁻¹ ^ 2 ^ (k + 1) * 1) *
      (algebraMap F K t ^ 2 + β ^ 2 * 1)
    rw [hval, hA', hBβ]
    exact (h6 t).2.2.2.2.2

end NMDSFourDesigns.Formal
