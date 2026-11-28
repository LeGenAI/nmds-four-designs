import CodingTheoryLib.research.NMDSFourDesigns.Pencil
import CodingTheoryLib.research.NMDSFourDesigns.Invariance

/-!
# Theorem 4.5(1) for `τ = σ`: the unpaired points of `{∞, 0, 1, c}`

`q = 2^(2e+1)`, `e ≥ 2`, `σ = 2^(e+1)`, characteristic `2`. For `c ≠ 0, 1` and `T = {∞, 0, 1, c}`, the
points `u ∉ T` lying in no block of `D_σ` through `T` are `1 + c`, `c/(1+c)`, `1/c`, `c²` and
`√c = c^(q/2)`.

* `fss_unpaired_of_perm`: an element of `PΓL(2,q)` mapping `T` into itself maps unpaired points to
  unpaired points (`dependent_image`).
* `fss_one_add_unpaired`: `1 + c` is unpaired. With `a₂ = c + c^σ`, `b₀ = c + c²`, the member
  `Q = (a₂ + b₀) t + a₂ t² + b₀ t^σ` of `W_σ` vanishes on `T ∪ {1 + c}` and is tangent at `∞`
  (its top two coefficients vanish), so `1 + c ∈ U_a` (Proposition 3.5, `Pencil.isUnp_iff`).
* `g₁(t) = c/t` and `g₃(t) = (t + c)/(t + 1)` lie in `PGL(2,q)` and fix `T`, so the orbit
  `{1 + c, c/(1 + c), 1/c, c²}` is unpaired; it has four points because `c² + c + 1 ≠ 0`
  (`3 ∤ q - 1`). By Proposition 3.5 there is exactly one further unpaired point; the involution `g₁`
  fixes it, so it is `y` with `y² = c`, that is `c^(q/2)`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

set_option linter.unusedSectionVars false

section FiveSetsSigma

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-! ## Transport of unpaired points -/

/-- An element of `PΓL(2,q)` mapping `T` into itself maps unpaired points of `T` to unpaired points. -/
private theorem fss_unpaired_of_perm {τ j : ℕ} (hj : 2 ≤ j) (hτ : τ = 2 ^ j)
    {π : Equiv.Perm (Option F)} (hπ : π ∈ PGammaL F) {T : Finset (Option F)}
    (hT : ∀ x ∈ T, π x ∈ T) {u : Option F}
    (hu : u ∉ T ∧ ∀ B ∈ dependentSixSets τ, T ⊆ B → u ∉ B) :
    π u ∉ T ∧ ∀ B ∈ dependentSixSets τ, T ⊆ B → π u ∉ B := by
  have himg : T.image π = T :=
    eq_of_subset_of_card_le (image_subset_iff.2 hT) (card_image_of_injective _ π.injective).ge
  refine ⟨fun h => ?_, fun B hB hTB huB => ?_⟩
  · rw [← himg] at h
    obtain ⟨t, ht, hteq⟩ := mem_image.1 h
    exact hu.1 (π.injective hteq ▸ ht)
  · have hB' : B.image (π⁻¹ : Equiv.Perm (Option F)) ∈ dependentSixSets τ := by
      rw [mem_dependentSixSets] at hB ⊢
      exact ⟨by rw [card_image_of_injective _ (π⁻¹).injective, hB.1],
        dependent_image τ j hj hτ π⁻¹ (inv_mem hπ) B hB.2⟩
    exact hu.2 _ hB' (fun t ht => mem_image.2 ⟨π t, hTB (hT t ht), by simp⟩)
      (mem_image.2 ⟨π u, huB, by simp⟩)

/-! ## Arithmetic in `F_q`, `q = 2^(2e+1)` -/

/-- `c³ = 1` forces `c = 1`, since `3 ∤ q - 1`. -/
private theorem fss_eq_one_of_pow_three (e : ℕ) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c : F}
    (h3 : c ^ 3 = 1) : c = 1 := by
  have h4 : 4 ^ e % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hc4 : c ^ 4 ^ e = c := by
    rw [← Nat.div_add_mod (4 ^ e) 3, h4, pow_add, pow_mul, h3, one_pow, one_mul, pow_one]
  have hsq : c ^ 2 = c := by
    have := pow_card_of_card (2 * e + 1) hq c
    rwa [show 2 ^ (2 * e + 1) = 4 ^ e * 2 by rw [pow_succ, pow_mul]; norm_num, pow_mul,
      hc4] at this
  linear_combination (-(c + 1)) * hsq + h3

private theorem fss_sq_add_add_one_ne_zero (e : ℕ) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c : F}
    (hc1 : c ≠ 1) : c ^ 2 + c + 1 ≠ 0 := fun h =>
  hc1 (fss_eq_one_of_pow_three e hq (by linear_combination (c - 1) * h))

/-- Squaring is injective in characteristic `2`. -/
private theorem fss_eq_of_sq_eq {y z : F} (h : y ^ 2 = z ^ 2) : y = z := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hsq : (y - z) ^ 2 = 0 := by linear_combination h + (z ^ 2 - y * z) * h2
  exact sub_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 hsq)

private theorem fss_card_four {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ({none, some 0, some 1, some c} : Finset (Option F)).card = 4 := by
  rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp [hc0.symm]),
    card_pair (by simp [hc1.symm])]

/-! ## The point `1 + c` -/

/-- The member `Q = (a₂ + b₀) t + a₂ t² + b₀ t^σ` of `W_σ`, `a₂ = c + c^σ`, `b₀ = c + c²`. -/
private def fssVec (σ : ℕ) (c : F) : Fin 6 → F :=
  ![0, (c + c ^ σ) + (c + c ^ 2), c + c ^ σ, c + c ^ 2, 0, 0]

private theorem fss_sum_some (σ : ℕ) (c t : F) :
    ∑ i, fssVec σ c i * column σ (some t) i =
      ((c + c ^ σ) + (c + c ^ 2)) * t + (c + c ^ σ) * t ^ 2 + t ^ σ * (c + c ^ 2) := by
  rw [sum_column_some]
  simp only [fssVec, Matrix.cons_val]
  ring

private theorem fss_one_add_unpaired (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    some (1 + c) ∉ ({none, some 0, some 1, some c} : Finset (Option F)) ∧
      ∀ B ∈ dependentSixSets (2 ^ (e + 1)),
        ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B → some (1 + c) ∉ B := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h1c : 1 + c ≠ 0 := fun h => hc1 (by linear_combination h - h2)
  set T : Finset (Option F) := {none, some 0, some 1, some c} with hTdef
  have hT4 : T.card = 4 := fss_card_four hc0 hc1
  have huT : some (1 + c) ∉ T := by
    simp only [hTdef, mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or,
      not_or]
    refine ⟨h1c, fun h => hc0 (by linear_combination h), fun h => ?_⟩
    exact one_ne_zero (by linear_combination h : (1 : F) = 0)
  obtain ⟨hfin, -, -, hdep⟩ := prop_3_4 e he hq
  obtain ⟨hfin2, hfin1⟩ := hfin T hT4
  obtain ⟨p, q, B⟩ := Pencil.exists_setup e hT4 hfin2 hfin1
  have hv0 : fssVec (2 ^ (e + 1)) c ≠ 0 := by
    intro h
    have h3 : c + c ^ 2 = 0 := congrFun h 3
    have : c * (1 + c) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 this with h' | h'
    exacts [hc0 h', h1c h']
  have hmem : fssVec (2 ^ (e + 1)) c ∈ vanishing (2 ^ (e + 1)) (insert (some (1 + c)) T) := by
    rw [mem_vanishing_iff]
    intro x hx
    simp only [hTdef, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [fss_sum_some, add_pow_char_pow (1 : F) c 2 (e + 1), one_pow]
      generalize c ^ 2 ^ (e + 1) = s
      linear_combination (2 * c + 3 * c ^ 2 + c ^ 3 + s + 2 * s * c + s * c ^ 2) * h2
    · rw [sum_column_none]
      rfl
    · rw [fss_sum_some, zero_pow (by positivity)]
      ring
    · rw [fss_sum_some]
      simp only [one_pow]
      linear_combination ((c + c ^ 2 ^ (e + 1)) + (c + c ^ 2)) * h2
    · rw [fss_sum_some]
      generalize c ^ 2 ^ (e + 1) = s
      linear_combination (c ^ 2 + c ^ 3 + s * c + s * c ^ 2) * h2
  have hmult : 2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) (fssVec (2 ^ (e + 1)) c)) none :=
    (Pencil.two_le_mult_iff e he hv0 (hmem none (by simp [hTdef]))).2 rfl
  exact (Pencil.isUnp_iff he hq B hdep _).2
    (Or.inl ⟨huT, _, hmem, hv0, none, by simp [hTdef], hmult⟩)

/-! ## The Klein four-group fixing `T` -/

/-- `g₁(t) = c/t`. -/
private def fssG1 (c : Fˣ) : Equiv.Perm (Option F) := scalePerm c * invPerm

private theorem fssG1_mem (c : Fˣ) : fssG1 c ∈ PGammaL F :=
  PGL2_le_PGammaL (mul_mem (scalePerm_mem_PGL2 c) invPerm_mem_PGL2)

private theorem fssG1_none (c : Fˣ) : fssG1 c (none : Option F) = some 0 := by
  simp [fssG1]

private theorem fssG1_zero (c : Fˣ) : fssG1 c (some (0 : F)) = none := by
  simp [fssG1]

private theorem fssG1_some (c : Fˣ) {t : F} (ht : t ≠ 0) :
    fssG1 c (some t) = some ((c : F) * t⁻¹) := by
  simp [fssG1, invPerm_some_of_ne ht]

private theorem fssG1_fssG1 (c : Fˣ) (x : Option F) : fssG1 c (fssG1 c x) = x := by
  rcases x with _ | t
  · rw [fssG1_none, fssG1_zero]
  · by_cases ht : t = 0
    · subst ht
      rw [fssG1_zero, fssG1_none]
    · rw [fssG1_some c ht, fssG1_some c (mul_ne_zero c.ne_zero (inv_ne_zero ht)), mul_inv, inv_inv,
        ← mul_assoc, mul_inv_cancel₀ c.ne_zero, one_mul]

/-- `g₃(t) = (t + c)/(t + 1) = 1 + (1 + c)/(t + 1)`, for `a = 1 + c`. -/
private def fssG3 (a : Fˣ) : Equiv.Perm (Option F) :=
  transPerm 1 * scalePerm a * invPerm * transPerm 1

private theorem fssG3_mem (a : Fˣ) : fssG3 a ∈ PGammaL F :=
  PGL2_le_PGammaL (mul_mem (mul_mem (mul_mem (transPerm_mem_PGL2 1) (scalePerm_mem_PGL2 a))
    invPerm_mem_PGL2) (transPerm_mem_PGL2 1))

private theorem fssG3_none (a : Fˣ) : fssG3 a (none : Option F) = some 1 := by
  simp [fssG3]

private theorem fssG3_one (a : Fˣ) : fssG3 a (some (1 : F)) = none := by
  simp [fssG3, CharTwo.add_self_eq_zero]

private theorem fssG3_some (a : Fˣ) {t : F} (ht : t + 1 ≠ 0) :
    fssG3 a (some t) = some ((a : F) * (t + 1)⁻¹ + 1) := by
  simp [fssG3, invPerm_some_of_ne ht]

end FiveSetsSigma

/-! ## The theorem -/

theorem unpaired_sigma {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : F) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (univ.filter fun u => u ∉ ({none, some 0, some 1, some c} : Finset (Option F)) ∧
        ∀ B ∈ dependentSixSets (2 ^ (e + 1)), ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B → u ∉ B) =
      {some (1 + c), some (c / (1 + c)), some c⁻¹, some (c ^ 2), some (c ^ (Fintype.card F / 2))} := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h1c : 1 + c ≠ 0 := fun h => hc1 (by linear_combination h - h2)
  have h3 := fss_sq_add_add_one_ne_zero e hq hc1
  have hA' := fss_one_add_unpaired e he hq hc0 hc1
  set T : Finset (Option F) := {none, some 0, some 1, some c} with hTdef
  have hT4 : T.card = 4 := fss_card_four hc0 hc1
  set U := univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B
    with hUdef
  have hmemU : ∀ u, u ∈ U ↔ u ∉ T ∧ ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B := by
    intro u
    simp only [hUdef, mem_filter, mem_univ, true_and]
  have hU5 : U.card = 5 := by
    convert (prop_3_5 e he hq T hT4).2.2.2.2
  -- the Klein four-group
  let c' : Fˣ := Units.mk0 c hc0
  let a' : Fˣ := Units.mk0 (1 + c) h1c
  have hT1 : ∀ x ∈ T, fssG1 c' x ∈ T := by
    intro x hx
    simp only [hTdef, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · simp [fssG1_none]
    · simp [fssG1_zero]
    · rw [fssG1_some _ one_ne_zero]
      simp [c']
    · rw [fssG1_some _ hc0]
      simp [c', hc0]
  have hT3 : ∀ x ∈ T, fssG3 a' x ∈ T := by
    intro x hx
    simp only [hTdef, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · simp [fssG3_none]
    · rw [fssG3_some _ (by simp), show ((a' : F) * (0 + 1)⁻¹ + 1) = c by
        simp only [a', Units.val_mk0, zero_add, inv_one, mul_one]
        linear_combination h2]
      simp
    · simp [fssG3_one]
    · rw [fssG3_some _ (by rwa [add_comm]), show ((a' : F) * (c + 1)⁻¹ + 1) = 0 by
        simp only [a', Units.val_mk0]
        rw [add_comm c 1, mul_inv_cancel₀ h1c]
        linear_combination h2]
      simp
  have hU1 : ∀ u ∈ U, fssG1 c' u ∈ U := fun u hu =>
    (hmemU _).2 (fss_unpaired_of_perm (j := e + 1) (by omega) rfl (fssG1_mem c') hT1
      ((hmemU u).1 hu))
  have hU3 : ∀ u ∈ U, fssG3 a' u ∈ U := fun u hu =>
    (hmemU _).2 (fss_unpaired_of_perm (j := e + 1) (by omega) rfl (fssG3_mem a') hT3
      ((hmemU u).1 hu))
  -- the orbit of `1 + c`
  have e1 : fssG1 c' (some (1 + c)) = some (c / (1 + c)) := by
    rw [fssG1_some _ h1c, div_eq_mul_inv]
    rfl
  have e3 : fssG3 a' (some (1 + c)) = some c⁻¹ := by
    have hc : (1 + c + 1 : F) = c := by linear_combination h2
    rw [fssG3_some _ (by rwa [hc]), hc]
    congr 1
    simp only [a', Units.val_mk0]
    rw [add_mul, one_mul, mul_inv_cancel₀ hc0]
    linear_combination h2
  have e2 : fssG1 c' (some c⁻¹) = some (c ^ 2) := by
    rw [fssG1_some _ (inv_ne_zero hc0), inv_inv, sq]
    rfl
  have hA : some (1 + c) ∈ U := (hmemU _).2 hA'
  have hB : some (c / (1 + c)) ∈ U := e1 ▸ hU1 _ hA
  have hC : some c⁻¹ ∈ U := e3 ▸ hU3 _ hA
  have hD : some (c ^ 2) ∈ U := e2 ▸ hU1 _ hC
  set O : Finset (Option F) := {some (1 + c), some (c / (1 + c)), some c⁻¹, some (c ^ 2)}
    with hOdef
  have hO4 : O.card = 4 := by
    rw [hOdef, card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · intro h
      apply h3
      have h' : c⁻¹ = c ^ 2 := Option.some.inj h
      exact absurd (fss_eq_one_of_pow_three e hq (by rw [pow_succ, ← h', inv_mul_cancel₀ hc0]))
        hc1
    · simp only [mem_insert, mem_singleton, Option.some.injEq, not_or]
      refine ⟨fun h => h3 ?_, fun h => h3 ?_⟩
      · rw [div_eq_iff h1c] at h
        have hk : c * c = 1 + c := by
          calc c * c = c * (c⁻¹ * (1 + c)) := by rw [← h]
            _ = 1 + c := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
        linear_combination hk + (1 + c) * h2
      · rw [div_eq_iff h1c] at h
        have hk : c * (c * (1 + c) - 1) = 0 := by linear_combination (-1 : F) * h
        rcases mul_eq_zero.1 hk with hk | hk
        · exact absurd hk hc0
        · linear_combination hk + h2
    · simp only [mem_insert, mem_singleton, Option.some.injEq, not_or]
      refine ⟨fun h => h3 ?_, fun h => h3 ?_, fun h => h3 ?_⟩
      · rw [eq_div_iff h1c] at h
        linear_combination h
      · have hk : c * (1 + c) = 1 := by rw [h, mul_inv_cancel₀ hc0]
        linear_combination hk + h2
      · linear_combination -h + (1 + c) * h2
  have hOU : O ⊆ U := by
    intro u hu
    simp only [hOdef, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [hA, hB, hC, hD]
  -- the fifth unpaired point
  have hcard1 : (U \ O).card = 1 := by
    rw [card_sdiff_of_subset hOU, hU5, hO4]
  obtain ⟨x, hx⟩ := card_eq_one.1 hcard1
  have hxUO : x ∈ U ∧ x ∉ O := mem_sdiff.1 (hx ▸ mem_singleton_self x)
  have hOg : ∀ y, fssG1 c' y ∈ O → y ∈ O := by
    intro y hy
    have hinv := fssG1_fssG1 c' y
    simp only [hOdef, mem_insert, mem_singleton] at hy ⊢
    rcases hy with h | h | h | h
    · rw [h, e1] at hinv
      exact Or.inr (Or.inl hinv.symm)
    · rw [← e1] at h
      exact Or.inl ((fssG1 c').injective h)
    · rw [h, e2] at hinv
      exact Or.inr (Or.inr (Or.inr hinv.symm))
    · rw [← e2] at h
      exact Or.inr (Or.inr (Or.inl ((fssG1 c').injective h)))
  have hgx : fssG1 c' x = x := by
    have hmem : fssG1 c' x ∈ U \ O := mem_sdiff.2 ⟨hU1 x hxUO.1, fun h => hxUO.2 (hOg x h)⟩
    rw [hx] at hmem
    exact mem_singleton.1 hmem
  have hxT := ((hmemU x).1 hxUO.1).1
  obtain ⟨y, rfl⟩ : ∃ y, x = some y := by
    rcases x with _ | y
    · exact absurd (by simp [hTdef]) hxT
    · exact ⟨y, rfl⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hxT (by simp [hTdef])
  rw [fssG1_some _ hy0, Option.some.injEq] at hgx
  have hcy : c = y * y := (mul_inv_eq_iff_eq_mul₀ hy0).1 hgx
  have hq2 : Fintype.card F / 2 = 2 ^ (2 * e) := by
    rw [hq, pow_succ, Nat.mul_div_cancel _ two_pos]
  have hyc : y = c ^ (Fintype.card F / 2) := by
    apply fss_eq_of_sq_eq
    rw [hq2, Pencil.sqrt_sq e hq, hcy, sq]
  ext u
  constructor
  · intro hu
    by_cases huO : u ∈ O
    · simp only [hOdef, mem_insert, mem_singleton] at huO
      simp only [mem_insert, mem_singleton]
      tauto
    · have hu' : u ∈ U \ O := mem_sdiff.2 ⟨hu, huO⟩
      rw [hx, mem_singleton] at hu'
      subst hu'
      rw [hyc]
      simp
  · intro hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hC
    · exact hD
    · rw [← hyc]
      exact hxUO.1

end NMDSFourDesigns.Formal
