import CodingTheoryLib.research.NMDSFourDesigns.Induced

/-!
# Lemma 5.2: the exponents of a proper submodule of `M_d`

Lemma 5.2 of `papers/nmds_four_designs/paper.tex`. Let `q = 2^h`, `N = q - 1`, `1 ≤ d ≤ q - 2`, and let
`W ≠ M_d` be a `GL(2,q)`-submodule of `M_d` that contains some `m_{a₀}` with `a₀ ∉ {0, d}`. Then `W` is
spanned by the `m_a` it contains, it contains `m_0` and `m_d`, and the set of these exponents is closed
under `b ⪯ a` and under `a ↦ d - a mod N`.

Proof outline.
* `coef a f = ∑_{u ∈ F^×} u^{N-a} f(v_u)` and `tproj a f = ∑_{γ ∈ F^×} γ^{N-a} diag(γ,1) f`. Since
  `∑_{u ∈ F^×} u^j` is `1` if `N ∣ j` and `0` otherwise (characteristic `2`), `tproj a f` is
  `coef a f • m_a` for `a ∉ {0, d}`, and differs from `coef a f • m_a` only at `v_0` (`a = 0`) or at
  `v_∞` (`a = d`).
* For `t ≠ 0`, `f(v_t) = ∑_{a < N} coef a f t^a` (`inversion`).
* If `W` contains a nonzero multiple of the indicator of one point, it is all of `M_d`
  (`eq_Md_of_single`), since `GL(2,q)` is transitive on `PG(1,q)`.
* With `u = [[1,1],[0,1]]`, `coef b (u m_a) = choose a b`, which is `1` in `F` for `b ⪯ a` (Lucas);
  `[[0,1],[1,0]]` maps `m_a` to `m_{(d - a) mod N}`.
-/

namespace NMDSFourDesigns.Formal

open Finset NMDSFourDesigns
open scoped Matrix

set_option linter.unusedSectionVars false

namespace Weights

open Induced

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Arithmetic -/

lemma dvd_shift_iff {N b m : ℕ} (hb : b < N) (hm : m < N) : N ∣ N - b + m ↔ m = b := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · have : N * (k + 1 + 1) ≥ 2 * N := by nlinarith
      omega
  · rintro rfl
    rw [Nat.sub_add_cancel hb.le]

lemma swap_index {N a d : ℕ} (ha : a < N) (hd : d < N) :
    (d + N - a) % N = if a ≤ d then d - a else d + N - a := by
  split_ifs with h
  · rw [show d + N - a = d - a + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Lucas' theorem for `p = 2`, one direction: `b ⪯ a` implies that `choose a b` is odd. -/
lemma choose_odd_of_digitLE : ∀ a b : ℕ, DigitLE b a → a.choose b % 2 = 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : b = 0 := Nat.le_zero.mp (Nat.le_of_testBit hab)
      subst hb
      simp
    · have h2 : DigitLE (b / 2) (a / 2) := fun i hi => by
        rw [Nat.testBit_div_two] at hi ⊢
        exact hab _ hi
      have ih' := ih (a / 2) (Nat.div_lt_self ha (by norm_num)) (b / 2) h2
      have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a) (k := b) (p := 2)
      have h0 : b % 2 = 1 → a % 2 = 1 := fun h => by
        have := hab 0 (by simp [Nat.testBit_zero, h])
        simpa [Nat.testBit_zero] using this
      have hc : (a % 2).choose (b % 2) = 1 := by
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · rw [hb, Nat.choose_zero_right]
        · rw [hb, h0 hb, Nat.choose_self]
      unfold Nat.ModEq at hl
      rw [hl, hc, one_mul, ih']

lemma choose_cast_of_digitLE [CharP F 2] {a b : ℕ} (h : DigitLE b a) :
    ((a.choose b : ℕ) : F) = 1 := by
  have h1 := choose_odd_of_digitLE a b h
  rw [← Nat.mod_add_div (a.choose b) 2, h1]
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, add_zero]

/-! ### Power sums over `F^×` -/

/-- `∑_{u ∈ F^×} u^j`. -/
def sumU (j : ℕ) : F := ∑ u : Fˣ, (u : F) ^ j

lemma sumU_eq [CharP F 2] (j : ℕ) :
    sumU (F := F) j = if Fintype.card F - 1 ∣ j then 1 else 0 := by
  have h := FiniteField.sum_pow_units F j
  simp only [sumU]
  rw [h]
  split_ifs <;> simp [CharTwo.neg_eq]

lemma sumU_shift [CharP F 2] {b m : ℕ} (hb : b < Fintype.card F - 1) (hm : m < Fintype.card F - 1) :
    sumU (F := F) (Fintype.card F - 1 - b + m) = if m = b then 1 else 0 := by
  rw [sumU_eq]
  exact if_congr (dvd_shift_iff hb hm) rfl rfl

lemma pow_sub_eq_inv_pow {u : F} (hu : u ≠ 0) {a : ℕ} (ha : a ≤ Fintype.card F - 1) :
    u ^ (Fintype.card F - 1 - a) = u⁻¹ ^ a := by
  have h1 : u ^ a * u ^ (Fintype.card F - 1 - a) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' ha, FiniteField.pow_card_sub_one_eq_one u hu]
  rw [inv_pow, eq_inv_of_mul_eq_one_right h1]

lemma inv_pow_sub {u : F} (hu : u ≠ 0) {a : ℕ} (ha : a ≤ Fintype.card F - 1) :
    u⁻¹ ^ (Fintype.card F - 1 - a) = u ^ a := by
  rw [pow_sub_eq_inv_pow (inv_ne_zero hu) ha, inv_inv]

lemma natCast_card_sub_one [CharP F 2] : ((Fintype.card F - 1 : ℕ) : F) = 1 := by
  rw [Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub,
    CharTwo.neg_eq]

lemma geom_aux [CharP F 2] {u t : F} (hu : u ≠ 0) (ht : t ≠ 0) :
    ∑ a ∈ range (Fintype.card F - 1), u ^ (Fintype.card F - 1 - a) * t ^ a =
      if u = t then 1 else 0 := by
  have h1 : ∀ a ∈ range (Fintype.card F - 1),
      u ^ (Fintype.card F - 1 - a) * t ^ a = (u⁻¹ * t) ^ a := by
    intro a ha
    rw [pow_sub_eq_inv_pow hu (mem_range.mp ha).le, mul_pow]
  rw [sum_congr rfl h1]
  split_ifs with hut
  · subst hut
    rw [inv_mul_cancel₀ hu]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact natCast_card_sub_one
  · have hr : u⁻¹ * t ≠ 1 := fun h => hut ((inv_mul_eq_one₀ hu).mp h)
    rw [geom_sum_eq hr, FiniteField.pow_card_sub_one_eq_one _ (mul_ne_zero (inv_ne_zero hu) ht),
      sub_self, zero_div]

/-! ### Some matrices -/

/-- `diag(γ, 1)`. -/
def dg (γ : F) : Matrix (Fin 2) (Fin 2) F := !![γ, 0; 0, 1]

/-- `[[1, μ], [0, 1]]`. -/
def un (μ : F) : Matrix (Fin 2) (Fin 2) F := !![1, μ; 0, 1]

/-- `[[0, 1], [1, 0]]`. -/
def sw : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]

lemma dg_det (γ : F) : (dg γ).det = γ := by simp [dg, Matrix.det_fin_two_of]

lemma un_det (μ : F) : (un μ).det = 1 := by simp [un, Matrix.det_fin_two_of]

lemma sw_det : (sw : Matrix (Fin 2) (Fin 2) F).det = -1 := by simp [sw, Matrix.det_fin_two_of]

lemma dg_some (γ t : F) : dg γ *ᵥ homVec (some t) = homVec (some (γ * t)) := by
  rw [mulVec_two]; funext i; fin_cases i <;> simp [dg, homVec]

lemma dg_none (γ : F) : dg γ *ᵥ homVec none = γ • homVec none := by
  rw [mulVec_two]; funext i; fin_cases i <;> simp [dg, homVec]

lemma un_some (μ t : F) : un μ *ᵥ homVec (some t) = homVec (some (t + μ)) := by
  rw [mulVec_two]; funext i; fin_cases i <;> simp [un, homVec]

lemma sw_some (t : F) : sw *ᵥ homVec (some t) = ![1, t] := by
  rw [mulVec_two]; funext i; fin_cases i <;> simp [sw, homVec]

lemma sw_none : sw *ᵥ homVec (none : Option F) = homVec (some 0) := by
  rw [mulVec_two]; funext i; fin_cases i <;> simp [sw, homVec]

/-! ### The action `f ↦ (v ↦ f (A v))` -/

/-- `f ↦ (v ↦ f (A v))`. -/
def actM (A : Matrix (Fin 2) (Fin 2) F) (f : (Fin 2 → F) → F) : (Fin 2 → F) → F :=
  fun v => f (A *ᵥ v)

lemma actM_Md {d : ℕ} (A : Matrix (Fin 2) (Fin 2) F) {f : (Fin 2 → F) → F} (hf : f ∈ Md d) :
    actM A f ∈ Md d := by
  refine mem_Md.mpr ⟨?_, fun c v hc => ?_⟩
  · simp [actM, (mem_Md.mp hf).1]
  · simp only [actM]
    rw [Matrix.mulVec_smul]
    exact (mem_Md.mp hf).2 _ _ hc

lemma actM_mem {d : ℕ} {W : Submodule F ((Fin 2 → F) → F)} (hW : IsGLSubmodule d W)
    (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) {f : (Fin 2 → F) → F} (hf : f ∈ W) :
    actM A f ∈ W := by
  have h := hW.2 (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)⁻¹ f hf
  have he : glAct (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)⁻¹ f = actM A f := by
    funext v
    simp only [glAct, inv_inv, actM]
    rfl
  rwa [he] at h

/-! ### The monomials `m_a` -/

lemma monoMd_some (d a : ℕ) (t : F) : monoMd d a (homVec (some t)) = t ^ a := by
  simp [monoMd, homVec]

lemma monoMd_none (d a : ℕ) : monoMd (F := F) d a (homVec none) = if a = d then 1 else 0 := by
  simp [monoMd, homVec]

lemma monoMd_mem {d : ℕ} (hd : d ≠ 0) (a : ℕ) : monoMd (F := F) d a ∈ Md d := by
  refine mem_Md.mpr ⟨?_, fun c v hc => ?_⟩
  · simp [monoMd, hd]
  · simp only [monoMd, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : v 1 = 0
    · simp only [h1, mul_zero, ne_eq, not_true_eq_false, if_false]
      split_ifs <;> simp [mul_pow]
    · have h2 : c * v 1 ≠ 0 := mul_ne_zero hc h1
      simp only [ne_eq, h1, h2, not_false_eq_true, if_true, mul_div_mul_left _ _ hc, mul_pow]
      ring

lemma ext_Md {d : ℕ} {f g : (Fin 2 → F) → F} (hf : f ∈ Md d) (hg : g ∈ Md d)
    (h : ∀ P, f (homVec P) = g (homVec P)) : f = g := by
  funext w
  by_cases hw : w = 0
  · rw [hw, (mem_Md.mp hf).1, (mem_Md.mp hg).1]
  · rw [Md_apply hf hw, Md_apply hg hw, h]

/-! ### The coefficients `coef a f` -/

/-- `coef a f = ∑_{u ∈ F^×} u^{N-a} f(v_u)`. -/
def coef (a : ℕ) : ((Fin 2 → F) → F) →ₗ[F] F where
  toFun f := ∑ u : Fˣ, (u : F) ^ (Fintype.card F - 1 - a) * f (homVec (some (u : F)))
  map_add' f g := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun u _ => by ring

lemma coef_apply (a : ℕ) (f : (Fin 2 → F) → F) :
    coef a f = ∑ u : Fˣ, (u : F) ^ (Fintype.card F - 1 - a) * f (homVec (some (u : F))) := rfl

lemma coef_mono [CharP F 2] (d : ℕ) {a b : ℕ} (ha : a < Fintype.card F - 1)
    (hb : b < Fintype.card F - 1) : coef b (monoMd (F := F) d a) = if a = b then 1 else 0 := by
  rw [coef_apply]
  simp only [monoMd_some, ← pow_add]
  exact sumU_shift hb ha

/-- For `t ≠ 0`, `f(v_t) = ∑_{a < N} coef a f t^a`. -/
lemma inversion [CharP F 2] (f : (Fin 2 → F) → F) {t : F} (ht : t ≠ 0) :
    f (homVec (some t)) = ∑ a ∈ range (Fintype.card F - 1), coef a f * t ^ a := by
  simp only [coef_apply, sum_mul]
  rw [sum_comm]
  have h : ∀ u : Fˣ, ∑ a ∈ range (Fintype.card F - 1),
      (u : F) ^ (Fintype.card F - 1 - a) * f (homVec (some (u : F))) * t ^ a =
        f (homVec (some (u : F))) * (if (u : F) = t then 1 else 0) := by
    intro u
    rw [← geom_aux u.ne_zero ht, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [Fintype.sum_congr _ _ h, Fintype.sum_eq_single (Units.mk0 t ht)]
  · simp
  · intro u hu
    have : (u : F) ≠ t := fun h => hu (Units.ext (by simp [h]))
    simp [this]

lemma coef_un_mono [CharP F 2] (d : ℕ) {a b : ℕ} (ha : a < Fintype.card F - 1) (hab : DigitLE b a) :
    coef b (actM (un 1) (monoMd (F := F) d a)) = 1 := by
  have hba : b ≤ a := Nat.le_of_testBit hab
  have hb : b < Fintype.card F - 1 := lt_of_le_of_lt hba ha
  rw [coef_apply]
  simp only [actM, un_some, monoMd_some, add_pow, one_pow, mul_one, mul_sum]
  rw [sum_comm]
  have h : ∀ m ∈ range (a + 1), ∑ u : Fˣ, (u : F) ^ (Fintype.card F - 1 - b) *
      ((u : F) ^ m * (a.choose m : F)) = (a.choose m : F) * (if m = b then 1 else 0) := by
    intro m hm
    rw [← sumU_shift hb (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hm)) ha), sumU, mul_sum]
    exact Fintype.sum_congr _ _ fun u => by rw [pow_add]; ring
  rw [sum_congr rfl h]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range (a + 1)) b, if_pos (mem_range.mpr (Nat.lt_succ_of_le hba)),
    choose_cast_of_digitLE hab]

/-! ### The projections `tproj a f` -/

/-- `tproj a f = ∑_{γ ∈ F^×} γ^{N-a} diag(γ,1) f`. -/
def tproj (a : ℕ) (f : (Fin 2 → F) → F) : (Fin 2 → F) → F :=
  ∑ γ : Fˣ, ((γ : F) ^ (Fintype.card F - 1 - a)) • actM (dg (γ : F)) f

lemma tproj_apply (a : ℕ) (f : (Fin 2 → F) → F) (v : Fin 2 → F) :
    tproj a f v = ∑ γ : Fˣ, (γ : F) ^ (Fintype.card F - 1 - a) * f (dg (γ : F) *ᵥ v) := by
  simp only [tproj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, actM]

lemma tproj_mem {d : ℕ} {W : Submodule F ((Fin 2 → F) → F)} (hW : IsGLSubmodule d W) (a : ℕ)
    {f : (Fin 2 → F) → F} (hf : f ∈ W) : tproj a f ∈ W :=
  Submodule.sum_mem _ fun γ _ =>
    Submodule.smul_mem _ _ (actM_mem hW _ (by rw [dg_det]; exact γ.ne_zero) hf)

lemma tproj_Md {d : ℕ} (a : ℕ) {f : (Fin 2 → F) → F} (hf : f ∈ Md d) : tproj a f ∈ Md d :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (actM_Md _ hf)

lemma tproj_some_zero [CharP F 2] {b : ℕ} (hb : b < Fintype.card F - 1) (f : (Fin 2 → F) → F) :
    tproj b f (homVec (some 0)) = (if 0 = b then 1 else 0) * f (homVec (some 0)) := by
  rw [tproj_apply]
  simp only [dg_some, mul_zero]
  rw [← sum_mul]
  congr 1
  have := sumU_shift (F := F) hb (show 0 < Fintype.card F - 1 by omega)
  rw [add_zero] at this
  exact this

lemma tproj_some {b : ℕ} (hb : b ≤ Fintype.card F - 1) (f : (Fin 2 → F) → F) {t : F} (ht : t ≠ 0) :
    tproj b f (homVec (some t)) = t ^ b * coef b f := by
  rw [tproj_apply, coef_apply, ← inv_pow_sub ht hb, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (Units.mk0 t ht)) _ _ fun γ => ?_
  simp only [dg_some, Equiv.coe_mulRight, Units.val_mul, Units.val_mk0]
  rw [← mul_assoc, ← mul_pow,
    show t⁻¹ * ((γ : F) * t) = γ by rw [mul_comm, mul_assoc, mul_inv_cancel₀ ht, mul_one]]

lemma tproj_none [CharP F 2] {d b : ℕ} (hb : b < Fintype.card F - 1) (hd : d < Fintype.card F - 1)
    {f : (Fin 2 → F) → F} (hf : f ∈ Md d) :
    tproj b f (homVec none) = (if d = b then 1 else 0) * f (homVec none) := by
  rw [tproj_apply]
  have h : ∀ γ : Fˣ, (γ : F) ^ (Fintype.card F - 1 - b) * f (dg (γ : F) *ᵥ homVec none) =
      (γ : F) ^ (Fintype.card F - 1 - b + d) * f (homVec none) := by
    intro γ
    rw [dg_none, (mem_Md.mp hf).2 _ _ γ.ne_zero, pow_add, mul_assoc]
  rw [Fintype.sum_congr _ _ h, ← sum_mul]
  congr 1
  exact sumU_shift hb hd

lemma tproj_eq_smul [CharP F 2] {d b : ℕ} (hd0 : d ≠ 0) (hd : d < Fintype.card F - 1) (hb0 : b ≠ 0)
    (hbd : b ≠ d) (hb : b < Fintype.card F - 1) {g : (Fin 2 → F) → F} (hg : g ∈ Md d) :
    tproj b g = coef b g • monoMd d b := by
  apply ext_Md (tproj_Md b hg) (Submodule.smul_mem _ _ (monoMd_mem hd0 b))
  rintro (_ | t)
  · rw [tproj_none hb hd hg, Pi.smul_apply, smul_eq_mul, monoMd_none, if_neg (Ne.symm hbd),
      if_neg hbd]
    simp
  · by_cases ht : t = 0
    · subst ht
      rw [tproj_some_zero hb, Pi.smul_apply, smul_eq_mul, monoMd_some, if_neg (Ne.symm hb0),
        zero_pow hb0]
      simp
    · rw [tproj_some hb.le g ht, Pi.smul_apply, smul_eq_mul, monoMd_some, mul_comm]

/-! ### Indicators of points -/

/-- If `W` contains a nonzero multiple of the indicator of a point, then `W = M_d`. -/
lemma eq_Md_of_single {d : ℕ} {W : Submodule F ((Fin 2 → F) → F)} (hW : IsGLSubmodule d W)
    {f : (Fin 2 → F) → F} (hf : f ∈ W) (P : Option F) (c : F) (hc : c ≠ 0)
    (hfP : ∀ Q, f (homVec Q) = if Q = P then c else 0) : W = Md d := by
  have key : ∀ Q : Option F, ∃ k ∈ W, ∃ e : F, e ≠ 0 ∧
      ∀ R, k (homVec R) = if R = Q then e else 0 := by
    intro Q
    set g : Matrix.GeneralLinearGroup (Fin 2) F := (toInf Q)⁻¹ * toInf P with hg
    have hgP : lineMap g P = Q := by
      rw [hg, lineMap_mul, lineMap_toInf, lineMap_inv_eq (lineMap_toInf Q)]
    refine ⟨glAct g f, hW.2 g f hf,
      lam (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ
        homVec Q) ^ d * c,
      mul_ne_zero (pow_ne_zero _ (lam_ne_zero (GL_mulVec_ne_zero _ (homVec_ne_zero Q)))) hc,
      fun R => ?_⟩
    have h1 := evalAt_glAct (hW.1 hf) g R
    rw [evalAt_apply, evalAt_apply] at h1
    rw [h1, hfP]
    by_cases hR : R = Q
    · subst hR
      rw [if_pos (lineMap_inv_eq hgP), if_pos rfl]
    · rw [if_neg, if_neg hR, mul_zero]
      intro h2
      apply hR
      calc R = lineMap g (lineMap g⁻¹ R) := (lineMap_self_inv g R).symm
        _ = Q := by rw [h2, hgP]
  choose k hkW e he hk using key
  apply le_antisymm hW.1
  intro x hx
  have hx' : x = ∑ Q, (x (homVec Q) / e Q) • k Q := by
    apply ext_Md hx (Submodule.sum_mem _ fun Q _ => Submodule.smul_mem _ _ (hW.1 (hkW Q)))
    intro R
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hk]
    rw [Finset.sum_eq_single R]
    · rw [if_pos rfl, div_mul_cancel₀ _ (he R)]
    · intro Q _ hQ
      rw [if_neg (Ne.symm hQ), mul_zero]
    · intro h
      exact absurd (mem_univ R) h
  rw [hx']
  exact Submodule.sum_mem _ fun Q _ => Submodule.smul_mem _ _ (hkW Q)

/-! ### The steps of the proof -/

variable {d : ℕ} {W : Submodule F ((Fin 2 → F) → F)}

lemma mono_zero_mem [CharP F 2] (hW : IsGLSubmodule d W) (hd0 : d ≠ 0)
    (hd : d < Fintype.card F - 1) {a : ℕ} (ha : a < Fintype.card F - 1) (hm : monoMd d a ∈ W) :
    monoMd (F := F) d 0 ∈ W := by
  set g := actM (un 1) (monoMd (F := F) d a) with hgdef
  have hgW : g ∈ W := actM_mem hW _ (by rw [un_det]; exact one_ne_zero) hm
  have hgM : g ∈ Md d := actM_Md _ (monoMd_mem hd0 a)
  have hN : 0 < Fintype.card F - 1 := by omega
  have h : tproj 0 g = monoMd d 0 := by
    apply ext_Md (tproj_Md 0 hgM) (monoMd_mem hd0 0)
    rintro (_ | t)
    · rw [tproj_none hN hd hgM, monoMd_none, if_neg hd0, if_neg (Ne.symm hd0), zero_mul]
    · by_cases ht : t = 0
      · subst ht
        rw [tproj_some_zero hN, if_pos rfl, one_mul, monoMd_some, pow_zero, hgdef]
        simp [actM, un_some, monoMd_some]
      · rw [tproj_some (Nat.zero_le _) g ht, coef_un_mono d ha (fun i hi => by simp at hi),
          monoMd_some]
        simp
  rw [← h]
  exact tproj_mem hW 0 hgW

lemma mono_swap_mem (hW : IsGLSubmodule d W) (hd0 : d ≠ 0) (hd : d < Fintype.card F - 1) {a : ℕ}
    (ha : a < Fintype.card F - 1) (hm : monoMd d a ∈ W) :
    monoMd (F := F) d ((d + (Fintype.card F - 1) - a) % (Fintype.card F - 1)) ∈ W := by
  set a' := (d + (Fintype.card F - 1) - a) % (Fintype.card F - 1) with ha'def
  have ha' := swap_index ha hd
  rw [← ha'def] at ha'
  have h0 : a' = 0 ↔ a = d := by split_ifs at ha' <;> omega
  have hdd : a' = d ↔ a = 0 := by split_ifs at ha' <;> omega
  have hs : a' + a = d ∨ a' + a = d + (Fintype.card F - 1) := by split_ifs at ha' <;> omega
  have hsw : actM sw (monoMd (F := F) d a) = monoMd d a' := by
    apply ext_Md (actM_Md _ (monoMd_mem hd0 a)) (monoMd_mem hd0 _)
    rintro (_ | t)
    · simp only [actM, sw_none, monoMd_some, monoMd_none]
      by_cases ha0 : a = 0
      · rw [ha0, pow_zero, if_pos (hdd.mpr ha0)]
      · rw [zero_pow ha0, if_neg (fun h => ha0 (hdd.mp h))]
    · simp only [actM, sw_some, monoMd_some]
      by_cases ht : t = 0
      · subst ht
        by_cases had : a = d
        · simp [monoMd, had, h0.mpr had]
        · have : a' ≠ 0 := fun h => had (h0.mp h)
          simp [monoMd, had, zero_pow this]
      · have hpow : t ^ a' * t ^ a = t ^ d := by
          rcases hs with hs | hs
          · rw [← pow_add, hs]
          · rw [← pow_add, hs, pow_add, FiniteField.pow_card_sub_one_eq_one t ht, mul_one]
        simp only [monoMd, Matrix.cons_val_one, Matrix.cons_val_zero, ne_eq, ht, not_false_eq_true,
          if_true]
        rw [← hpow, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
  rw [← hsw]
  exact actM_mem hW _ (by rw [sw_det]; exact neg_ne_zero.mpr one_ne_zero) hm

lemma mono_d_mem [CharP F 2] (hW : IsGLSubmodule d W) (hd0 : d ≠ 0) (hd : d < Fintype.card F - 1)
    (h0 : monoMd (F := F) d 0 ∈ W) : monoMd (F := F) d d ∈ W := by
  have := mono_swap_mem hW hd0 hd (show 0 < Fintype.card F - 1 by omega) h0
  rwa [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hd] at this

lemma mono_digit_mem [CharP F 2] (hW : IsGLSubmodule d W) (hd0 : d ≠ 0)
    (hd : d < Fintype.card F - 1) {a : ℕ} (ha : a < Fintype.card F - 1) (hm : monoMd d a ∈ W)
    {b : ℕ} (hab : DigitLE b a) : monoMd (F := F) d b ∈ W := by
  have hba : b ≤ a := Nat.le_of_testBit hab
  have hb : b < Fintype.card F - 1 := by omega
  by_cases hb0 : b = 0
  · rw [hb0]
    exact mono_zero_mem hW hd0 hd ha hm
  by_cases hbd : b = d
  · rw [hbd]
    exact mono_d_mem hW hd0 hd (mono_zero_mem hW hd0 hd ha hm)
  set g := actM (un 1) (monoMd (F := F) d a)
  have hgW : g ∈ W := actM_mem hW _ (by rw [un_det]; exact one_ne_zero) hm
  have hgM : g ∈ Md d := actM_Md _ (monoMd_mem hd0 a)
  have h := tproj_eq_smul hd0 hd hb0 hbd hb hgM
  rw [coef_un_mono d ha hab, one_smul] at h
  rw [← h]
  exact tproj_mem hW b hgW

lemma coef_eq_zero_of_not_mem [CharP F 2] (hW : IsGLSubmodule d W) (hd0 : d ≠ 0)
    (hd : d < Fintype.card F - 1) {f : (Fin 2 → F) → F} (hf : f ∈ W) {a : ℕ}
    (ha : a < Fintype.card F - 1) (ha0 : a ≠ 0) (had : a ≠ d) (hm : monoMd (F := F) d a ∉ W) :
    coef a f = 0 := by
  by_contra hc
  apply hm
  have h := tproj_eq_smul hd0 hd ha0 had ha (hW.1 hf)
  have : monoMd d a = (coef a f)⁻¹ • tproj a f := by
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (tproj_mem hW a hf)

lemma val_zero_eq_coef [CharP F 2] (hW : IsGLSubmodule d W) (hWne : W ≠ Md d) (hd0 : d ≠ 0)
    (hd : d < Fintype.card F - 1) (h0 : monoMd (F := F) d 0 ∈ W) {f : (Fin 2 → F) → F}
    (hf : f ∈ W) : f (homVec (some 0)) = coef 0 f := by
  by_contra hne
  apply hWne
  have hN : 0 < Fintype.card F - 1 := by omega
  refine eq_Md_of_single hW
    (Submodule.sub_mem _ (tproj_mem hW 0 hf) (Submodule.smul_mem _ (coef 0 f) h0)) (some 0)
    (f (homVec (some 0)) - coef 0 f) (sub_ne_zero.mpr hne) ?_
  rintro (_ | t)
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tproj_none hN hd (hW.1 hf), monoMd_none, if_neg hd0, if_neg (Ne.symm hd0)]
    simp
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, monoMd_some, pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht
      rw [tproj_some_zero hN, if_pos rfl, one_mul, if_pos rfl]
    · rw [tproj_some (Nat.zero_le _) f ht, pow_zero, one_mul, sub_self,
        if_neg (by simpa using ht)]

lemma val_inf_eq_coef [CharP F 2] (hW : IsGLSubmodule d W) (hWne : W ≠ Md d) (hd0 : d ≠ 0)
    (hd : d < Fintype.card F - 1) (hmd : monoMd (F := F) d d ∈ W) {f : (Fin 2 → F) → F}
    (hf : f ∈ W) : f (homVec none) = coef d f := by
  by_contra hne
  apply hWne
  refine eq_Md_of_single hW
    (Submodule.sub_mem _ (tproj_mem hW d hf) (Submodule.smul_mem _ (coef d f) hmd)) none
    (f (homVec none) - coef d f) (sub_ne_zero.mpr hne) ?_
  rintro (_ | t)
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tproj_none hd hd (hW.1 hf), monoMd_none]
    simp
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, monoMd_some]
    by_cases ht : t = 0
    · subst ht
      rw [tproj_some_zero hd, if_neg (Ne.symm hd0), zero_mul, zero_pow hd0]
      simp
    · rw [tproj_some hd.le f ht, mul_comm, sub_self]
      simp

lemma mem_span_mono [CharP F 2] (hW : IsGLSubmodule d W) (hWne : W ≠ Md d) (hd0 : d ≠ 0)
    (hd : d < Fintype.card F - 1) (h0 : monoMd (F := F) d 0 ∈ W) (hmd : monoMd (F := F) d d ∈ W)
    (S : Finset ℕ) (hS : ∀ a, a ∈ S ↔ a < Fintype.card F - 1 ∧ monoMd (F := F) d a ∈ W)
    {f : (Fin 2 → F) → F} (hf : f ∈ W) :
    f ∈ Submodule.span F ((fun a => monoMd (F := F) d a) '' ↑S) := by
  have hN : 0 < Fintype.card F - 1 := by omega
  have hSsub : S ⊆ range (Fintype.card F - 1) := fun a ha => mem_range.mpr ((hS a).mp ha).1
  have hcoef : ∀ a ∈ range (Fintype.card F - 1), a ∉ S → coef a f = 0 := by
    intro a ha haS
    have ha' := mem_range.mp ha
    have hmW : monoMd (F := F) d a ∉ W := fun h => haS ((hS a).mpr ⟨ha', h⟩)
    refine coef_eq_zero_of_not_mem hW hd0 hd hf ha' ?_ ?_ hmW
    · rintro rfl
      exact hmW h0
    · rintro rfl
      exact hmW hmd
  have hsum : ∀ v, (∑ a ∈ S, coef a f • monoMd (F := F) d a) v =
      ∑ a ∈ range (Fintype.card F - 1), coef a f * monoMd d a v := by
    intro v
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact sum_subset hSsub fun a ha haS => by rw [hcoef a ha haS, zero_mul]
  have heq : f = ∑ a ∈ S, coef a f • monoMd d a := by
    apply ext_Md (hW.1 hf)
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (monoMd_mem hd0 a))
    rintro (_ | t)
    · rw [hsum]
      simp only [monoMd_none, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' (range (Fintype.card F - 1)) d, if_pos (mem_range.mpr hd)]
      exact val_inf_eq_coef hW hWne hd0 hd hmd hf
    · rw [hsum]
      simp only [monoMd_some]
      by_cases ht : t = 0
      · subst ht
        rw [sum_eq_single 0 (fun b _ hb => by rw [zero_pow hb, mul_zero])
          (fun h => absurd (mem_range.mpr hN) h), pow_zero, mul_one]
        exact val_zero_eq_coef hW hWne hd0 hd h0 hf
      · exact inversion f ht
  rw [heq]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

end

end Weights

open Weights Induced

set_option linter.unusedVariables false in
open scoped Classical in
/-- **Lemma 5.2.** Let `W ≠ M_d` be a `GL(2,q)`-submodule of `M_d` (`q = 2^h`, `1 ≤ d ≤ q - 2`) that
contains some `m_{a₀}` with `a₀ ∉ {0, d}`. Then `W` is spanned by the `m_a` (`a ≤ q - 2`) it contains; it
contains `m_0` and `m_d`; and the set of these exponents is closed under `b ⪯ a` and under
`a ↦ (d - a) mod (q - 1)`. (The hypothesis `5 ≤ h` is not needed.) -/
theorem lem_5_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 2 ^ h - 2)
    (W : Submodule F ((Fin 2 → F) → F)) (hW : IsGLSubmodule d W) (hWne : W ≠ Md d) (a₀ : ℕ)
    (ha₀ : a₀ ≤ 2 ^ h - 2) (ha₀0 : a₀ ≠ 0) (ha₀d : a₀ ≠ d) (hm : monoMd (F := F) d a₀ ∈ W) :
    W = Submodule.span F ((fun a => monoMd (F := F) d a) ''
        ↑((range (2 ^ h - 1)).filter fun a => monoMd (F := F) d a ∈ W)) ∧
      monoMd (F := F) d 0 ∈ W ∧ monoMd (F := F) d d ∈ W ∧
      (∀ a ≤ 2 ^ h - 2, monoMd (F := F) d a ∈ W → ∀ b, DigitLE b a → monoMd (F := F) d b ∈ W) ∧
      ∀ a ≤ 2 ^ h - 2, monoMd (F := F) d a ∈ W →
        monoMd (F := F) d ((d + (2 ^ h - 1) - a) % (2 ^ h - 1)) ∈ W := by
  rw [← hq] at hd ha₀ ⊢
  have hd0 : d ≠ 0 := by omega
  have hdN : d < Fintype.card F - 1 := by omega
  have ha₀N : a₀ < Fintype.card F - 1 := by omega
  have h0 := mono_zero_mem hW hd0 hdN ha₀N hm
  have hmd := mono_d_mem hW hd0 hdN h0
  refine ⟨?_, h0, hmd, ?_, ?_⟩
  · apply le_antisymm
    · intro f hf
      exact mem_span_mono hW hWne hd0 hdN h0 hmd _ (fun a => by simp [mem_filter, mem_range]) hf
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      exact (mem_filter.mp ha).2
  · intro a ha hma b hb
    exact mono_digit_mem hW hd0 hdN (by omega) hma hb
  · intro a ha hma
    exact mono_swap_mem hW hd0 hdN (by omega) hma

set_option linter.unusedVariables false in
/-- If a `GL(2,q)`-submodule of `M_d` (`1 ≤ d ≤ q - 2`) contains no `m_a` with `a ∉ {0, d}`, it has
dimension at most 4. -/
theorem finrank_le_four_of_no_mono {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (h : ℕ) (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 2 ^ h - 2)
    (W : Submodule F ((Fin 2 → F) → F)) (hW : IsGLSubmodule d W)
    (hno : ∀ a ≤ 2 ^ h - 2, a ≠ 0 → a ≠ d → monoMd (F := F) d a ∉ W) :
    Module.finrank F W ≤ 4 := by
  rw [← hq] at hd hno
  have hd0 : d ≠ 0 := by omega
  have hdN : d < Fintype.card F - 1 := by omega
  have hN : 0 < Fintype.card F - 1 := by omega
  let v : Fin 4 → (Option F → F) := ![evalAt (monoMd (F := F) d 0), evalAt (monoMd (F := F) d d),
    Pi.single (some 0) 1, Pi.single none 1]
  have hrange : LinearMap.range (evalAt.domRestrict W) ≤ Submodule.span F (Set.range v) := by
    rintro _ ⟨⟨f, hf⟩, rfl⟩
    have hc : ∀ a < Fintype.card F - 1, a ≠ 0 → a ≠ d → coef a f = 0 := fun a ha ha0 had =>
      coef_eq_zero_of_not_mem hW hd0 hdN hf ha ha0 had (hno a (by omega) ha0 had)
    have key : evalAt f = coef 0 f • v 0 + coef d f • v 1 +
        (f (homVec (some 0)) - coef 0 f) • v 2 + (f (homVec none) - coef d f) • v 3 := by
      funext P
      rcases P with _ | t
      · simp [v, evalAt_apply, monoMd_none, Ne.symm hd0]
      · by_cases ht : t = 0
        · subst ht
          simp [v, evalAt_apply, monoMd_some, zero_pow hd0]
        · rw [evalAt_apply, inversion f ht,
            sum_eq_add 0 d (Ne.symm hd0) (fun c hc' hcd => by
              rw [hc c (mem_range.mp hc') hcd.1 hcd.2, zero_mul])
              (fun h' => absurd (mem_range.mpr hN) h') (fun h' => absurd (mem_range.mpr hdN) h')]
          simp [v, evalAt_apply, monoMd_some, ht]
    simp only [LinearMap.domRestrict_apply]
    rw [key]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hinj : Function.Injective (evalAt.domRestrict W) := by
    intro x y hxy
    exact Subtype.ext (ext_Md (hW.1 x.2) (hW.1 y.2) fun P => congrFun hxy P)
  rw [← LinearMap.finrank_range_of_inj hinj]
  calc Module.finrank F (LinearMap.range (evalAt.domRestrict W))
      ≤ Module.finrank F (Submodule.span F (Set.range v)) := Submodule.finrank_mono hrange
    _ ≤ Fintype.card (Fin 4) := finrank_range_le_card v
    _ = 4 := Fintype.card_fin 4

set_option linter.unusedVariables false in
/-- The `m_a`, `a ≤ q - 2`, are linearly independent (`1 ≤ d ≤ q - 2`). -/
theorem finrank_span_monoMd {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ)
    (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 2 ^ h - 2)
    (S : Finset ℕ) (hS : S ⊆ range (2 ^ h - 1)) :
    Module.finrank F (Submodule.span F ((fun a => monoMd (F := F) d a) '' ↑S)) = S.card := by
  rw [← hq] at hS
  have hli : LinearIndepOn F (fun a => monoMd (F := F) d a) (S : Set ℕ) := by
    rw [linearIndepOn_finset_iff]
    intro g hg i hi
    have hiN := mem_range.mp (hS hi)
    have := congrArg (coef i) hg
    rw [map_sum, map_zero] at this
    simp only [map_smul, smul_eq_mul] at this
    rw [sum_eq_single i, coef_mono d hiN hiN, if_pos rfl, mul_one] at this
    · exact this
    · intro b hb hbi
      rw [coef_mono d (mem_range.mp (hS hb)) hiN, if_neg hbi, mul_zero]
    · intro h'
      exact absurd hi h'
  rw [Set.image_eq_range, finrank_span_eq_card hli]
  simp

end NMDSFourDesigns.Formal
