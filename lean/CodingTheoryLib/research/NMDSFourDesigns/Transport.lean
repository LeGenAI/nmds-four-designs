import CodingTheoryLib.research.NMDSFourDesigns.Sigma

/-!
# Lemma 2.8: derivatives of `W_τ` and the action of `PΓL(2,q)`

* `lem_2_8_1`: in characteristic `2`, `P' = a₁ + b₁ t^σ` and `P'' = 0` for `P ∈ W_σ`.
* Elementary permutations of `PG(1,F) = Option F`: `transPerm b` (`t ↦ t + b`), `scalePerm a`
  (`t ↦ a t`), `invPerm` (`t ↦ 1/t`, swapping `0` and `∞`) and `fieldPerm φ` (`t ↦ φ t`), their
  membership in `PGL2` / `PGammaL`, and the fact that they generate (`PGL2_le_of_elementary`,
  `PGammaL_le_of_elementary`); transitivity lemmas (`exists_PGL2_to_none`, ...).
* A generic transport layer for forms of degree `d` (`f.natDegree ≤ d`): translation
  `f.comp (X + C b)`, scaling `f.comp (C a * X)`, inversion `reflect d f` and coefficient maps
  `f.map φ`, with the transport of `formEval d`, `mult d` and `zeroSet d`.
* The `W_τ` layer: the transformed polynomial is again `wForm τ c'` for an explicit `c'`
  (`wForm_transVec`, `wForm_scaleVec`, `wForm_revVec`, `wForm_map`).
* `transportGroup d form`: the permutations moving zeros and multiplicities of a linear family of
  forms by a linear change of coefficients; it contains `PGL2 F` for `wForm τ`.
* `lem_2_8_2_ab`: parts (a), (b) of Lemma 2.8(2).

* `lem_2_8_2`: Lemma 2.8(2), with the multiplicity clause for nonzero forms.

The first version of the challenge had the multiplicity clause for every `c`, which is false: for
`c = 0` it forces `c' = 0`, and the zero form has `mult (τ+2) 0 x = 0` at finite points but `τ + 2`
at `∞`, so it fails for the inversion `t ↦ 1/t ∈ PGL2 F`. `lem_2_8_2_false` records this; the
challenge now requires `c ≠ 0`.
-/

namespace NMDSFourDesigns.Formal

set_option linter.unusedSectionVars false

open Finset Polynomial

/-! ## Lemma 2.8(1) -/

theorem lem_2_8_1 {F : Type*} [Field F] [DecidableEq F] [CharP F 2] (e : ℕ) (c : Fin 6 → F) :
    derivative (wForm (2 ^ (e + 1)) c) = C (c 1) + C (c 4) * X ^ 2 ^ (e + 1) ∧
      derivative (derivative (wForm (2 ^ (e + 1)) c)) = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hτ : ((2 ^ (e + 1) : ℕ) : F) = 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, h2, zero_pow (Nat.succ_ne_zero _)]
  have hd : derivative (wForm (2 ^ (e + 1)) c) = C (c 1) + C (c 4) * X ^ 2 ^ (e + 1) := by
    simp only [wForm, Fin.sum_univ_six, wExp, derivative_add, derivative_C_mul_X_pow]
    simp [Nat.cast_add, hτ, h2]
  refine ⟨hd, ?_⟩
  rw [hd, derivative_add, derivative_C, zero_add, derivative_C_mul_X_pow, hτ]
  simp

/-! ## Elementary permutations of `PG(1,F)` -/

section Perms

variable {F : Type*} [Field F] [DecidableEq F]

/-- The translation `t ↦ t + b` of `PG(1,F)` (fixing `∞`). -/
def transPerm (b : F) : Equiv.Perm (Option F) := Equiv.optionCongr (Equiv.addRight b)

@[simp] theorem transPerm_some (b t : F) : transPerm b (some t) = some (t + b) := rfl

@[simp] theorem transPerm_none (b : F) : transPerm b (none : Option F) = none := rfl

theorem transPerm_symm (b : F) : (transPerm b).symm = transPerm (-b) := by
  ext x : 1
  cases x <;> simp [transPerm, ← Equiv.optionCongr_symm, sub_eq_add_neg]

/-- The scaling `t ↦ a t` of `PG(1,F)` (fixing `0` and `∞`). -/
def scalePerm (a : Fˣ) : Equiv.Perm (Option F) := Equiv.optionCongr (Units.mulLeft a)

@[simp] theorem scalePerm_some (a : Fˣ) (t : F) : scalePerm a (some t) = some ((a : F) * t) := rfl

@[simp] theorem scalePerm_none (a : Fˣ) : scalePerm a (none : Option F) = none := rfl

theorem scalePerm_symm (a : Fˣ) : (scalePerm a).symm = scalePerm (F := F) a⁻¹ := by
  ext x : 1
  cases x <;> simp [scalePerm, ← Equiv.optionCongr_symm, Units.mulLeft_symm]

/-- The underlying function of the inversion `t ↦ 1/t`. -/
def invFun : Option F → Option F
  | none => some 0
  | some t => if t = 0 then none else some t⁻¹

theorem invFun_involutive : Function.Involutive (invFun (F := F)) := by
  intro x
  rcases x with _ | t
  · simp [invFun]
  · by_cases ht : t = 0
    · simp [invFun, ht]
    · simp [invFun, ht]

/-- The inversion `t ↦ 1/t` of `PG(1,F)`, swapping `0` and `∞`. -/
def invPerm : Equiv.Perm (Option F) := Function.Involutive.toPerm _ invFun_involutive

@[simp] theorem invPerm_none : invPerm (none : Option F) = some 0 := rfl

@[simp] theorem invPerm_some_zero : invPerm (some (0 : F)) = none := by
  simp [invPerm, invFun]

theorem invPerm_some (t : F) : invPerm (some t) = if t = 0 then none else some t⁻¹ := rfl

theorem invPerm_some_of_ne {t : F} (ht : t ≠ 0) : invPerm (some t) = some t⁻¹ := by
  simp [invPerm_some, ht]

@[simp] theorem invPerm_invPerm (x : Option F) : invPerm (invPerm x) = x :=
  invFun_involutive x

@[simp] theorem invPerm_symm : (invPerm (F := F)).symm = invPerm := by
  ext x : 1
  exact (Equiv.symm_apply_eq _).2 (invPerm_invPerm x).symm

@[simp] theorem invPerm_inv : (invPerm (F := F))⁻¹ = invPerm := invPerm_symm

/-- The field automorphism `t ↦ φ t` of `PG(1,F)`. -/
def fieldPerm (φ : F ≃+* F) : Equiv.Perm (Option F) := Equiv.optionCongr φ.toEquiv

@[simp] theorem fieldPerm_some (φ : F ≃+* F) (t : F) : fieldPerm φ (some t) = some (φ t) := rfl

@[simp] theorem fieldPerm_none (φ : F ≃+* F) : fieldPerm φ (none : Option F) = none := rfl

@[simp] theorem fieldPerm_symm_some (φ : F ≃+* F) (t : F) :
    (fieldPerm φ).symm (some t) = some (φ.symm t) := rfl

@[simp] theorem fieldPerm_symm_none (φ : F ≃+* F) : (fieldPerm φ).symm (none : Option F) = none :=
  rfl

theorem fieldPerm_refl : fieldPerm (RingEquiv.refl F) = 1 := by
  ext x : 1
  cases x <;> rfl

/-! ### Membership in `PGL2` and `PGammaL` -/

theorem transPerm_mem_PGL2 (b : F) : transPerm b ∈ PGL2 F :=
  Subgroup.subset_closure ⟨1, b, 0, 1, by simp, by
    funext x; cases x <;> simp [moebius]⟩

theorem scalePerm_mem_PGL2 (a : Fˣ) : scalePerm a ∈ PGL2 F :=
  Subgroup.subset_closure ⟨a, 0, 0, 1, by simp, by
    funext x; cases x <;> simp [moebius]⟩

theorem invPerm_mem_PGL2 : invPerm ∈ PGL2 F :=
  Subgroup.subset_closure ⟨0, 1, 1, 0, by simp, by
    funext x
    rcases x with _ | t
    · simp [moebius]
    · by_cases ht : t = 0 <;> simp [moebius, invPerm_some, ht]⟩

theorem fieldPerm_mem_PGammaL (φ : F ≃+* F) : fieldPerm φ ∈ PGammaL F :=
  Subgroup.subset_closure ⟨1, 0, 0, 1, φ, by simp, by
    funext x; cases x <;> simp [moebius]⟩

theorem PGL2_le_PGammaL : PGL2 F ≤ PGammaL F := by
  refine (Subgroup.closure_le _).2 ?_
  rintro π ⟨a, b, c, d, h, hπ⟩
  exact Subgroup.subset_closure ⟨a, b, c, d, RingEquiv.refl F, h, hπ⟩

theorem moebius_eq_comp_fieldPerm (a b c d : F) (φ : F ≃+* F) :
    moebius F a b c d φ = moebius F a b c d (RingEquiv.refl F) ∘ fieldPerm φ := by
  funext x
  cases x <;> rfl

/-- Every Möbius map with nonzero determinant lies in a subgroup containing the translations,
scalings and the inversion. -/
theorem mem_of_moebius (K : Subgroup (Equiv.Perm (Option F))) (hT : ∀ b, transPerm b ∈ K)
    (hS : ∀ a, scalePerm a ∈ K) (hI : invPerm ∈ K) {π : Equiv.Perm (Option F)} {a b c d : F}
    (hdet : a * d - b * c ≠ 0) (hπ : ⇑π = moebius F a b c d (RingEquiv.refl F)) : π ∈ K := by
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := by rintro rfl; simp at hdet
    have ha : a ≠ 0 := by rintro rfl; simp at hdet
    have had : a / d ≠ 0 := div_ne_zero ha hd
    have : π = transPerm (b / d) * scalePerm (Units.mk0 (a / d) had) := by
      ext x : 1
      rw [hπ]
      rcases x with _ | t
      · simp [moebius]
      · simp only [moebius, RingEquiv.refl_apply, zero_mul, zero_add, hd, if_false,
          Equiv.Perm.mul_apply, scalePerm_some, Units.val_mk0, transPerm_some, Option.some.injEq]
        field_simp
    rw [this]
    exact K.mul_mem (hT _) (hS _)
  · have hk : (b * c - a * d) / c ≠ 0 := div_ne_zero (by intro h; apply hdet; linear_combination -h) hc
    have : π = transPerm (a / c) * scalePerm (Units.mk0 ((b * c - a * d) / c) hk) * invPerm *
        transPerm d * scalePerm (Units.mk0 c hc) := by
      ext x : 1
      rw [hπ]
      rcases x with _ | t
      · simp [moebius, hc]
      · simp only [moebius, RingEquiv.refl_apply, Equiv.Perm.mul_apply, scalePerm_some,
          Units.val_mk0, transPerm_some, invPerm_some]
        by_cases h0 : c * t + d = 0
        · simp [h0]
        · simp only [h0, if_false, scalePerm_some, transPerm_some, Units.val_mk0, Option.some.injEq]
          rw [div_eq_iff h0, add_mul, mul_assoc, inv_mul_cancel₀ h0, mul_one]
          field_simp
          ring
    rw [this]
    exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (hT _) (hS _)) hI) (hT _)) (hS _)

/-- `PGL2 F` is generated by translations, scalings and the inversion. -/
theorem PGL2_le_of_elementary (K : Subgroup (Equiv.Perm (Option F))) (hT : ∀ b, transPerm b ∈ K)
    (hS : ∀ a, scalePerm a ∈ K) (hI : invPerm ∈ K) : PGL2 F ≤ K := by
  refine (Subgroup.closure_le _).2 ?_
  rintro π ⟨a, b, c, d, h, hπ⟩
  exact mem_of_moebius K hT hS hI h hπ

/-- `PGammaL F` is generated by translations, scalings, the inversion and field automorphisms. -/
theorem PGammaL_le_of_elementary (K : Subgroup (Equiv.Perm (Option F))) (hT : ∀ b, transPerm b ∈ K)
    (hS : ∀ a, scalePerm a ∈ K) (hI : invPerm ∈ K) (hF : ∀ φ, fieldPerm φ ∈ K) :
    PGammaL F ≤ K := by
  refine (Subgroup.closure_le _).2 ?_
  rintro π ⟨a, b, c, d, φ, h, hπ⟩
  have hg : ⇑(π * (fieldPerm φ)⁻¹) = moebius F a b c d (RingEquiv.refl F) := by
    funext x
    rw [Equiv.Perm.mul_apply, hπ, moebius_eq_comp_fieldPerm, Function.comp_apply,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have := K.mul_mem (mem_of_moebius K hT hS hI h hg) (hF φ)
  simpa using this

theorem PGL2_eq_closure_elementary : PGL2 F = Subgroup.closure
    ({π | (∃ b, π = transPerm b) ∨ (∃ a, π = scalePerm a) ∨ π = invPerm} :
      Set (Equiv.Perm (Option F))) := by
  apply le_antisymm
  · exact PGL2_le_of_elementary _ (fun b => Subgroup.subset_closure (Or.inl ⟨b, rfl⟩))
      (fun a => Subgroup.subset_closure (Or.inr (Or.inl ⟨a, rfl⟩)))
      (Subgroup.subset_closure (Or.inr (Or.inr rfl)))
  · refine (Subgroup.closure_le _).2 ?_
    rintro π (⟨b, rfl⟩ | ⟨a, rfl⟩ | rfl)
    · exact transPerm_mem_PGL2 b
    · exact scalePerm_mem_PGL2 a
    · exact invPerm_mem_PGL2

/-! ### Transitivity -/

/-- Any point can be moved to `∞` by an element of `PGL2 F`. -/
theorem exists_PGL2_to_none (x : Option F) : ∃ π ∈ PGL2 F, π x = none := by
  rcases x with _ | t
  · exact ⟨1, (PGL2 F).one_mem, rfl⟩
  · exact ⟨invPerm * transPerm (-t), (PGL2 F).mul_mem invPerm_mem_PGL2 (transPerm_mem_PGL2 _),
      by simp⟩

/-- Any point can be moved to `0` by an element of `PGL2 F`. -/
theorem exists_PGL2_to_zero (x : Option F) : ∃ π ∈ PGL2 F, π x = some 0 := by
  rcases x with _ | t
  · exact ⟨invPerm, invPerm_mem_PGL2, rfl⟩
  · exact ⟨transPerm (-t), transPerm_mem_PGL2 _, by simp⟩

/-- `PGL2 F` is transitive on `PG(1,F)`. -/
theorem exists_PGL2_map (x y : Option F) : ∃ π ∈ PGL2 F, π x = y := by
  obtain ⟨g, hg, hgx⟩ := exists_PGL2_to_none x
  obtain ⟨h, hh, hhy⟩ := exists_PGL2_to_none y
  refine ⟨h⁻¹ * g, (PGL2 F).mul_mem ((PGL2 F).inv_mem hh) hg, ?_⟩
  rw [Equiv.Perm.mul_apply, hgx, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hhy]

/-- `PGL2 F` is `2`-transitive: two distinct points can be moved to `∞` and `0`. -/
theorem exists_PGL2_to_none_zero {x y : Option F} (hxy : x ≠ y) :
    ∃ π ∈ PGL2 F, π x = none ∧ π y = some 0 := by
  obtain ⟨g, hg, hgx⟩ := exists_PGL2_to_none x
  have hgy : g y ≠ none := by
    rw [← hgx]; exact fun h => hxy (g.injective h).symm
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hgy
  refine ⟨transPerm (-u) * g, (PGL2 F).mul_mem (transPerm_mem_PGL2 _) hg, ?_, ?_⟩
  · simp [hgx]
  · simp [hu]

/-- `PGL2 F` is `3`-transitive: three distinct points can be moved to `∞`, `0` and `1`. -/
theorem exists_PGL2_to_none_zero_one {x y z : Option F} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : ∃ π ∈ PGL2 F, π x = none ∧ π y = some 0 ∧ π z = some 1 := by
  obtain ⟨g, hg, hgx, hgy⟩ := exists_PGL2_to_none_zero hxy
  have hgz : g z ≠ none := by
    rw [← hgx]; exact fun h => hxz (g.injective h).symm
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hgz
  have hv0 : v ≠ 0 := by
    rintro rfl; exact hyz (g.injective (hgy.trans hv.symm))
  refine ⟨scalePerm (Units.mk0 v hv0)⁻¹ * g,
    (PGL2 F).mul_mem (scalePerm_mem_PGL2 _) hg, ?_, ?_, ?_⟩
  · simp [hgx]
  · simp [hgy]
  · simp [hv, hv0]

end Perms

/-! ## Generic transport of forms of degree `d`

For `f : F[X]` with `f.natDegree ≤ d`, read as a binary form of degree `d`:
* `f.comp (X + C b)` is the pullback of `f` along `transPerm b`;
* `f.comp (C a * X)` is the pullback along `scalePerm a` (value at `∞` multiplied by `a^d`);
* `reflect d f = X^d f(1/X)` is the pullback along `invPerm` (value at `t ≠ 0` multiplied by `t^d`);
* `f.map φ` is the push-forward along `fieldPerm φ`.
-/

section Generic

variable {F : Type*} [Field F] [DecidableEq F]

theorem coeff_comp_affine {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) {α : F} (hα : α ≠ 0) (β : F) :
    (f.comp (C α * X + C β)).coeff d = α ^ d * f.coeff d := by
  have hq : (C α * X + C β).natDegree = 1 := natDegree_linear hα
  rcases hf.lt_or_eq with hlt | heq
  · have h1 : (f.comp (C α * X + C β)).natDegree < d := by
      rw [natDegree_comp, hq, mul_one]; exact hlt
    rw [coeff_eq_zero_of_natDegree_lt h1, coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · subst heq
    have h := coeff_comp_degree_mul_degree (p := f) (q := C α * X + C β) (by rw [hq]; norm_num)
    rw [hq, mul_one, leadingCoeff_linear hα] at h
    rw [h, mul_comm]
    rfl

theorem natDegree_comp_affine (f : F[X]) {α : F} (hα : α ≠ 0) (β : F) :
    (f.comp (C α * X + C β)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_linear hα, mul_one]

/-- Root multiplicities under an affine substitution `t ↦ α t + β`, `α ≠ 0`. -/
theorem rootMultiplicity_comp_affine (f : F[X]) {α : F} (hα : α ≠ 0) (β s : F) :
    (f.comp (C α * X + C β)).rootMultiplicity s = f.rootMultiplicity (α * s + β) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨q, e, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf (α * s + β)
  set m := f.rootMultiplicity (α * s + β)
  have hlin : (X - C (α * s + β)).comp (C α * X + C β) = C α * (X - C s) := by
    rw [sub_comp, X_comp, C_comp]
    simp only [map_add, map_mul]; ring
  have key : f.comp (C α * X + C β) = (C (α ^ m) * q.comp (C α * X + C β)) * (X - C s) ^ m := by
    conv_lhs => rw [e]
    rw [mul_comp, pow_comp, hlin, mul_pow, C_pow]; ring
  have hev : (C (α ^ m) * q.comp (C α * X + C β)).eval s ≠ 0 := by
    rw [dvd_iff_isRoot, IsRoot.def] at hq
    simpa [eval_comp, hα] using hq
  have hne : C (α ^ m) * q.comp (C α * X + C β) ≠ 0 := fun h => hev (by rw [h, eval_zero])
  rw [key, rootMultiplicity_mul_X_sub_C_pow hne, rootMultiplicity_eq_zero hev, zero_add]

theorem X_add_C_eq_affine (b : F) : (X + C b : F[X]) = C 1 * X + C b := by simp

theorem C_mul_X_eq_affine (a : F) : (C a * X : F[X]) = C a * X + C 0 := by simp

/-! ### Translation -/

theorem formEval_comp_X_add_C {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (b : F) (x : Option F) :
    formEval d (f.comp (X + C b)) x = formEval d f (transPerm b x) := by
  rcases x with _ | t
  · simp only [formEval, transPerm_none]
    rw [X_add_C_eq_affine, coeff_comp_affine hf one_ne_zero, one_pow, one_mul]
  · simp [formEval, eval_comp]

theorem mult_comp_X_add_C (d : ℕ) (f : F[X]) (b : F) (x : Option F) :
    mult d (f.comp (X + C b)) x = mult d f (transPerm b x) := by
  rw [X_add_C_eq_affine]
  rcases x with _ | t
  · simp only [mult, transPerm_none, natDegree_comp_affine f one_ne_zero]
  · simp only [mult, transPerm_some, rootMultiplicity_comp_affine f one_ne_zero, one_mul]

theorem natDegree_comp_X_add_C (f : F[X]) (b : F) : (f.comp (X + C b)).natDegree = f.natDegree := by
  rw [X_add_C_eq_affine, natDegree_comp_affine f one_ne_zero]

/-! ### Scaling -/

/-- The factor of the scaling `t ↦ a t` on values of forms of degree `d`: `a^d` at `∞`. -/
def scaleFactor (d : ℕ) (a : Fˣ) : Option F → Fˣ
  | none => a ^ d
  | some _ => 1

@[simp] theorem scaleFactor_none (d : ℕ) (a : Fˣ) : scaleFactor d a (none : Option F) = a ^ d := rfl

@[simp] theorem scaleFactor_some (d : ℕ) (a : Fˣ) (t : F) : scaleFactor d a (some t) = 1 := rfl

theorem formEval_comp_C_mul_X {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (a : Fˣ) (x : Option F) :
    formEval d (f.comp (C (a : F) * X)) x = scaleFactor d a x * formEval d f (scalePerm a x) := by
  rcases x with _ | t
  · simp only [formEval, scalePerm_none, scaleFactor_none, Units.val_pow_eq_pow_val]
    rw [C_mul_X_eq_affine, coeff_comp_affine hf a.ne_zero]
  · simp [formEval, eval_comp]

theorem mult_comp_C_mul_X (d : ℕ) (f : F[X]) (a : Fˣ) (x : Option F) :
    mult d (f.comp (C (a : F) * X)) x = mult d f (scalePerm a x) := by
  rw [C_mul_X_eq_affine]
  rcases x with _ | t
  · simp only [mult, scalePerm_none, natDegree_comp_affine f a.ne_zero]
  · simp only [mult, scalePerm_some, rootMultiplicity_comp_affine f a.ne_zero, add_zero]

theorem natDegree_comp_C_mul_X (f : F[X]) {a : F} (ha : a ≠ 0) :
    (f.comp (C a * X)).natDegree = f.natDegree := by
  rw [C_mul_X_eq_affine, natDegree_comp_affine f ha]

/-! ### Inversion -/

/-- The factor of the inversion `t ↦ 1/t` on values of forms of degree `d`: `t^d` at `t ≠ 0`. -/
def invFactor (d : ℕ) : Option F → Fˣ
  | none => 1
  | some t => if h : t = 0 then 1 else (Units.mk0 t h) ^ d

@[simp] theorem invFactor_none (d : ℕ) : invFactor d (none : Option F) = 1 := rfl

@[simp] theorem invFactor_zero (d : ℕ) : invFactor d (some (0 : F)) = 1 := by simp [invFactor]

theorem invFactor_some_of_ne (d : ℕ) {t : F} (ht : t ≠ 0) : (invFactor d (some t) : F) = t ^ d := by
  simp [invFactor, ht]

theorem eval_reflect {N : ℕ} {f : F[X]} (hf : f.natDegree ≤ N) {t : F} (ht : t ≠ 0) :
    (reflect N f).eval t = t ^ N * f.eval t⁻¹ := by
  letI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have h := eval₂_reflect_mul_pow (RingHom.id F) t⁻¹ N f hf
  rw [invOf_eq_inv, inv_inv] at h
  have h' : (reflect N f).eval t * t⁻¹ ^ N = f.eval t⁻¹ := h
  rw [← h', mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

theorem natDegree_reflect_eq {N : ℕ} {f : F[X]} (hf : f.natDegree ≤ N) (hf0 : f ≠ 0) :
    (reflect N f).natDegree = N - f.natTrailingDegree := by
  have htn := natTrailingDegree_le_natDegree (p := f)
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_reflect]
    by_cases hkN : k ≤ N
    · rw [revAt_le hkN]
      apply coeff_eq_zero_of_lt_natTrailingDegree
      omega
    · rw [revAt_eq_self_of_lt (by omega)]
      apply coeff_eq_zero_of_natDegree_lt
      omega
  · apply le_natDegree_of_ne_zero
    rw [coeff_reflect, revAt_le (by omega),
      show N - (N - f.natTrailingDegree) = f.natTrailingDegree by omega]
    exact mt trailingCoeff_eq_zero.1 hf0

theorem rootMultiplicity_zero_reflect {N : ℕ} {f : F[X]} (hf : f.natDegree ≤ N) (hf0 : f ≠ 0) :
    (reflect N f).rootMultiplicity 0 = N - f.natDegree := by
  have hg0 : reflect N f ≠ 0 := by rwa [Ne, reflect_eq_zero_iff]
  have hg : (reflect N f).natDegree ≤ N := by
    rw [natDegree_reflect_eq hf hf0]; omega
  have h := natDegree_reflect_eq hg hg0
  rw [reflect_reflect] at h
  rw [rootMultiplicity_eq_natTrailingDegree']
  have := natTrailingDegree_le_natDegree (p := reflect N f)
  omega

theorem reflect_X_sub_C_pow {u : F} (hu : u ≠ 0) (m : ℕ) :
    reflect m ((X - C u) ^ m) = C ((-u) ^ m) * (X - C u⁻¹) ^ m := by
  induction m with
  | zero => simp [reflect_one]
  | succ m ih =>
    rw [pow_succ, reflect_mul _ _ (by rw [natDegree_pow, natDegree_X_sub_C, mul_one])
      (natDegree_X_sub_C u).le, ih, reflect_sub, reflect_one_X, reflect_C, pow_one]
    have h1 : (1 - C u * X : F[X]) = C (-u) * (X - C u⁻¹) := by
      have hc : C (-u) * C u⁻¹ = (-1 : F[X]) := by
        rw [← C_mul, neg_mul, mul_inv_cancel₀ hu, C_neg, C_1]
      rw [mul_sub, hc, C_neg]
      ring
    rw [h1, pow_succ, pow_succ, C_mul]
    ring

theorem rootMultiplicity_inv_le_reflect {N : ℕ} {f : F[X]} (hf : f.natDegree ≤ N) (hf0 : f ≠ 0)
    {t : F} (ht : t ≠ 0) : f.rootMultiplicity t⁻¹ ≤ (reflect N f).rootMultiplicity t := by
  obtain ⟨q, e, -⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 t⁻¹
  set m := f.rootMultiplicity t⁻¹
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact hf0 e
  have hdeg : f.natDegree = m + q.natDegree := by
    conv_lhs => rw [e]
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hq0, natDegree_pow, natDegree_X_sub_C,
      mul_one]
  have hqN : q.natDegree ≤ N - m := by omega
  have hmN : N = m + (N - m) := by omega
  have hg0 : reflect N f ≠ 0 := by rwa [Ne, reflect_eq_zero_iff]
  rw [le_rootMultiplicity_iff hg0]
  have key : reflect N f = C ((-t⁻¹) ^ m) * reflect (N - m) q * (X - C t) ^ m := by
    conv_lhs => rw [e, hmN]
    rw [reflect_mul _ _ (by rw [natDegree_pow, natDegree_X_sub_C, mul_one]) hqN,
      reflect_X_sub_C_pow (inv_ne_zero ht), inv_inv]
    ring
  rw [key]
  exact dvd_mul_left _ _

theorem rootMultiplicity_reflect {N : ℕ} {f : F[X]} (hf : f.natDegree ≤ N) (hf0 : f ≠ 0) {t : F}
    (ht : t ≠ 0) : (reflect N f).rootMultiplicity t = f.rootMultiplicity t⁻¹ := by
  refine le_antisymm ?_ (rootMultiplicity_inv_le_reflect hf hf0 ht)
  have hg0 : reflect N f ≠ 0 := by rwa [Ne, reflect_eq_zero_iff]
  have hg : (reflect N f).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hf)
  have := rootMultiplicity_inv_le_reflect hg hg0 (inv_ne_zero ht)
  rwa [inv_inv, reflect_reflect] at this

theorem natDegree_reflect_le_of_le {N : ℕ} {f : F[X]} (hf : f.natDegree ≤ N) :
    (reflect N f).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl hf)

theorem formEval_reflect {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (x : Option F) :
    formEval d (reflect d f) x = invFactor d x * formEval d f (invPerm x) := by
  rcases x with _ | t
  · simp [formEval, coeff_reflect, coeff_zero_eq_eval_zero, revAt_le (le_refl d)]
  · by_cases ht : t = 0
    · subst ht
      simp [formEval, ← coeff_zero_eq_eval_zero, coeff_reflect]
    · rw [invFactor_some_of_ne d ht, invPerm_some_of_ne ht]
      exact eval_reflect hf ht

/-- Multiplicities under the inversion; the zero form is excluded (its multiplicity is `0` at
finite points but `d` at `∞`). -/
theorem mult_reflect {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (hf0 : f ≠ 0) (x : Option F) :
    mult d (reflect d f) x = mult d f (invPerm x) := by
  rcases x with _ | t
  · simp only [mult, invPerm_none]
    rw [natDegree_reflect_eq hf hf0, rootMultiplicity_eq_natTrailingDegree']
    have := natTrailingDegree_le_natDegree (p := f)
    omega
  · by_cases ht : t = 0
    · subst ht
      simp only [mult, invPerm_some_zero]
      exact rootMultiplicity_zero_reflect hf hf0
    · simp only [mult, invPerm_some_of_ne ht]
      exact rootMultiplicity_reflect hf hf0 ht

/-! ### Field automorphisms -/

theorem formEval_map (d : ℕ) (f : F[X]) (φ : F ≃+* F) (x : Option F) :
    formEval d (f.map (φ : F →+* F)) (fieldPerm φ x) = φ (formEval d f x) := by
  rcases x with _ | t
  · simp [formEval, coeff_map]
  · simp only [formEval, fieldPerm_some, eval_map]
    exact eval₂_hom (φ : F →+* F) t

theorem mult_map (d : ℕ) (f : F[X]) (φ : F ≃+* F) (x : Option F) :
    mult d (f.map (φ : F →+* F)) (fieldPerm φ x) = mult d f x := by
  rcases x with _ | t
  · simp [mult, natDegree_map]
  · simp only [mult, fieldPerm_some]
    exact (eq_rootMultiplicity_map (f := (φ : F →+* F)) φ.injective t).symm

/-! ### Zero sets and capped zero counts -/

variable [Fintype F]

theorem mem_zeroSet_of_formEval_eq {d d' : ℕ} {g f : F[X]} {π : Equiv.Perm (Option F)}
    (μ : Option F → Fˣ) (h : ∀ x, formEval d g x = μ x * formEval d' f (π x)) (x : Option F) :
    x ∈ zeroSet d g ↔ π x ∈ zeroSet d' f := by
  simp [zeroSet, h x]

theorem map_zeroSet_of_iff {d d' : ℕ} {g f : F[X]} {π : Equiv.Perm (Option F)}
    (h : ∀ x, x ∈ zeroSet d g ↔ π x ∈ zeroSet d' f) :
    (zeroSet d g).map π.toEmbedding = zeroSet d' f := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).1 hx
  · intro hy
    exact ⟨π.symm y, (h _).2 (by simpa using hy), by simp⟩

theorem cappedZeros_eq_of_mult {d d' : ℕ} {g f : F[X]} {π : Equiv.Perm (Option F)}
    (h : ∀ x, mult d g x = mult d' f (π x)) : cappedZeros d g = cappedZeros d' f := by
  unfold cappedZeros
  simp_rw [h]
  exact Equiv.sum_comp π (fun y => min (mult d' f y) 2)

theorem mem_zeroSet_comp_X_add_C {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (b : F) (x : Option F) :
    x ∈ zeroSet d (f.comp (X + C b)) ↔ transPerm b x ∈ zeroSet d f :=
  mem_zeroSet_of_formEval_eq 1 (fun y => by simp [formEval_comp_X_add_C hf]) x

theorem map_zeroSet_comp_X_add_C {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (b : F) :
    (zeroSet d (f.comp (X + C b))).map (transPerm b).toEmbedding = zeroSet d f :=
  map_zeroSet_of_iff (mem_zeroSet_comp_X_add_C hf b)

theorem cappedZeros_comp_X_add_C (d : ℕ) (f : F[X]) (b : F) :
    cappedZeros d (f.comp (X + C b)) = cappedZeros d f :=
  cappedZeros_eq_of_mult (mult_comp_X_add_C d f b)

theorem mem_zeroSet_comp_C_mul_X {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (a : Fˣ) (x : Option F) :
    x ∈ zeroSet d (f.comp (C (a : F) * X)) ↔ scalePerm a x ∈ zeroSet d f :=
  mem_zeroSet_of_formEval_eq (scaleFactor d a) (formEval_comp_C_mul_X hf a) x

theorem map_zeroSet_comp_C_mul_X {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (a : Fˣ) :
    (zeroSet d (f.comp (C (a : F) * X))).map (scalePerm a).toEmbedding = zeroSet d f :=
  map_zeroSet_of_iff (mem_zeroSet_comp_C_mul_X hf a)

theorem cappedZeros_comp_C_mul_X (d : ℕ) (f : F[X]) (a : Fˣ) :
    cappedZeros d (f.comp (C (a : F) * X)) = cappedZeros d f :=
  cappedZeros_eq_of_mult (mult_comp_C_mul_X d f a)

theorem mem_zeroSet_reflect {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (x : Option F) :
    x ∈ zeroSet d (reflect d f) ↔ invPerm x ∈ zeroSet d f :=
  mem_zeroSet_of_formEval_eq (invFactor d) (formEval_reflect hf) x

theorem map_zeroSet_reflect {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) :
    (zeroSet d (reflect d f)).map invPerm.toEmbedding = zeroSet d f :=
  map_zeroSet_of_iff (mem_zeroSet_reflect hf)

theorem cappedZeros_reflect {d : ℕ} {f : F[X]} (hf : f.natDegree ≤ d) (hf0 : f ≠ 0) :
    cappedZeros d (reflect d f) = cappedZeros d f :=
  cappedZeros_eq_of_mult (mult_reflect hf hf0)

theorem mem_zeroSet_map (d : ℕ) (f : F[X]) (φ : F ≃+* F) (x : Option F) :
    fieldPerm φ x ∈ zeroSet d (f.map (φ : F →+* F)) ↔ x ∈ zeroSet d f := by
  simp [zeroSet, formEval_map]

end Generic

/-! ## The `W_τ` layer: transformed forms are again in `W_τ` -/

section W

variable {F : Type*} [Field F] [DecidableEq F]

theorem wExp_injective {τ : ℕ} (hτ : 3 ≤ τ) : Function.Injective (wExp τ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [wExp] at h ⊢ <;> omega

theorem wExp_le (τ : ℕ) (i : Fin 6) : wExp τ i ≤ τ + 2 := by
  fin_cases i <;> simp [wExp] <;> omega

theorem wExp_rev (τ : ℕ) (i : Fin 6) : wExp τ (Fin.rev i) = τ + 2 - wExp τ i := by
  fin_cases i <;> simp [wExp, Fin.rev] <;> omega

theorem coeff_wForm_wExp {τ : ℕ} (hτ : 3 ≤ τ) (c : Fin 6 → F) (i : Fin 6) :
    (wForm τ c).coeff (wExp τ i) = c i := by
  simp only [wForm, finset_sum_coeff, coeff_C_mul_X_pow, (wExp_injective hτ).eq_iff]
  simp

/-- The value of a member of `W_τ` at `∞` is `b₂`. -/
theorem coeff_wForm_top {τ : ℕ} (hτ : 3 ≤ τ) (c : Fin 6 → F) : (wForm τ c).coeff (τ + 2) = c 5 :=
  coeff_wForm_wExp hτ c 5

theorem wForm_injective {τ : ℕ} (hτ : 3 ≤ τ) : Function.Injective (wForm (F := F) τ) := by
  intro c c' h
  funext i
  rw [← coeff_wForm_wExp hτ c i, h, coeff_wForm_wExp hτ]

@[simp] theorem wForm_zero (τ : ℕ) : wForm τ (0 : Fin 6 → F) = 0 := by simp [wForm]

theorem wForm_eq_zero_iff {τ : ℕ} (hτ : 3 ≤ τ) {c : Fin 6 → F} : wForm τ c = 0 ↔ c = 0 := by
  rw [← wForm_zero τ]
  exact (wForm_injective hτ).eq_iff

theorem natDegree_wForm_le (τ : ℕ) (c : Fin 6 → F) : (wForm τ c).natDegree ≤ τ + 2 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (wExp_le τ i)

/-- Coefficients of `(wForm τ c).comp (X + C b)` (characteristic `2`, `τ` a power of `2`):
`A(t+b) + b^τ B(t+b)` and `B(t+b)`. -/
def transVec (τ : ℕ) (b : F) (c : Fin 6 → F) : Fin 6 → F :=
  ![c 0 + c 1 * b + c 2 * b ^ 2 + b ^ τ * (c 3 + c 4 * b + c 5 * b ^ 2), c 1 + b ^ τ * c 4,
    c 2 + b ^ τ * c 5, c 3 + c 4 * b + c 5 * b ^ 2, c 4, c 5]

/-- Coefficients of `(wForm τ c).comp (C a * X)`: `c i` is multiplied by `a ^ wExp τ i`. -/
def scaleVec (τ : ℕ) (a : F) (c : Fin 6 → F) : Fin 6 → F := fun i => a ^ wExp τ i * c i

/-- Coefficients of `reflect (τ + 2) (wForm τ c)`: `(a₀,a₁,a₂,b₀,b₁,b₂) ↦ (b₂,b₁,b₀,a₂,a₁,a₀)`. -/
def revVec (c : Fin 6 → F) : Fin 6 → F := fun i => c (Fin.rev i)

theorem wForm_transVec [CharP F 2] {τ j : ℕ} (hτ : τ = 2 ^ j) (b : F) (c : Fin 6 → F) :
    wForm τ (transVec τ b c) = (wForm τ c).comp (X + C b) := by
  have h2 : (X + C b) ^ 2 = X ^ 2 + C (b ^ 2) := by
    rw [C_pow]; exact add_pow_char (X : F[X]) (C b) 2
  have hτ' : (X + C b) ^ τ = X ^ τ + C (b ^ τ) := by
    rw [hτ, C_pow]; exact add_pow_char_pow (X : F[X]) (C b) 2 j
  simp only [wForm, Fin.sum_univ_six, add_comp, mul_comp, C_comp, X_pow_comp]
  simp only [wExp, transVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [pow_add (X + C b) τ 1, pow_add (X + C b) τ 2, hτ', h2]
  simp only [map_add, map_mul, map_pow]
  ring

theorem wForm_scaleVec (τ : ℕ) (a : F) (c : Fin 6 → F) :
    wForm τ (scaleVec τ a c) = (wForm τ c).comp (C a * X) := by
  simp only [wForm, scaleVec, Polynomial.sum_comp, mul_comp, C_comp, X_pow_comp, mul_pow, map_mul, map_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem reflect_finset_sum {ι : Type*} (N : ℕ) (s : Finset ι) (g : ι → F[X]) :
    reflect N (∑ i ∈ s, g i) = ∑ i ∈ s, reflect N (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, reflect_add, ih]

theorem wForm_revVec (τ : ℕ) (c : Fin 6 → F) :
    wForm τ (revVec c) = reflect (τ + 2) (wForm τ c) := by
  rw [wForm, wForm, reflect_finset_sum]
  simp only [reflect_C_mul_X_pow]
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [revVec, Fin.revPerm_apply]
  congr 2
  rw [revAt_le (wExp_le τ _), wExp_rev]
  have := wExp_le τ i
  omega

theorem wForm_map (τ : ℕ) (φ : F ≃+* F) (c : Fin 6 → F) :
    wForm τ (fun i => φ (c i)) = (wForm τ c).map (φ : F →+* F) := by
  simp [wForm, Polynomial.map_sum]

theorem transVec_transVec [CharP F 2] (τ : ℕ) (b : F) (c : Fin 6 → F) :
    transVec τ b (transVec τ b c) = c := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  funext i
  fin_cases i <;> simp [transVec]
  · linear_combination (c 1 * b + c 2 * b ^ 2 + b ^ τ * (c 3 + c 4 * b + c 5 * b ^ 2) +
      b ^ τ * c 4 * b + b ^ τ * c 5 * b ^ 2) * h2
  · linear_combination (b ^ τ * c 4) * h2
  · linear_combination (b ^ τ * c 5) * h2
  · linear_combination (c 4 * b + c 5 * b ^ 2) * h2

/-- `transVec` as a linear involution (characteristic `2`). -/
def transVecEquiv [CharP F 2] (τ : ℕ) (b : F) : (Fin 6 → F) ≃ₗ[F] (Fin 6 → F) :=
  LinearEquiv.ofInvolutive
    { toFun := transVec τ b
      map_add' := fun c c' => by funext i; fin_cases i <;> simp [transVec] <;> ring
      map_smul' := fun r c => by funext i; fin_cases i <;> simp [transVec] <;> ring }
    (transVec_transVec τ b)

@[simp] theorem transVecEquiv_apply [CharP F 2] (τ : ℕ) (b : F) (c : Fin 6 → F) :
    transVecEquiv τ b c = transVec τ b c := rfl

/-- `scaleVec` as a linear equivalence. -/
def scaleVecEquiv (τ : ℕ) (a : Fˣ) : (Fin 6 → F) ≃ₗ[F] (Fin 6 → F) where
  toFun := scaleVec τ (a : F)
  invFun := scaleVec τ ((a⁻¹ : Fˣ) : F)
  map_add' c c' := by funext i; simp [scaleVec, mul_add]
  map_smul' r c := by funext i; simp [scaleVec]; ring
  left_inv c := by funext i; simp [scaleVec, ← mul_assoc, ← mul_pow]
  right_inv c := by funext i; simp [scaleVec, ← mul_assoc, ← mul_pow]

@[simp] theorem scaleVecEquiv_apply (τ : ℕ) (a : Fˣ) (c : Fin 6 → F) :
    scaleVecEquiv τ a c = scaleVec τ (a : F) c := rfl

/-- `revVec` as a linear involution. -/
def revVecEquiv : (Fin 6 → F) ≃ₗ[F] (Fin 6 → F) :=
  LinearEquiv.ofInvolutive
    { toFun := revVec
      map_add' := fun c c' => rfl
      map_smul' := fun r c => rfl }
    (fun c => by funext i; simp [revVec])

@[simp] theorem revVecEquiv_apply (c : Fin 6 → F) : revVecEquiv c = revVec c := rfl

end W

/-! ## The transport group of a linear family of forms -/

section TransportGroup

variable {F : Type*} [Field F] [DecidableEq F]

/-- The permutations `π` of `PG(1,F)` for which a linear change of coefficients `L` moves the forms
`form c` along `π`: values are rescaled by a unit `μ x`, multiplicities of nonzero `c` preserved. -/
def transportGroup (d : ℕ) {n : ℕ} (form : (Fin n → F) → F[X]) :
    Subgroup (Equiv.Perm (Option F)) where
  carrier := {π | ∃ (L : (Fin n → F) ≃ₗ[F] (Fin n → F)) (μ : Option F → Fˣ), ∀ c x,
      formEval d (form (L c)) (π x) = μ x * formEval d (form c) x ∧
      (c ≠ 0 → mult d (form (L c)) (π x) = mult d (form c) x)}
  one_mem' := ⟨LinearEquiv.refl F _, 1, fun c x => by simp⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨L₁, μ₁, h₁⟩ ⟨L₂, μ₂, h₂⟩
    refine ⟨L₂.trans L₁, fun x => μ₁ (π₂ x) * μ₂ x, fun c x => ?_⟩
    have hc2 := h₂ c x
    have hc1 := h₁ (L₂ c) (π₂ x)
    refine ⟨?_, fun hc => ?_⟩
    · simp only [LinearEquiv.trans_apply, Equiv.Perm.mul_apply, Units.val_mul]
      rw [hc1.1, hc2.1, mul_assoc]
    · simp only [LinearEquiv.trans_apply, Equiv.Perm.mul_apply]
      rw [hc1.2 ((LinearEquiv.map_ne_zero_iff L₂).2 hc), hc2.2 hc]
  inv_mem' := by
    rintro π ⟨L, μ, h⟩
    refine ⟨L.symm, fun x => (μ (π⁻¹ x))⁻¹, fun c x => ?_⟩
    have hx := h (L.symm c) (π⁻¹ x)
    simp only [LinearEquiv.apply_symm_apply, Equiv.Perm.apply_inv_self] at hx
    refine ⟨?_, fun hc => ?_⟩
    · rw [hx.1]
      simp
    · exact (hx.2 ((LinearEquiv.map_ne_zero_iff _).2 hc)).symm

/-- Membership from a pullback description `form (L c) = ν · (form c ∘ π)`. -/
theorem mem_transportGroup_of_pullback {d n : ℕ} {form : (Fin n → F) → F[X]}
    (π : Equiv.Perm (Option F)) (L : (Fin n → F) ≃ₗ[F] (Fin n → F)) (ν : Option F → Fˣ)
    (hev : ∀ c y, formEval d (form (L c)) y = ν y * formEval d (form c) (π y))
    (hm : ∀ c, c ≠ 0 → ∀ y, mult d (form (L c)) y = mult d (form c) (π y)) :
    π ∈ transportGroup d form := by
  have : π⁻¹ ∈ transportGroup d form := ⟨L, fun x => ν (π⁻¹ x), fun c x => by
    refine ⟨?_, fun hc => ?_⟩
    · rw [hev, Equiv.Perm.apply_inv_self]
    · rw [hm c hc, Equiv.Perm.apply_inv_self]⟩
  simpa using (transportGroup d form).inv_mem this

theorem three_le_of_pow {τ j : ℕ} (hj : 2 ≤ j) (hτ : τ = 2 ^ j) : 3 ≤ τ := by
  have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  omega

theorem transPerm_mem_transportGroup_wForm [CharP F 2] {τ j : ℕ} (hτ : τ = 2 ^ j) (b : F) :
    transPerm b ∈ transportGroup (τ + 2) (wForm (F := F) τ) :=
  mem_transportGroup_of_pullback _ (transVecEquiv τ b) 1
    (fun c y => by
      rw [transVecEquiv_apply, wForm_transVec hτ, formEval_comp_X_add_C (natDegree_wForm_le τ c)]
      simp)
    (fun c _ y => by rw [transVecEquiv_apply, wForm_transVec hτ, mult_comp_X_add_C])

theorem scalePerm_mem_transportGroup_wForm (τ : ℕ) (a : Fˣ) :
    scalePerm a ∈ transportGroup (τ + 2) (wForm (F := F) τ) :=
  mem_transportGroup_of_pullback _ (scaleVecEquiv τ a) (scaleFactor (τ + 2) a)
    (fun c y => by
      rw [scaleVecEquiv_apply, wForm_scaleVec, formEval_comp_C_mul_X (natDegree_wForm_le τ c)])
    (fun c _ y => by rw [scaleVecEquiv_apply, wForm_scaleVec, mult_comp_C_mul_X])

theorem invPerm_mem_transportGroup_wForm {τ : ℕ} (hτ : 3 ≤ τ) :
    invPerm ∈ transportGroup (τ + 2) (wForm (F := F) τ) :=
  mem_transportGroup_of_pullback _ revVecEquiv (invFactor (τ + 2))
    (fun c y => by
      rw [revVecEquiv_apply, wForm_revVec, formEval_reflect (natDegree_wForm_le τ c)])
    (fun c hc y => by
      rw [revVecEquiv_apply, wForm_revVec,
        mult_reflect (natDegree_wForm_le τ c) (mt (wForm_eq_zero_iff hτ).1 hc)])

/-- `PGL(2,F)` moves members of `W_τ` by linear changes of coefficients, rescaling values by units
and preserving multiplicities of nonzero forms. -/
theorem PGL2_le_transportGroup_wForm [CharP F 2] {τ j : ℕ} (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    PGL2 F ≤ transportGroup (τ + 2) (wForm (F := F) τ) :=
  PGL2_le_of_elementary _ (transPerm_mem_transportGroup_wForm hτ)
    (scalePerm_mem_transportGroup_wForm τ) (invPerm_mem_transportGroup_wForm (three_le_of_pow hj hτ))

/-- Unpacked form of `PGL2_le_transportGroup_wForm`. -/
theorem exists_linearEquiv_transport_wForm [CharP F 2] {τ j : ℕ} (hj : 2 ≤ j) (hτ : τ = 2 ^ j)
    {π : Equiv.Perm (Option F)} (hπ : π ∈ PGL2 F) :
    ∃ (L : (Fin 6 → F) ≃ₗ[F] (Fin 6 → F)) (μ : Option F → Fˣ), ∀ c x,
      formEval (τ + 2) (wForm τ (L c)) (π x) = μ x * formEval (τ + 2) (wForm τ c) x ∧
      (c ≠ 0 → mult (τ + 2) (wForm τ (L c)) (π x) = mult (τ + 2) (wForm τ c) x) :=
  PGL2_le_transportGroup_wForm hj hτ hπ

/-- Zero sets and capped zero counts along an element of the transport group. -/
theorem transportGroup_zeroSet [Fintype F] {d n : ℕ} {form : (Fin n → F) → F[X]}
    {π : Equiv.Perm (Option F)} (hπ : π ∈ transportGroup d form) :
    ∃ L : (Fin n → F) ≃ₗ[F] (Fin n → F), ∀ c,
      (zeroSet d (form c)).map π.toEmbedding = zeroSet d (form (L c)) ∧
      (c ≠ 0 → (∀ x, mult d (form (L c)) (π x) = mult d (form c) x) ∧
        cappedZeros d (form (L c)) = cappedZeros d (form c)) := by
  obtain ⟨L, μ, h⟩ := hπ
  refine ⟨L, fun c => ⟨map_zeroSet_of_iff fun x => ?_, fun hc => ⟨fun x => (h c x).2 hc, ?_⟩⟩⟩
  · simp [zeroSet, (h c x).1]
  · exact (cappedZeros_eq_of_mult fun x => ((h c x).2 hc).symm).symm

end TransportGroup

/-! ## The evaluation code `C_τ` and semilinear maps -/

section Code

variable {F : Type*} [Field F] [DecidableEq F]

/-- The codeword of `C_τ` with coefficient vector `c`. -/
def codeword (τ : ℕ) (c : Fin 6 → F) : Option F → F := fun x => ∑ i, c i * column τ x i

@[simp] theorem codeword_none (τ : ℕ) (c : Fin 6 → F) : codeword τ c none = c 5 := by
  simp [codeword, column, Pi.single_apply]

@[simp] theorem codeword_some (τ : ℕ) (c : Fin 6 → F) (t : F) :
    codeword τ c (some t) = ∑ i, c i * t ^ wExp τ i := rfl

theorem coe_evalCode (τ : ℕ) :
    (evalCode (F := F) τ : Set (Option F → F)) = Set.range (codeword τ) := by
  ext w
  simp only [evalCode, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, Set.mem_range]
  constructor <;> rintro ⟨c, rfl⟩ <;> refine ⟨c, ?_⟩ <;> funext x <;>
    simp [codeword, Finset.sum_apply]

theorem codeword_eq_formEval {τ : ℕ} (hτ : 3 ≤ τ) (c : Fin 6 → F) :
    codeword τ c = formEval (τ + 2) (wForm τ c) := by
  funext x
  rcases x with _ | t
  · simp [formEval, coeff_wForm_top hτ]
  · simp [formEval, wForm, eval_finset_sum]

/-- The members of `C_τ` are the value vectors of the members of `W_τ` (`τ ≥ 3`). -/
theorem mem_evalCode_iff {τ : ℕ} (hτ : 3 ≤ τ) (w : Option F → F) :
    w ∈ evalCode τ ↔ ∃ c : Fin 6 → F, formEval (τ + 2) (wForm τ c) = w := by
  rw [← SetLike.mem_coe, coe_evalCode]
  simp [codeword_eq_formEval hτ]

/-- The permutations `π` of `PG(1,F)` for which some semilinear map with permutation `π`
stabilises a given set of words. -/
def semilinStab (S : Set (Option F → F)) : Subgroup (Equiv.Perm (Option F)) where
  carrier := {π | ∃ (scal : Option F → Fˣ) (φ : F ≃+* F), semilinearMap π scal φ '' S = S}
  one_mem' := ⟨1, RingEquiv.refl F, by
    have : semilinearMap (1 : Equiv.Perm (Option F)) 1 (RingEquiv.refl F) = id := by
      funext x k
      simp [semilinearMap]
    rw [this, Set.image_id]⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨s₁, φ₁, h₁⟩ ⟨s₂, φ₂, h₂⟩
    refine ⟨fun k => s₁ k * Units.map φ₁.toMonoidHom (s₂ (π₁.symm k)), φ₂.trans φ₁, ?_⟩
    have : semilinearMap (π₁ * π₂) (fun k => s₁ k * Units.map φ₁.toMonoidHom (s₂ (π₁.symm k)))
        (φ₂.trans φ₁) = semilinearMap π₁ s₁ φ₁ ∘ semilinearMap π₂ s₂ φ₂ := by
      funext x k
      simp [semilinearMap, Equiv.Perm.mul_def, mul_assoc]
    rw [this, Set.image_comp, h₂, h₁]
  inv_mem' := by
    rintro π ⟨s, φ, h⟩
    let s' : Option F → Fˣ := fun i => (Units.map φ.symm.toMonoidHom (s (π i)))⁻¹
    refine ⟨s', φ.symm, ?_⟩
    have hid : semilinearMap π⁻¹ s' φ.symm ∘ semilinearMap π s φ = id := by
      funext x i
      simp [s', semilinearMap, Equiv.Perm.inv_def]
    conv_lhs => rw [← h]
    rw [← Set.image_comp, hid, Set.image_id]

/-- Monomial maps from the transport group. -/
theorem exists_monomial_of_mem_transportGroup {τ : ℕ} (hτ : 3 ≤ τ) {π : Equiv.Perm (Option F)}
    (hπ : π ∈ transportGroup (τ + 2) (wForm (F := F) τ)) :
    ∃ scal : Option F → Fˣ, semilinearMap π scal (RingEquiv.refl F) ''
      (evalCode (F := F) τ : Set (Option F → F)) = (evalCode (F := F) τ : Set (Option F → F)) := by
  obtain ⟨L, μ, h⟩ := hπ
  refine ⟨fun k => μ (π.symm k), ?_⟩
  have key : ∀ c, semilinearMap π (fun k => μ (π.symm k)) (RingEquiv.refl F) (codeword τ c) =
      codeword τ (L c) := by
    intro c
    funext k
    simp only [semilinearMap, RingEquiv.refl_apply, codeword_eq_formEval hτ]
    rw [← (h c (π.symm k)).1, Equiv.apply_symm_apply]
  rw [coe_evalCode, ← Set.range_comp]
  ext w
  simp only [Set.mem_range, Function.comp_apply, key]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨L c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨L.symm c, by simp⟩

theorem fieldPerm_mem_semilinStab (τ : ℕ) (φ : F ≃+* F) :
    fieldPerm φ ∈ semilinStab (evalCode (F := F) τ : Set (Option F → F)) := by
  refine ⟨1, φ, ?_⟩
  have key : ∀ c, semilinearMap (fieldPerm φ) 1 φ (codeword τ c) =
      codeword τ (fun i => φ (c i)) := by
    intro c
    funext k
    rcases k with _ | t
    · simp [semilinearMap]
    · simp [semilinearMap, map_sum]
  rw [coe_evalCode]
  ext w
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨_, (key c).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨codeword τ (fun i => φ.symm (c i)), ⟨_, rfl⟩, ?_⟩
    rw [key]
    simp

theorem PGL2_le_semilinStab [CharP F 2] {τ j : ℕ} (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    PGL2 F ≤ semilinStab (evalCode (F := F) τ : Set (Option F → F)) := fun π hπ => by
  obtain ⟨s, hs⟩ := exists_monomial_of_mem_transportGroup (three_le_of_pow hj hτ)
    (PGL2_le_transportGroup_wForm hj hτ hπ)
  exact ⟨s, _, hs⟩

theorem PGammaL_le_semilinStab [CharP F 2] {τ j : ℕ} (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    PGammaL F ≤ semilinStab (evalCode (F := F) τ : Set (Option F → F)) :=
  PGammaL_le_of_elementary _ (fun b => PGL2_le_semilinStab hj hτ (transPerm_mem_PGL2 b))
    (fun a => PGL2_le_semilinStab hj hτ (scalePerm_mem_PGL2 a))
    (PGL2_le_semilinStab hj hτ invPerm_mem_PGL2) (fieldPerm_mem_semilinStab τ)

end Code

/-! ## Lemma 2.8(2) -/

/-- Lemma 2.8(2), parts (a) and (b). -/
theorem lem_2_8_2_ab {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (τ j : ℕ)
    (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    (∀ π ∈ PGammaL F, ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
        semilinearMap π scal φ '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) ∧
      (∀ π ∈ PGL2 F, ∃ scal : Option F → Fˣ,
        semilinearMap π scal (RingEquiv.refl F) '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) :=
  ⟨fun π hπ => PGammaL_le_semilinStab hj hτ hπ,
    fun π hπ => exists_monomial_of_mem_transportGroup (three_le_of_pow hj hτ)
      (PGL2_le_transportGroup_wForm hj hτ hπ)⟩

/-- Lemma 2.8(2)(c) for nonzero forms. -/
theorem lem_2_8_2_c {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (τ j : ℕ)
    (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    ∀ π ∈ PGL2 F, ∀ c : Fin 6 → F, c ≠ 0 → ∃ c' : Fin 6 → F, c' ≠ 0 ∧
      ∀ x : Option F, mult (τ + 2) (wForm τ c') (π x) = mult (τ + 2) (wForm τ c) x ∧
        (formEval (τ + 2) (wForm τ c') (π x) = 0 ↔ formEval (τ + 2) (wForm τ c) x = 0) := by
  intro π hπ c hc
  obtain ⟨L, μ, h⟩ := PGL2_le_transportGroup_wForm (F := F) hj hτ hπ
  refine ⟨L c, (LinearEquiv.map_ne_zero_iff L).2 hc, fun x => ⟨(h c x).2 hc, ?_⟩⟩
  rw [(h c x).1]
  simp

/-- Lemma 2.8(2) with part (c) restricted to nonzero `c`. -/
theorem lem_2_8_2_corrected {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (τ j : ℕ) (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    (∀ π ∈ PGammaL F, ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
        semilinearMap π scal φ '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) ∧
      (∀ π ∈ PGL2 F, ∃ scal : Option F → Fˣ,
        semilinearMap π scal (RingEquiv.refl F) '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) ∧
      ∀ π ∈ PGL2 F, ∀ c : Fin 6 → F, c ≠ 0 → ∃ c' : Fin 6 → F, c' ≠ 0 ∧
        ∀ x : Option F, mult (τ + 2) (wForm τ c') (π x) = mult (τ + 2) (wForm τ c) x ∧
          (formEval (τ + 2) (wForm τ c') (π x) = 0 ↔ formEval (τ + 2) (wForm τ c) x = 0) :=
  ⟨(lem_2_8_2_ab τ j hj hτ).1, (lem_2_8_2_ab τ j hj hτ).2, lem_2_8_2_c τ j hj hτ⟩

/-- Lemma 2.8(2), the challenge statement (multiplicities of the zeros of a nonzero form). -/
theorem lem_2_8_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (τ j : ℕ)
    (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    (∀ π ∈ PGammaL F, ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
        semilinearMap π scal φ '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) ∧
      (∀ π ∈ PGL2 F, ∃ scal : Option F → Fˣ,
        semilinearMap π scal (RingEquiv.refl F) '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) ∧
      ∀ π ∈ PGL2 F, ∀ c : Fin 6 → F, c ≠ 0 → ∃ c' : Fin 6 → F, c' ≠ 0 ∧
        ∀ x : Option F, mult (τ + 2) (wForm τ c') (π x) = mult (τ + 2) (wForm τ c) x ∧
          (formEval (τ + 2) (wForm τ c') (π x) = 0 ↔ formEval (τ + 2) (wForm τ c) x = 0) :=
  lem_2_8_2_corrected τ j hj hτ

/-- **The first version of the challenge statement `lem_2_8_2` was false**, for every field and every `τ`: part (c) with
`c = 0` forces `c' = 0`, and for the inversion `t ↦ 1/t` (an element of `PGL2 F` sending `∞` to `0`)
it would give `mult (τ+2) 0 (some 0) = mult (τ+2) 0 none`, i.e. `0 = τ + 2`. -/
theorem lem_2_8_2_false {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (τ j : ℕ)
    (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    ¬ ((∀ π ∈ PGammaL F, ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
        semilinearMap π scal φ '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) ∧
      (∀ π ∈ PGL2 F, ∃ scal : Option F → Fˣ,
        semilinearMap π scal (RingEquiv.refl F) '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) ∧
      ∀ π ∈ PGL2 F, ∀ c : Fin 6 → F, ∃ c' : Fin 6 → F, (c' = 0 ↔ c = 0) ∧
        ∀ x : Option F, mult (τ + 2) (wForm τ c') (π x) = mult (τ + 2) (wForm τ c) x ∧
          (formEval (τ + 2) (wForm τ c') (π x) = 0 ↔ formEval (τ + 2) (wForm τ c) x = 0)) := by
  rintro ⟨-, -, hc⟩
  obtain ⟨c', hc', h⟩ := hc invPerm invPerm_mem_PGL2 0
  obtain rfl : c' = 0 := hc'.2 rfl
  have := (h none).1
  simp [mult] at this

/-- The challenge statement fails over `F₂` (with `j = 2`, `τ = 4`). -/
theorem lem_2_8_2_false_F2 :
    ¬ ∀ (τ j : ℕ), 2 ≤ j → τ = 2 ^ j →
      ((∀ π ∈ PGammaL (ZMod 2), ∃ (scal : Option (ZMod 2) → (ZMod 2)ˣ) (φ : ZMod 2 ≃+* ZMod 2),
          semilinearMap π scal φ '' (evalCode (F := ZMod 2) τ : Set (Option (ZMod 2) → ZMod 2)) =
            (evalCode (F := ZMod 2) τ : Set (Option (ZMod 2) → ZMod 2))) ∧
        (∀ π ∈ PGL2 (ZMod 2), ∃ scal : Option (ZMod 2) → (ZMod 2)ˣ,
          semilinearMap π scal (RingEquiv.refl (ZMod 2)) ''
              (evalCode (F := ZMod 2) τ : Set (Option (ZMod 2) → ZMod 2)) =
            (evalCode (F := ZMod 2) τ : Set (Option (ZMod 2) → ZMod 2))) ∧
        ∀ π ∈ PGL2 (ZMod 2), ∀ c : Fin 6 → ZMod 2, ∃ c' : Fin 6 → ZMod 2, (c' = 0 ↔ c = 0) ∧
          ∀ x : Option (ZMod 2), mult (τ + 2) (wForm τ c') (π x) = mult (τ + 2) (wForm τ c) x ∧
            (formEval (τ + 2) (wForm τ c') (π x) = 0 ↔ formEval (τ + 2) (wForm τ c) x = 0)) :=
  fun h => lem_2_8_2_false 4 2 le_rfl rfl (h 4 2 le_rfl rfl)

end NMDSFourDesigns.Formal
