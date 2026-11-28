import CodingTheoryLib.research.NMDSFourDesigns.Transport
import CodingTheoryLib.research.NMDSFourDesigns.Sextic

/-!
# Lemma 3.3: zeros of members of `Ŵ_τ` and `W_σ`

`q = 2^(2e+1)`, `e ≥ 2`, `σ = 2^(e+1)`, characteristic `2`.

* `lem_3_3_1`: a nonzero member of `Ŵ_τ` (`τ ∈ {4, σ}`), a form of degree `τ + 1`, has at most `3`
  zeros counted with multiplicities capped at `2`.
* `lem_3_3_2`: a nonzero member of `W_σ` has capped zero count at most `6`, at most `6` zeros, and
  capped zero count at most `4` when `A`, `B` are not coprime as binary forms.

Reusable pieces:
* `Ŵ_τ` basics: `hatForm_eq`, `coeff_hatForm_hatExp`, `hatForm_eq_zero_iff`, `natDegree_hatForm_le`;
* transport of `Ŵ_τ` (`τ = 2^j`, `j ≥ 1`): `hatForm_transVec`, `hatForm_scaleVec`, `hatForm_revVec`
  and `PGL2_le_transportGroup_hatForm`;
* generic counting: `cappedZeros_eq_sum_zeroSet`, `cappedZeros_le_two_mul_card`,
  `card_zeroSet_le_cappedZeros`, `cappedZeros_succ_le`, `cappedZeros_X_sub_C_mul_le`;
* `cappedZeros_hatForm_le`: Lemma 3.3(1) for any `τ = 2^j` such that `x^τ = x` forces `x = 1` on
  `F^×`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

set_option linter.unusedSectionVars false

/-! ## Generic counting of zeros -/

section Counting

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

theorem mem_zeroSet_iff {d : ℕ} {f : F[X]} {x : Option F} :
    x ∈ zeroSet d f ↔ formEval d f x = 0 := by
  simp [zeroSet]

/-- Only zeros contribute to the capped zero count. -/
theorem cappedZeros_eq_sum_zeroSet {d : ℕ} {f : F[X]} (hd : f.natDegree ≤ d) :
    cappedZeros d f = ∑ x ∈ zeroSet d f, min (mult d f x) 2 := by
  unfold cappedZeros zeroSet
  refine (sum_filter_of_ne fun x _ hx => ?_).symm
  by_contra h
  exact hx (by rw [mult_eq_zero_of_formEval_ne_zero hd h]; rfl)

theorem cappedZeros_le_two_mul_card {d : ℕ} {f : F[X]} (hd : f.natDegree ≤ d) :
    cappedZeros d f ≤ 2 * (zeroSet d f).card := by
  rw [cappedZeros_eq_sum_zeroSet hd]
  calc ∑ x ∈ zeroSet d f, min (mult d f x) 2 ≤ ∑ _x ∈ zeroSet d f, 2 :=
        sum_le_sum fun x _ => min_le_right _ _
    _ = 2 * (zeroSet d f).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Each zero of a nonzero form contributes at least `1`. -/
theorem card_zeroSet_le_cappedZeros {d : ℕ} {f : F[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ d) :
    (zeroSet d f).card ≤ cappedZeros d f := by
  rw [cappedZeros_eq_sum_zeroSet hd, card_eq_sum_ones]
  refine sum_le_sum fun x hx => ?_
  have := (one_le_mult_iff hf hd x).2 (mem_zeroSet_iff.1 hx)
  omega

/-- Reading a form of degree `d` as a form of degree `d + 1` adds `1` to the multiplicity at `∞`. -/
theorem cappedZeros_succ_le {d : ℕ} {f : F[X]} (hd : f.natDegree ≤ d) :
    cappedZeros (d + 1) f ≤ cappedZeros d f + 1 := by
  unfold cappedZeros
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [mult_none, mult_some]
  have : min (d + 1 - f.natDegree) 2 ≤ min (d - f.natDegree) 2 + 1 := by omega
  omega

/-- Multiplying by a linear factor `X - r` (and raising the degree by `1`) adds at most `1`. -/
theorem cappedZeros_X_sub_C_mul_le {d : ℕ} {f : F[X]} (hf0 : f ≠ 0) (hd : f.natDegree ≤ d) (r : F) :
    cappedZeros (d + 1) ((X - C r) * f) ≤ cappedZeros d f + 1 := by
  have hne : (X - C r) * f ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) hf0
  have hdeg : ((X - C r) * f).natDegree = f.natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero r) hf0, natDegree_X_sub_C]; ring
  unfold cappedZeros
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [mult_none, mult_some, hdeg]
  have hsum : ∑ t, min (((X - C r) * f).rootMultiplicity t) 2 ≤
      ∑ t, (min (f.rootMultiplicity t) 2 + if t = r then 1 else 0) := by
    refine sum_le_sum fun t _ => ?_
    rw [rootMultiplicity_mul hne, rootMultiplicity_X_sub_C]
    split_ifs <;> omega
  rw [sum_add_distrib, sum_ite_eq'] at hsum
  simp only [mem_univ, if_true] at hsum
  have : d + 1 - (f.natDegree + 1) = d - f.natDegree := by omega
  rw [this]
  omega

end Counting

/-! ## The family `Ŵ_τ` -/

section Hat

variable {F : Type*} [Field F] [DecidableEq F]

theorem hatExp_injective {τ : ℕ} (hτ : 2 ≤ τ) : Function.Injective (hatExp τ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hatExp] at h ⊢ <;> omega

theorem hatExp_le (τ : ℕ) (i : Fin 4) : hatExp τ i ≤ τ + 1 := by
  fin_cases i <;> simp [hatExp]

theorem hatExp_rev (τ : ℕ) (i : Fin 4) : hatExp τ (Fin.rev i) = τ + 1 - hatExp τ i := by
  fin_cases i <;> simp [hatExp, Fin.rev]

theorem hatForm_eq (τ : ℕ) (c : Fin 4 → F) :
    hatForm τ c = C (c 0) + C (c 1) * X + X ^ τ * (C (c 2) + C (c 3) * X) := by
  simp [hatForm, hatExp, Fin.sum_univ_four]
  ring

theorem coeff_hatForm_hatExp {τ : ℕ} (hτ : 2 ≤ τ) (c : Fin 4 → F) (i : Fin 4) :
    (hatForm τ c).coeff (hatExp τ i) = c i := by
  simp only [hatForm, finset_sum_coeff, coeff_C_mul_X_pow, (hatExp_injective hτ).eq_iff]
  simp

theorem hatForm_injective {τ : ℕ} (hτ : 2 ≤ τ) : Function.Injective (hatForm (F := F) τ) := by
  intro c c' h
  funext i
  rw [← coeff_hatForm_hatExp hτ c i, h, coeff_hatForm_hatExp hτ]

@[simp] theorem hatForm_zero (τ : ℕ) : hatForm τ (0 : Fin 4 → F) = 0 := by simp [hatForm]

theorem hatForm_eq_zero_iff {τ : ℕ} (hτ : 2 ≤ τ) {c : Fin 4 → F} : hatForm τ c = 0 ↔ c = 0 := by
  rw [← hatForm_zero τ]
  exact (hatForm_injective hτ).eq_iff

theorem natDegree_hatForm_le (τ : ℕ) (c : Fin 4 → F) : (hatForm τ c).natDegree ≤ τ + 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (hatExp_le τ i)

/-- Coefficients of `(hatForm τ c).comp (X + C b)` (characteristic `2`, `τ` a power of `2`). -/
def hatTransVec (τ : ℕ) (b : F) (c : Fin 4 → F) : Fin 4 → F :=
  ![c 0 + c 1 * b + b ^ τ * (c 2 + c 3 * b), c 1 + b ^ τ * c 3, c 2 + c 3 * b, c 3]

/-- Coefficients of `(hatForm τ c).comp (C a * X)`. -/
def hatScaleVec (τ : ℕ) (a : F) (c : Fin 4 → F) : Fin 4 → F := fun i => a ^ hatExp τ i * c i

/-- Coefficients of `reflect (τ + 1) (hatForm τ c)`: `(a₀,a₁,b₀,b₁) ↦ (b₁,b₀,a₁,a₀)`. -/
def hatRevVec (c : Fin 4 → F) : Fin 4 → F := fun i => c (Fin.rev i)

theorem hatForm_transVec [CharP F 2] {τ j : ℕ} (hτ : τ = 2 ^ j) (b : F) (c : Fin 4 → F) :
    hatForm τ (hatTransVec τ b c) = (hatForm τ c).comp (X + C b) := by
  have hτ' : (X + C b) ^ τ = X ^ τ + C (b ^ τ) := by
    rw [hτ, C_pow]; exact add_pow_char_pow (X : F[X]) (C b) 2 j
  rw [hatForm_eq, hatForm_eq]
  simp only [add_comp, mul_comp, C_comp, X_comp, X_pow_comp]
  simp only [hatTransVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hτ']
  simp only [map_add, map_mul, map_pow]
  ring

theorem hatForm_scaleVec (τ : ℕ) (a : F) (c : Fin 4 → F) :
    hatForm τ (hatScaleVec τ a c) = (hatForm τ c).comp (C a * X) := by
  simp only [hatForm, hatScaleVec, Polynomial.sum_comp, mul_comp, C_comp, X_pow_comp, mul_pow,
    map_mul, map_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem hatForm_revVec (τ : ℕ) (c : Fin 4 → F) :
    hatForm τ (hatRevVec c) = reflect (τ + 1) (hatForm τ c) := by
  rw [hatForm, hatForm, reflect_finset_sum]
  simp only [reflect_C_mul_X_pow]
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hatRevVec, Fin.revPerm_apply]
  congr 2
  rw [revAt_le (hatExp_le τ _), hatExp_rev]
  have := hatExp_le τ i
  omega

theorem hatTransVec_hatTransVec [CharP F 2] (τ : ℕ) (b : F) (c : Fin 4 → F) :
    hatTransVec τ b (hatTransVec τ b c) = c := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  funext i
  fin_cases i <;> simp [hatTransVec]
  · linear_combination (c 1 * b + b ^ τ * c 2 + 2 * b ^ τ * c 3 * b) * h2
  · linear_combination (b ^ τ * c 3) * h2
  · linear_combination (c 3 * b) * h2

/-- `hatTransVec` as a linear involution (characteristic `2`). -/
def hatTransVecEquiv [CharP F 2] (τ : ℕ) (b : F) : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
  LinearEquiv.ofInvolutive
    { toFun := hatTransVec τ b
      map_add' := fun c c' => by funext i; fin_cases i <;> simp [hatTransVec] <;> ring
      map_smul' := fun r c => by funext i; fin_cases i <;> simp [hatTransVec] <;> ring }
    (hatTransVec_hatTransVec τ b)

@[simp] theorem hatTransVecEquiv_apply [CharP F 2] (τ : ℕ) (b : F) (c : Fin 4 → F) :
    hatTransVecEquiv τ b c = hatTransVec τ b c := rfl

/-- `hatScaleVec` as a linear equivalence. -/
def hatScaleVecEquiv (τ : ℕ) (a : Fˣ) : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) where
  toFun := hatScaleVec τ (a : F)
  invFun := hatScaleVec τ ((a⁻¹ : Fˣ) : F)
  map_add' c c' := by funext i; simp [hatScaleVec, mul_add]
  map_smul' r c := by funext i; simp [hatScaleVec]; ring
  left_inv c := by funext i; simp [hatScaleVec]
  right_inv c := by funext i; simp [hatScaleVec]

@[simp] theorem hatScaleVecEquiv_apply (τ : ℕ) (a : Fˣ) (c : Fin 4 → F) :
    hatScaleVecEquiv τ a c = hatScaleVec τ (a : F) c := rfl

/-- `hatRevVec` as a linear involution. -/
def hatRevVecEquiv : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
  LinearEquiv.ofInvolutive
    { toFun := hatRevVec
      map_add' := fun c c' => rfl
      map_smul' := fun r c => rfl }
    (fun c => by funext i; simp [hatRevVec])

@[simp] theorem hatRevVecEquiv_apply (c : Fin 4 → F) : hatRevVecEquiv c = hatRevVec c := rfl

theorem transPerm_mem_transportGroup_hatForm [CharP F 2] {τ j : ℕ} (hτ : τ = 2 ^ j) (b : F) :
    transPerm b ∈ transportGroup (τ + 1) (hatForm (F := F) τ) :=
  mem_transportGroup_of_pullback _ (hatTransVecEquiv τ b) 1
    (fun c y => by
      rw [hatTransVecEquiv_apply, hatForm_transVec hτ,
        formEval_comp_X_add_C (natDegree_hatForm_le τ c)]
      simp)
    (fun c _ y => by rw [hatTransVecEquiv_apply, hatForm_transVec hτ, mult_comp_X_add_C])

theorem scalePerm_mem_transportGroup_hatForm (τ : ℕ) (a : Fˣ) :
    scalePerm a ∈ transportGroup (τ + 1) (hatForm (F := F) τ) :=
  mem_transportGroup_of_pullback _ (hatScaleVecEquiv τ a) (scaleFactor (τ + 1) a)
    (fun c y => by
      rw [hatScaleVecEquiv_apply, hatForm_scaleVec,
        formEval_comp_C_mul_X (natDegree_hatForm_le τ c)])
    (fun c _ y => by rw [hatScaleVecEquiv_apply, hatForm_scaleVec, mult_comp_C_mul_X])

theorem invPerm_mem_transportGroup_hatForm {τ : ℕ} (hτ : 2 ≤ τ) :
    invPerm ∈ transportGroup (τ + 1) (hatForm (F := F) τ) :=
  mem_transportGroup_of_pullback _ hatRevVecEquiv (invFactor (τ + 1))
    (fun c y => by
      rw [hatRevVecEquiv_apply, hatForm_revVec, formEval_reflect (natDegree_hatForm_le τ c)])
    (fun c hc y => by
      rw [hatRevVecEquiv_apply, hatForm_revVec,
        mult_reflect (natDegree_hatForm_le τ c) (mt (hatForm_eq_zero_iff hτ).1 hc)])

/-- `PGL(2,F)` moves members of `Ŵ_τ` (`τ = 2^j`, `j ≥ 1`, characteristic `2`) by linear changes
of coefficients. -/
theorem PGL2_le_transportGroup_hatForm [CharP F 2] {τ j : ℕ} (hj : 1 ≤ j) (hτ : τ = 2 ^ j) :
    PGL2 F ≤ transportGroup (τ + 1) (hatForm (F := F) τ) := by
  have h2 : 2 ≤ τ := by
    rw [hτ]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  exact PGL2_le_of_elementary _ (transPerm_mem_transportGroup_hatForm hτ)
    (scalePerm_mem_transportGroup_hatForm τ) (invPerm_mem_transportGroup_hatForm h2)

end Hat

/-! ## Lemma 3.3(1) -/

section Part1

variable {F : Type*} [Field F] [DecidableEq F]

/-- A root multiplicity is at most `1` where the derivative does not vanish. -/
theorem rootMultiplicity_le_one_of_derivative {f : F[X]} (hf : f ≠ 0) {t : F}
    (h : (derivative f).eval t ≠ 0) : f.rootMultiplicity t ≤ 1 := by
  by_contra h'
  exact h ((one_lt_rootMultiplicity_iff_isRoot hf).1 (by omega)).2

theorem pow_two_pow_mul_eq_self {x : F} {a : ℕ} (h : x ^ 2 ^ a = x) (k : ℕ) :
    x ^ 2 ^ (a * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul x (2 ^ (a * k)) (2 ^ a), ih, h]

variable [Fintype F]

/-- `t ↦ t^τ` has no fixed point in `F^×` other than `1`, for `τ = 2^a` with `a ∈ {2, e + 1}`. -/
theorem eq_one_of_pow_two_pow_eq_self (e : ℕ) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {a : ℕ}
    (ha : a = 2 ∨ a = e + 1) {x : F} (hx0 : x ≠ 0) (h : x ^ 2 ^ a = x) : x = 1 := by
  have h1 : x ^ 2 ^ (2 * e + 2) = x := by
    rcases ha with rfl | rfl
    · rw [show 2 * e + 2 = 2 * (e + 1) by ring]; exact pow_two_pow_mul_eq_self h _
    · rw [show 2 * e + 2 = (e + 1) * 2 by ring]; exact pow_two_pow_mul_eq_self h _
  have h2 : x ^ 2 ^ (2 * e + 2) = x ^ 2 := by
    rw [pow_succ, pow_mul, pow_card_of_card (2 * e + 1) hq]
  rw [h2, pow_two] at h1
  exact mul_left_cancel₀ hx0 (by rw [h1, mul_one])

/-- The normal form `a t + b t^τ` (zeros at `0` and `∞`) has capped zero count at most `3`. -/
theorem cappedZeros_normal [CharP F 2] {τ j : ℕ} (hj : 1 ≤ j) (hτ : τ = 2 ^ j)
    (hinj : ∀ x : F, x ≠ 0 → x ^ τ = x → x = 1) {a b : F} (hab : ¬ (a = 0 ∧ b = 0)) :
    cappedZeros (τ + 1) (C a * X + C b * X ^ τ) ≤ 3 := by
  have h2τ : 2 ≤ τ := by
    rw [hτ]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  set f : F[X] := C a * X + C b * X ^ τ with hfdef
  have hτF : ((τ : ℕ) : F) = 0 := by
    rw [hτ, Nat.cast_pow, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_pow (by omega)]
  have hder : derivative f = C a := by
    rw [hfdef, derivative_add, derivative_C_mul_X, derivative_C_mul_X_pow, hτF, mul_zero, C_0,
      zero_mul, add_zero]
  have heval : ∀ t, f.eval t = a * t + b * t ^ τ := fun t => by simp [hfdef]
  have hcoeff : f.coeff τ = b := by
    rw [hfdef, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, if_pos rfl, if_neg (by omega), zero_add]
  have hf0 : f ≠ 0 := by
    intro h
    have hb : b = 0 := by rw [← hcoeff, h, coeff_zero]
    have ha : a = 0 := by
      have := congrArg (fun p => p.coeff 1) h
      simp only [hfdef, coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, if_true, coeff_zero] at this
      rwa [if_neg (by omega), add_zero] at this
    exact hab ⟨ha, hb⟩
  unfold cappedZeros
  rw [Fintype.sum_option]
  simp only [mult_none, mult_some]
  by_cases hb : b = 0
  · -- `f = a t`: multiplicity `τ` at `∞`, simple zero at `0`
    have ha : a ≠ 0 := fun ha => hab ⟨ha, hb⟩
    have hsum : ∑ t, min (f.rootMultiplicity t) 2 ≤ 1 := by
      rw [sum_eq_single (0 : F)]
      · have := rootMultiplicity_le_one_of_derivative hf0 (t := 0) (by rw [hder, eval_C]; exact ha)
        omega
      · intro t _ ht
        rw [rootMultiplicity_eq_zero (by rw [IsRoot.def, heval, hb]; simp [ha, ht])]
        rfl
      · simp
    have : min (τ + 1 - f.natDegree) 2 ≤ 2 := min_le_right _ _
    omega
  · -- `b ≠ 0`: simple zero at `∞`
    have hdeg : τ ≤ f.natDegree := le_natDegree_of_ne_zero (by rw [hcoeff]; exact hb)
    have hnone : min (τ + 1 - f.natDegree) 2 ≤ 1 := by omega
    by_cases ha : a = 0
    · -- `f = b t^τ`: only the zero `0`, capped at `2`
      have hsum : ∑ t, min (f.rootMultiplicity t) 2 ≤ 2 := by
        rw [sum_eq_single (0 : F)]
        · exact min_le_right _ _
        · intro t _ ht
          rw [rootMultiplicity_eq_zero (by rw [IsRoot.def, heval, ha]; simp [hb, ht])]
          rfl
        · simp
      omega
    · -- `a, b ≠ 0`: simple zeros, at `0` and at most one more
      have hsimple : ∀ t, f.rootMultiplicity t ≤ 1 := fun t =>
        rootMultiplicity_le_one_of_derivative hf0 (by rw [hder, eval_C]; exact ha)
      have hsum : ∑ t, min (f.rootMultiplicity t) 2 ≤ (univ.filter fun t => f.eval t = 0).card := by
        rw [card_eq_sum_ones, sum_filter]
        refine sum_le_sum fun t _ => ?_
        split_ifs with ht
        · have := hsimple t; omega
        · rw [rootMultiplicity_eq_zero ht]; rfl
      have hone : (univ.filter fun t => t ≠ 0 ∧ f.eval t = 0).card ≤ 1 := by
        rw [card_le_one]
        intro s hs t ht
        simp only [mem_filter, mem_univ, true_and, heval] at hs ht
        have hs' : s ^ τ = -(a / b) * s := by
          field_simp; linear_combination hs.2
        have ht' : t ^ τ = -(a / b) * t := by
          field_simp; linear_combination ht.2
        have hab' : -(a / b) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hb)
        have hx : (s / t) ^ τ = s / t := by
          rw [div_pow, hs', ht', mul_div_mul_left _ _ hab']
        have := hinj (s / t) (div_ne_zero hs.1 ht.1) hx
        rwa [div_eq_one_iff_eq ht.1] at this
      have hsub : (univ.filter fun t => f.eval t = 0) ⊆
          insert 0 (univ.filter fun t => t ≠ 0 ∧ f.eval t = 0) := by
        intro t ht
        rw [mem_insert, mem_filter]
        by_cases h0 : t = 0
        · exact Or.inl h0
        · exact Or.inr ⟨mem_univ _, h0, (mem_filter.1 ht).2⟩
      have hcard := (card_le_card hsub).trans (card_insert_le _ _)
      omega

/-- Lemma 3.3(1) for `τ = 2^j` (`j ≥ 1`), provided `t ↦ t^τ` fixes only `1` in `F^×`. -/
theorem cappedZeros_hatForm_le [CharP F 2] {τ j : ℕ} (hj : 1 ≤ j) (hτ : τ = 2 ^ j)
    (hinj : ∀ x : F, x ≠ 0 → x ^ τ = x → x = 1) {c : Fin 4 → F} (hc : c ≠ 0) :
    cappedZeros (τ + 1) (hatForm τ c) ≤ 3 := by
  have h2τ : 2 ≤ τ := by
    rw [hτ]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  by_cases hcard : (zeroSet (τ + 1) (hatForm τ c)).card ≤ 1
  · have := cappedZeros_le_two_mul_card (natDegree_hatForm_le τ c)
    omega
  push_neg at hcard
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hcard
  obtain ⟨π, hπ, hπx, hπy⟩ := exists_PGL2_to_none_zero hxy
  obtain ⟨L, hL⟩ := transportGroup_zeroSet (PGL2_le_transportGroup_hatForm hj hτ hπ)
  obtain ⟨hZ, hcz⟩ := hL c
  have hc' : L c ≠ 0 := (LinearEquiv.map_ne_zero_iff L).2 hc
  rw [← (hcz hc).2]
  have hnone : (none : Option F) ∈ zeroSet (τ + 1) (hatForm τ (L c)) := by
    rw [← hZ, ← hπx]; exact mem_map_of_mem _ hx
  have hzero : some (0 : F) ∈ zeroSet (τ + 1) (hatForm τ (L c)) := by
    rw [← hZ, ← hπy]; exact mem_map_of_mem _ hy
  rw [mem_zeroSet_iff, formEval_none] at hnone
  rw [mem_zeroSet_iff, formEval_some] at hzero
  have h3 : L c 3 = 0 := by
    rw [← coeff_hatForm_hatExp h2τ (L c) 3]; exact hnone
  have h0 : L c 0 = 0 := by
    rw [← coeff_hatForm_hatExp h2τ (L c) 0]
    simpa [hatExp, coeff_zero_eq_eval_zero] using hzero
  have hQ : hatForm τ (L c) = C (L c 1) * X + C (L c 2) * X ^ τ := by
    rw [hatForm_eq, h0, h3]; simp only [map_zero]; ring
  rw [hQ]
  refine cappedZeros_normal hj hτ hinj fun h => hc' ?_
  funext i
  fin_cases i
  exacts [h0, h.1, h.2, h3]

end Part1

theorem lem_3_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (τ : ℕ) (hτ : τ = 4 ∨ τ = 2 ^ (e + 1))
    (c : Fin 4 → F) (hc : c ≠ 0) :
    cappedZeros (τ + 1) (hatForm τ c) ≤ 3 := by
  obtain ⟨a, ha, hτa⟩ : ∃ a, (a = 2 ∨ a = e + 1) ∧ τ = 2 ^ a := by
    rcases hτ with h | h
    · exact ⟨2, Or.inl rfl, by rw [h]; norm_num⟩
    · exact ⟨e + 1, Or.inr rfl, h⟩
  have ha1 : 1 ≤ a := by omega
  exact cappedZeros_hatForm_le ha1 hτa
    (fun x hx0 hx => eq_one_of_pow_two_pow_eq_self e hq ha hx0 (hτa ▸ hx)) hc

/-! ## Lemma 3.3(2) -/

section Part2

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]

omit [DecidableEq F] [Fintype F] [CharP F 2] in
/-- A multiple of degree `≤ 2` of a polynomial `z` of degree `≥ 2` is a scalar multiple of `z`. -/
theorem exists_C_mul_of_dvd {z A : F[X]} (hz : 2 ≤ z.natDegree) (hA : A.natDegree ≤ 2) (h : z ∣ A) :
    ∃ α : F, A = C α * z := by
  obtain ⟨w, rfl⟩ := h
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [natDegree_mul hz0 hw] at hA
  have hw0 : w.natDegree = 0 := by omega
  refine ⟨w.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hw0]
  ring

/-- Lemma 3.3(2), coprime case: by Lemma 3.1 the capped multiplicities of `P` are multiplicities of
the sextic `G`. -/
theorem cappedZeros_wForm_le_six_of_coprime (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c : Fin 6 → F} (hc : FormsCoprime c) :
    cappedZeros (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ≤ 6 := by
  obtain ⟨-, hmult, -⟩ := lem_3_1 e he hq c hc
  rw [cappedZeros_eq_sum_zeroSet (natDegree_wForm_le _ c)]
  calc ∑ x ∈ zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c),
        min (mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x) 2
      = ∑ x ∈ zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c),
          mult 6 (sextic (2 ^ (e + 1)) c) x :=
        sum_congr rfl fun x hx => (hmult x (mem_zeroSet_iff.1 hx)).symm
    _ ≤ ∑ x, mult 6 (sextic (2 ^ (e + 1)) c) x := sum_le_sum_of_subset (subset_univ _)
    _ ≤ 6 := sum_mult_le (natDegree_sextic_le _ c)

/-- Lemma 3.3(2), non-coprime case. -/
theorem cappedZeros_wForm_le_four (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    {c : Fin 6 → F} (hc : c ≠ 0) (hnc : ¬ FormsCoprime c) :
    cappedZeros (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ≤ 4 := by
  set σ := 2 ^ (e + 1) with hσ
  have hσ3 : 3 ≤ σ := three_le_of_pow (by omega : 2 ≤ e + 1) hσ
  have hP0 : wForm σ c ≠ 0 := mt (wForm_eq_zero_iff hσ3).1 hc
  have hinj : ∀ x : F, x ≠ 0 → x ^ σ = x → x = 1 := fun x hx0 hx =>
    eq_one_of_pow_two_pow_eq_self e hq (Or.inr rfl) hx0 hx
  have hpart1 : ∀ c4 : Fin 4 → F, c4 ≠ 0 → cappedZeros (σ + 1) (hatForm σ c4) ≤ 3 := fun c4 h =>
    cappedZeros_hatForm_le (by omega : 1 ≤ e + 1) hσ hinj h
  unfold FormsCoprime at hnc
  by_cases h25 : c 2 = 0 ∧ c 5 = 0
  · -- Case I: `a₂ = b₂ = 0`, so `P ∈ Ŵ_σ`
    have hPQ : wForm σ c = hatForm σ ![c 0, c 1, c 3, c 4] := by
      rw [wForm_eq, hatForm_eq]
      simp [partA, partB, h25.1, h25.2]
    have hc4 : (![c 0, c 1, c 3, c 4] : Fin 4 → F) ≠ 0 := fun h =>
      hP0 (by rw [hPQ, h, hatForm_zero])
    rw [hPQ, show σ + 2 = σ + 1 + 1 by ring]
    have := cappedZeros_succ_le (natDegree_hatForm_le σ ![c 0, c 1, c 3, c 4])
    have := hpart1 _ hc4
    omega
  have hnc' : ¬ IsCoprime (partA c) (partB c) := fun h => hnc ⟨h, not_and_or.1 h25⟩
  by_cases hr : ∃ r, (partA c).eval r = 0 ∧ (partB c).eval r = 0
  · -- Case II: a common root `r`, so `P = (X - r) Q` with `Q ∈ Ŵ_σ`
    obtain ⟨r, hAr, hBr⟩ := hr
    have hα : (partA c /ₘ (X - C r)).natDegree ≤ 1 := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]
      have := natDegree_partA_le c; omega
    have hβ : (partB c /ₘ (X - C r)).natDegree ≤ 1 := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]
      have := natDegree_partB_le c; omega
    have hA : (X - C r) * (partA c /ₘ (X - C r)) = partA c := mul_divByMonic_eq_iff_isRoot.2 hAr
    have hB : (X - C r) * (partB c /ₘ (X - C r)) = partB c := mul_divByMonic_eq_iff_isRoot.2 hBr
    generalize partA c /ₘ (X - C r) = α at hα hA
    generalize partB c /ₘ (X - C r) = β at hβ hB
    have hQ : hatForm σ ![α.coeff 0, α.coeff 1, β.coeff 0, β.coeff 1] = α + X ^ σ * β := by
      rw [hatForm_eq]
      conv_rhs => rw [eq_X_add_C_of_natDegree_le_one hα, eq_X_add_C_of_natDegree_le_one hβ]
      simp
      ring
    have hP : wForm σ c = (X - C r) * hatForm σ ![α.coeff 0, α.coeff 1, β.coeff 0, β.coeff 1] := by
      rw [hQ, wForm_eq, ← hA, ← hB]; ring
    have hQ0 : hatForm σ ![α.coeff 0, α.coeff 1, β.coeff 0, β.coeff 1] ≠ 0 := fun h =>
      hP0 (by rw [hP, h, mul_zero])
    have hc4 : (![α.coeff 0, α.coeff 1, β.coeff 0, β.coeff 1] : Fin 4 → F) ≠ 0 := fun h =>
      hQ0 (by rw [h, hatForm_zero])
    rw [hP, show σ + 2 = σ + 1 + 1 by ring]
    have := cappedZeros_X_sub_C_mul_le hQ0 (natDegree_hatForm_le σ _) r
    have := hpart1 _ hc4
    omega
  · -- Case III: `A`, `B` are multiples of a rootless quadratic `z`; `P` has at most one zero
    push_neg at hr
    have hAB : ¬ (partA c = 0 ∧ partB c = 0) := by
      rintro ⟨hA, hB⟩; apply hP0; rw [wForm_eq, hA, hB]; ring
    obtain ⟨z, hzp, hzA, hzB⟩ : ∃ z, Prime z ∧ z ∣ partA c ∧ z ∣ partB c := by
      by_contra h
      push_neg at h
      exact hnc' (isCoprime_of_prime_dvd hAB h)
    have hzroot : ∀ t, z.eval t ≠ 0 := by
      intro t ht
      obtain ⟨u, hu⟩ := hzA
      obtain ⟨v, hv⟩ := hzB
      exact hr t (by rw [hu, eval_mul, ht, zero_mul]) (by rw [hv, eval_mul, ht, zero_mul])
    have hz0 : z ≠ 0 := hzp.ne_zero
    have hz2 : 2 ≤ z.natDegree := by
      have hdeg := degree_eq_natDegree hz0
      by_contra hlt
      push_neg at hlt
      rcases (show z.natDegree = 0 ∨ z.natDegree = 1 by omega) with h | h
      · apply hzp.not_unit
        rw [isUnit_iff_degree_eq_zero, hdeg, h]
        norm_num
      · obtain ⟨t, ht⟩ := exists_root_of_degree_eq_one (by rw [hdeg, h]; norm_num)
        exact hzroot t ht
    have hzdeg : z.natDegree ≤ 2 := by
      by_cases hA0 : partA c = 0
      · have hB0 : partB c ≠ 0 := fun h => hAB ⟨hA0, h⟩
        exact (natDegree_le_of_dvd hzB hB0).trans (natDegree_partB_le c)
      · exact (natDegree_le_of_dvd hzA hA0).trans (natDegree_partA_le c)
    have hz2c : z.coeff 2 ≠ 0 := by
      have : z.natDegree = 2 := by omega
      rw [← this]; exact mt leadingCoeff_eq_zero.1 hz0
    obtain ⟨α, hA⟩ := exists_C_mul_of_dvd hz2 (natDegree_partA_le c) hzA
    obtain ⟨β, hB⟩ := exists_C_mul_of_dvd hz2 (natDegree_partB_le c) hzB
    have hPz : wForm σ c = z * (C α + C β * X ^ σ) := by
      rw [wForm_eq, hA, hB]; ring
    have hc5 : c 5 = β * z.coeff 2 := by
      rw [← coeff_partB_two c, hB, coeff_C_mul]
    have hαβ : ¬ (α = 0 ∧ β = 0) := by
      rintro ⟨rfl, rfl⟩; apply hP0; rw [hPz]; simp
    have key : ∀ t : F, formEval (σ + 2) (wForm σ c) (some t) = 0 → α + β * t ^ σ = 0 := by
      intro t ht
      rw [formEval_some, hPz, eval_mul] at ht
      simpa [hzroot t] using ht
    have hnone : formEval (σ + 2) (wForm σ c) none = 0 → β = 0 := by
      intro h
      rw [formEval_none, coeff_wForm_top hσ3, hc5] at h
      exact (mul_eq_zero.1 h).resolve_right hz2c
    have hfrob := (lem_2_5_field e he hq).1
    have hcard : (zeroSet (σ + 2) (wForm σ c)).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      rw [mem_zeroSet_iff] at hx hy
      rcases x with _ | s <;> rcases y with _ | t
      · rfl
      · exfalso
        have hβ := hnone hx
        have := key t hy
        rw [hβ, zero_mul, add_zero] at this
        exact hαβ ⟨this, hβ⟩
      · exfalso
        have hβ := hnone hy
        have := key s hx
        rw [hβ, zero_mul, add_zero] at this
        exact hαβ ⟨this, hβ⟩
      · have hs := key s hx
        have ht := key t hy
        by_cases hβ : β = 0
        · exfalso
          rw [hβ, zero_mul, add_zero] at hs
          exact hαβ ⟨hs, hβ⟩
        · have hst : s ^ σ = t ^ σ := by
            have : β * (s ^ σ - t ^ σ) = 0 := by linear_combination hs - ht
            exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hβ)
          have : s = t := by
            calc s = (s ^ σ) ^ 2 ^ e := ((hfrob s).1).symm
              _ = (t ^ σ) ^ 2 ^ e := by rw [hst]
              _ = t := (hfrob t).1
          rw [this]
    have := cappedZeros_le_two_mul_card (natDegree_wForm_le σ c)
    omega

end Part2

theorem lem_3_3_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : Fin 6 → F) (hc : c ≠ 0) :
    cappedZeros (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ≤ 6 ∧
      (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card ≤ 6 ∧
      (¬ FormsCoprime c → cappedZeros (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ≤ 4) := by
  have hσ3 : 3 ≤ 2 ^ (e + 1) := three_le_of_pow (by omega : 2 ≤ e + 1) rfl
  have hP0 : wForm (2 ^ (e + 1)) c ≠ 0 := mt (wForm_eq_zero_iff hσ3).1 hc
  have h6 : cappedZeros (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ≤ 6 := by
    by_cases hcop : FormsCoprime c
    · exact cappedZeros_wForm_le_six_of_coprime e he hq hcop
    · exact (cappedZeros_wForm_le_four e he hq hc hcop).trans (by norm_num)
  exact ⟨h6, (card_zeroSet_le_cappedZeros hP0 (natDegree_wForm_le _ c)).trans h6,
    fun hnc => cappedZeros_wForm_le_four e he hq hc hnc⟩

end NMDSFourDesigns.Formal
