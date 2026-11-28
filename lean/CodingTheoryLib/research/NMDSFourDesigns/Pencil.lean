import CodingTheoryLib.research.NMDSFourDesigns.Zeros
import CodingTheoryLib.research.NMDSFourDesigns.ZeroSets

/-!
# Proposition 3.5: the pencil `Λ_T` through a 4-set

`q = 2^(2e+1)`, `e ≥ 2`, `s = 2^e`, `σ = 2^(e+1)`, characteristic `2`. For a 4-set `T`,
`Λ_T = vanishing σ T` has dimension `2` (Prop. 3.4); fix a basis `p, q` (`Pencil.Setup`).

* Tangency at `x` of a member vanishing at `x` is the vanishing of the linear functional
  `tanF σ c x` (`a₁ + b₁ t^σ` at `t`, `b₁` at `∞`), by Lemma 2.8(1) (`Pencil.two_le_mult_iff`).
* Step 1 (`Pencil.step1`): `∑ min(m,2) = #zeros + #tangencies`, Lemma 3.3(2) and Cor. 3.2.
* Step 2 (`Pencil.not_two_tanF`): two tangencies force `a₁ = b₁ = 0`; then `P(t) = Ṽ(t^s)²` for
  `Ṽ ∈ Ŵ_σ` (`Pencil.hatV_sq`), and `t ↦ t^s` is a bijection, so `Ṽ` would have four zeros,
  contrary to Lemma 3.3(1).
* Step 3: the kernel of `tanF · x` on `Λ_T` is spanned by `Pencil.kerVec x`, whose zero set is
  `T ∪ {u_x}` (`Pencil.kerVec_zeroSet`); `U_a = ⋃ₓ {u_x}` has four elements (`Pencil.card_Ua`).
* Step 4: with the Wronskian `W = P₀'P₁ + P₀P₁'` (`Pencil.wr`, a function on `PG(1,F)`), `U_b` is
  the set of zeros of `W` off `T`, and `W(x) = Ṽ(x^s)²` for an explicit `Ṽ ∈ W_σ`
  (`Pencil.wrv_sq`, no normalisation of `T` needed); Lemma 3.3(2) gives `|U_b| ≤ 2`, and the parity of
  `q - 3 = 2N₆ + |U_a| + |U_b|` (equation (3)) gives `|U_b| = 1`.
* `prop_3_5_N5`: from `eq_3_1_members`, `eq_3_1` and `N₅ = 5`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

set_option linter.unusedSectionVars false

namespace Pencil

section Lin

variable {F : Type*} [Field F] [DecidableEq F]

theorem codeword_add_smul (τ : ℕ) (a b : F) (c c' : Fin 6 → F) (x : Option F) :
    codeword τ (a • c + b • c') x = a * codeword τ c x + b * codeword τ c' x := by
  simp only [codeword, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem codeword_smul (τ : ℕ) (a : F) (c : Fin 6 → F) (x : Option F) :
    codeword τ (a • c) x = a * codeword τ c x := by
  simp only [codeword, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The tangency functional at a point: `P'(t) = a₁ + b₁ t^σ` at a finite point, `b₁` at `∞`. -/
def tanF (σ : ℕ) (c : Fin 6 → F) : Option F → F
  | some t => c 1 + c 4 * t ^ σ
  | none => c 4

theorem tanF_add_smul (σ : ℕ) (a b : F) (c c' : Fin 6 → F) (x : Option F) :
    tanF σ (a • c + b • c') x = a * tanF σ c x + b * tanF σ c' x := by
  cases x <;> simp [tanF] <;> ring

theorem tanF_smul (σ : ℕ) (a : F) (c : Fin 6 → F) (x : Option F) :
    tanF σ (a • c) x = a * tanF σ c x := by
  cases x <;> simp [tanF] <;> ring

end Lin

section Fin

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

theorem mem_vanishing' {τ : ℕ} {S : Finset (Option F)} {c : Fin 6 → F} :
    c ∈ vanishing τ S ↔ ∀ x ∈ S, codeword τ c x = 0 := Iff.rfl

theorem vanishing_anti {τ : ℕ} {S S' : Finset (Option F)} (h : S ⊆ S') :
    vanishing (F := F) τ S' ≤ vanishing τ S := fun _ hc x hx => hc x (h hx)

/-- In a line, every vector is a multiple of a given nonzero one. -/
theorem eq_smul_of_finrank_one {W : Submodule F (Fin 6 → F)} (h : Module.finrank F W = 1)
    {v w : Fin 6 → F} (hv : v ∈ W) (hv0 : v ≠ 0) (hw : w ∈ W) : ∃ a : F, w = a • v := by
  have hv0' : (⟨v, hv⟩ : W) ≠ 0 := fun h' => hv0 (congrArg Subtype.val h')
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hv0').1 h ⟨w, hw⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

theorem exists_ne_zero_of_finrank_pos {W : Submodule F (Fin 6 → F)} (h : 0 < Module.finrank F W) :
    ∃ v ∈ W, v ≠ 0 := by
  by_contra hne
  push_neg at hne
  have : W = ⊥ := (Submodule.eq_bot_iff W).2 hne
  rw [this, finrank_bot] at h
  exact lt_irrefl 0 h

end Fin

section Tangent

variable {F : Type*} [Field F] [DecidableEq F]

theorem sigma_ge (e : ℕ) (he : 2 ≤ e) : 3 ≤ 2 ^ (e + 1) := three_le_of_pow (by omega) rfl

theorem codeword_eq (e : ℕ) (he : 2 ≤ e) (c : Fin 6 → F) (x : Option F) :
    codeword (2 ^ (e + 1)) c x = formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x := by
  rw [codeword_eq_formEval (sigma_ge e he)]

variable [CharP F 2]

/-- For a member vanishing at `x`, tangency at `x` is the vanishing of the tangency functional. -/
theorem two_le_mult_iff (e : ℕ) (he : 2 ≤ e) {c : Fin 6 → F} (hc : c ≠ 0) {x : Option F}
    (hx : codeword (2 ^ (e + 1)) c x = 0) :
    2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x ↔ tanF (2 ^ (e + 1)) c x = 0 := by
  have hσ := sigma_ge e he
  have hP : wForm (2 ^ (e + 1)) c ≠ 0 := mt (wForm_eq_zero_iff hσ).1 hc
  have hdeg := natDegree_wForm_le (2 ^ (e + 1)) c
  rw [codeword_eq e he] at hx
  cases x with
  | none =>
    simp only [formEval_none, coeff_wForm_top hσ] at hx
    have h4 : (wForm (2 ^ (e + 1)) c).coeff (2 ^ (e + 1) + 1) = c 4 :=
      (coeff_wForm_add hσ c 1).trans (by simp [partB])
    simp only [mult_none, tanF]
    constructor
    · intro h
      rw [← h4]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro h
      have : (wForm (2 ^ (e + 1)) c).natDegree ≤ 2 ^ (e + 1) := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        have hN' : N = 2 ^ (e + 1) + 1 ∨ N = 2 ^ (e + 1) + 2 ∨ 2 ^ (e + 1) + 2 < N := by
          have : 2 ^ (e + 1) < N := by exact_mod_cast hN
          omega
        rcases hN' with rfl | rfl | hN'
        · rw [h4, h]
        · rw [coeff_wForm_top hσ, hx]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hN')
      omega
  | some t =>
    simp only [formEval_some] at hx
    simp only [mult_some, tanF]
    rw [show (2 ≤ (wForm (2 ^ (e + 1)) c).rootMultiplicity t ↔
        1 < (wForm (2 ^ (e + 1)) c).rootMultiplicity t) from Iff.rfl,
      one_lt_rootMultiplicity_iff_isRoot hP]
    simp [IsRoot, hx, eval_derivative_wForm]

end Tangent
section Sqrt

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]

set_option hygiene false in
local notation "σ" => 2 ^ (e + 1)

theorem sqrt_sq (e : ℕ) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (a : F) :
    (a ^ 2 ^ (2 * e)) ^ 2 = a := by
  rw [← pow_mul, ← pow_succ, pow_card_of_card (2 * e + 1) hq]

theorem sqrt_eq_zero (e : ℕ) (a : F) : a ^ 2 ^ (2 * e) = 0 ↔ a = 0 :=
  pow_eq_zero_iff (by positivity)

/-- The point map `t ↦ t^s` of `PG(1,F)`. -/
def sPt (e : ℕ) : Option F → Option F := Option.map (· ^ 2 ^ e)

theorem sPt_injective (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    Function.Injective (sPt (F := F) e) := by
  apply Option.map_injective
  intro a b h
  have h1 := ((lem_2_5_field e he hq).1 a).2.1
  have h2 := ((lem_2_5_field e he hq).1 b).2.1
  simp only at h
  rw [← h1, ← h2, h]

theorem pow_sigma_injective (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    Function.Injective (fun t : F => t ^ σ) := by
  intro a b h
  have h1 := ((lem_2_5_field e he hq).1 a).1
  have h2 := ((lem_2_5_field e he hq).1 b).1
  simp only at h
  rw [← h1, ← h2, h]

/-- The coefficients of `Ṽ ∈ Ŵ_σ` with `Ṽ(t^s)² = P(t)` when `a₁ = b₁ = 0`. -/
def hatV (e : ℕ) (c : Fin 6 → F) : Fin 4 → F :=
  ![c 0 ^ 2 ^ (2 * e), c 3 ^ 2 ^ (2 * e), c 2 ^ 2 ^ (2 * e), c 5 ^ 2 ^ (2 * e)]

theorem hatV_sq (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : Fin 6 → F)
    (hc1 : c 1 = 0) (hc4 : c 4 = 0) (x : Option F) :
    (formEval (σ + 1) (hatForm σ (hatV e c)) (sPt e x)) ^ 2 = codeword σ c x := by
  cases x with
  | none =>
    simp only [sPt, Option.map_none, formEval_none]
    have : (hatForm σ (hatV e c)).coeff (σ + 1) = hatV e c 3 :=
      coeff_hatForm_hatExp (by have := sigma_ge e he; omega) _ 3
    rw [this]
    simp [hatV, sqrt_sq e hq]
  | some t =>
    simp only [sPt, Option.map_some, formEval_some]
    rw [hatForm_eq]
    have hy := ((lem_2_5_field e he hq).1 t).2.1
    have hy2 : (t ^ 2 ^ e) ^ 2 = t ^ σ := by rw [← pow_mul, ← pow_succ]
    simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow, hy]
    simp only [CharTwo.add_sq, mul_pow, hy2, hatV, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sqrt_sq e hq]
    simp [codeword, column, Fin.sum_univ_six, wExp, hc1, hc4]
    ring

theorem card_zeroSet_le_three (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    {c : Fin 6 → F} (hc : c ≠ 0) (hc1 : c 1 = 0) (hc4 : c 4 = 0) :
    (zeroSet (σ + 2) (wForm σ c)).card ≤ 3 := by
  have hh : hatV e c ≠ 0 := by
    intro h0
    apply hc
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    have e2 := congrFun h0 2
    have e3 := congrFun h0 3
    simp only [hatV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
      sqrt_eq_zero] at e0 e1 e2 e3
    funext i
    fin_cases i
    exacts [e0, hc1, e2, e1, hc4, e3]
  have hσ2 : 2 ≤ σ := by have := sigma_ge e he; omega
  have hH : hatForm σ (hatV e c) ≠ 0 := mt (hatForm_eq_zero_iff hσ2).1 hh
  have hmap : (zeroSet (σ + 2) (wForm σ c)).map ⟨sPt e, sPt_injective e he hq⟩ ⊆
      zeroSet (σ + 1) (hatForm σ (hatV e c)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    rw [mem_zeroSet_iff] at hx ⊢
    have := hatV_sq e he hq c hc1 hc4 x
    rw [codeword_eq e he, hx] at this
    exact (pow_eq_zero_iff two_ne_zero).1 this
  calc (zeroSet (σ + 2) (wForm σ c)).card
      = ((zeroSet (σ + 2) (wForm σ c)).map ⟨sPt e, sPt_injective e he hq⟩).card := (card_map _).symm
    _ ≤ (zeroSet (σ + 1) (hatForm σ (hatV e c))).card := card_le_card hmap
    _ ≤ cappedZeros (σ + 1) (hatForm σ (hatV e c)) :=
        card_zeroSet_le_cappedZeros hH (natDegree_hatForm_le _ _)
    _ ≤ 3 := lem_3_3_1 e he hq _ (Or.inr rfl) _ hh

/-- Two tangency conditions at distinct points force `a₁ = b₁ = 0`. -/
theorem coeffs_zero_of_tanF (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    {c : Fin 6 → F} {x y : Option F} (hxy : x ≠ y) (hx : tanF σ c x = 0) (hy : tanF σ c y = 0) :
    c 1 = 0 ∧ c 4 = 0 := by
  rcases x with _ | s <;> rcases y with _ | t
  · exact absurd rfl hxy
  · simp only [tanF] at hx hy
    exact ⟨by simpa [hx] using hy, hx⟩
  · simp only [tanF] at hx hy
    exact ⟨by simpa [hy] using hx, hy⟩
  · simp only [tanF] at hx hy
    have hst : s ≠ t := fun h => hxy (by rw [h])
    have h4 : c 4 = 0 := by
      by_contra h4
      apply hst
      apply pow_sigma_injective e he hq
      have h' : c 4 * s ^ σ = c 4 * t ^ σ := add_left_cancel (hx.trans hy.symm)
      exact mul_left_cancel₀ h4 h'
    exact ⟨by simpa [h4] using hx, h4⟩

/-- Step 2: a nonzero member vanishing on a 4-set has no two tangencies. -/
theorem not_two_tanF (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    {T : Finset (Option F)} (hT : T.card = 4) {c : Fin 6 → F} (hcT : c ∈ vanishing σ T)
    (hc : c ≠ 0) {x y : Option F} (hxy : x ≠ y) (hx : tanF σ c x = 0) (hy : tanF σ c y = 0) :
    False := by
  obtain ⟨h1, h4⟩ := coeffs_zero_of_tanF e he hq hxy hx hy
  have hle := card_zeroSet_le_three e he hq hc h1 h4
  have hsub : T ⊆ zeroSet (σ + 2) (wForm σ c) := fun z hz =>
    mem_zeroSet_iff.2 ((codeword_eq e he c z).symm.trans (hcT z hz))
  have := card_le_card hsub
  omega

end Sqrt

section Count

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

/-- `∑ min(m, 2)` is the number of zeros plus the number of tangencies. -/
theorem cappedZeros_eq_card_add {d : ℕ} {f : F[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ d) :
    cappedZeros d f = (zeroSet d f).card + ((zeroSet d f).filter fun x => 2 ≤ mult d f x).card := by
  rw [cappedZeros_eq_sum_zeroSet hd, card_filter, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have := (one_le_mult_iff hf hd x).2 (mem_zeroSet_iff.1 hx)
  split_ifs with h <;> omega

end Count

section Pencil

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]

set_option hygiene false in
local notation "σ" => 2 ^ (e + 1)

/-- Step 1: a nonzero member with exactly five zeros is tangent at exactly one of them. -/
theorem step1 (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c : Fin 6 → F}
    (hc : c ≠ 0) (h5 : (zeroSet (σ + 2) (wForm σ c)).card = 5) :
    ((zeroSet (σ + 2) (wForm σ c)).filter fun x => 2 ≤ mult (σ + 2) (wForm σ c) x).card = 1 := by
  have hP := mt (wForm_eq_zero_iff (sigma_ge e he)).1 hc
  have hcap := cappedZeros_eq_card_add hP (natDegree_wForm_le _ c)
  obtain ⟨h6, -, h4⟩ := lem_3_3_2 e he hq c hc
  have hcop : FormsCoprime c := by
    by_contra h
    have := h4 h
    omega
  have := cor_3_2 e he hq c hcop
  omega

theorem subset_zeroSet (e : ℕ) (he : 2 ≤ e) {S : Finset (Option F)} {c : Fin 6 → F}
    (hc : c ∈ vanishing σ S) : S ⊆ zeroSet (σ + 2) (wForm σ c) := fun z hz =>
  mem_zeroSet_iff.2 ((codeword_eq e he c z).symm.trans (hc z hz))

theorem codeword_of_mem_zeroSet (e : ℕ) (he : 2 ≤ e) {c : Fin 6 → F} {x : Option F}
    (hx : x ∈ zeroSet (σ + 2) (wForm σ c)) : codeword σ c x = 0 :=
  (codeword_eq e he c x).trans (mem_zeroSet_iff.1 hx)

/-- The data of a pencil `Λ_T` with a basis `p, q`. -/
structure Setup (e : ℕ) (T : Finset (Option F)) (p q : Fin 6 → F) : Prop where
  card : T.card = 4
  mem_p : p ∈ vanishing σ T
  mem_q : q ∈ vanishing σ T
  span : ∀ c ∈ vanishing σ T, ∃ α β : F, c = α • p + β • q
  ind : ∀ α β : F, α • p + β • q = 0 → α = 0 ∧ β = 0
  fin1 : ∀ u ∉ T, Module.finrank F (vanishing σ (insert u T)) = 1

theorem exists_setup (e : ℕ) {T : Finset (Option F)} (hT : T.card = 4)
    (h2 : Module.finrank F (vanishing σ T) = 2)
    (h1 : ∀ u ∉ T, Module.finrank F (vanishing σ (insert u T)) = 1) :
    ∃ p q : Fin 6 → F, Setup e T p q := by
  let b := Module.finBasisOfFinrankEq F (vanishing σ T) h2
  refine ⟨b 0, b 1, hT, (b 0).2, (b 1).2, fun c hc => ?_, fun α β hαβ => ?_, h1⟩
  · refine ⟨b.repr ⟨c, hc⟩ 0, b.repr ⟨c, hc⟩ 1, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
    rw [Fin.sum_univ_two] at this
    simpa using this.symm
  · have hli := Fintype.linearIndependent_iff.1 b.linearIndependent ![α, β] (by
      apply Subtype.ext
      simpa [Fin.sum_univ_two] using hαβ)
    exact ⟨by simpa using hli 0, by simpa using hli 1⟩

variable {e : ℕ} {T : Finset (Option F)} {p q : Fin 6 → F}

theorem Setup.p_ne_zero (B : Setup e T p q) : p ≠ 0 := by
  intro hp
  have := B.ind 1 0 (by simp [hp])
  exact one_ne_zero this.1

theorem Setup.mem_add (B : Setup e T p q) (α β : F) : α • p + β • q ∈ vanishing σ T :=
  add_mem (Submodule.smul_mem _ _ B.mem_p) (Submodule.smul_mem _ _ B.mem_q)

theorem Setup.ne_zero (B : Setup e T p q) {α β : F} (h : ¬ (α = 0 ∧ β = 0)) :
    α • p + β • q ≠ 0 := fun h0 => h (B.ind α β h0)

/-- The member of `Λ_T` in the kernel of the tangency functional at `x`. -/
def kerVec (e : ℕ) (p q : Fin 6 → F) (x : Option F) : Fin 6 → F :=
  tanF σ q x • p + tanF σ p x • q

theorem tanF_kerVec (x : Option F) : tanF σ (kerVec e p q x) x = 0 := by
  rw [kerVec, tanF_add_smul, mul_comm, CharTwo.add_self_eq_zero]

theorem exists_tanF_zero (B : Setup e T p q) (y : Option F) :
    ∃ c ∈ vanishing σ T, c ≠ 0 ∧ tanF σ c y = 0 := by
  by_cases h : tanF σ p y = 0 ∧ tanF σ q y = 0
  · exact ⟨p, B.mem_p, B.p_ne_zero, h.1⟩
  · exact ⟨kerVec e p q y, B.mem_add _ _, B.ne_zero fun h' => h ⟨h'.2, h'.1⟩, tanF_kerVec y⟩

theorem tanF_pair_ne (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q)
    (x : Option F) : ¬ (tanF σ p x = 0 ∧ tanF σ q x = 0) := by
  rintro ⟨hp, hq'⟩
  obtain ⟨y, hy⟩ : ∃ y : Option F, y ≠ x := by
    cases x with
    | none => exact ⟨some 0, by simp⟩
    | some t => exact ⟨none, by simp⟩
  obtain ⟨c, hc, hc0, hcy⟩ := exists_tanF_zero B y
  obtain ⟨α, β, rfl⟩ := B.span c hc
  have hcx : tanF σ (α • p + β • q) x = 0 := by rw [tanF_add_smul, hp, hq']; ring
  exact not_two_tanF e he hq B.card hc hc0 hy hcy hcx

theorem kerVec_ne_zero (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q)
    (x : Option F) : kerVec e p q x ≠ 0 :=
  B.ne_zero fun h => tanF_pair_ne he hq B x ⟨h.2, h.1⟩

theorem kerVec_mem (B : Setup e T p q) (x : Option F) : kerVec e p q x ∈ vanishing σ T :=
  B.mem_add _ _

/-- The kernel of the tangency functional at `x` on `Λ_T` is spanned by `kerVec x`. -/
theorem eq_smul_kerVec (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q)
    {x : Option F} {c : Fin 6 → F} (hc : c ∈ vanishing σ T) (h : tanF σ c x = 0) :
    ∃ l : F, c = l • kerVec e p q x := by
  obtain ⟨α, β, rfl⟩ := B.span c hc
  rw [tanF_add_smul] at h
  have hne := tanF_pair_ne he hq B x
  unfold kerVec
  generalize tanF σ p x = a at h hne ⊢
  generalize tanF σ q x = b at h hne ⊢
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hne ⟨ha, hb⟩
    have hβ : β = 0 := by
      rw [ha, mul_zero, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_right hb
    refine ⟨α / b, ?_⟩
    rw [ha, hβ, smul_add, smul_smul, smul_smul, div_mul_cancel₀ α hb]
    simp
  · refine ⟨β / a, ?_⟩
    have hα : α = β / a * b := by
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      linear_combination h - β * b * h2
    rw [smul_add, smul_smul, smul_smul, ← hα, div_mul_cancel₀ β ha]

theorem tang_iff (he : 2 ≤ e) {c : Fin 6 → F} (hc : c ≠ 0) {x : Option F}
    (hx : codeword σ c x = 0) :
    2 ≤ mult (σ + 2) (wForm σ c) x ↔ tanF σ c x = 0 := two_le_mult_iff e he hc hx

/-- Step 3: the member of `Λ_T` tangent at `x ∈ T` has exactly one zero `u ∉ T` besides `T`. -/
theorem kerVec_zeroSet (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q)
    {x : Option F} (hx : x ∈ T) :
    ∃ u, u ∉ T ∧ zeroSet (σ + 2) (wForm σ (kerVec e p q x)) = insert u T := by
  have hk0 := kerVec_ne_zero he hq B x
  have hkT := kerVec_mem B x
  have hP := mt (wForm_eq_zero_iff (sigma_ge e he)).1 hk0
  have hcap := cappedZeros_eq_card_add hP (natDegree_wForm_le _ (kerVec e p q x))
  obtain ⟨h6, -, h4⟩ := lem_3_3_2 e he hq _ hk0
  have hTZ := subset_zeroSet e he hkT
  have hxTg : x ∈ (zeroSet (σ + 2) (wForm σ (kerVec e p q x))).filter
      (fun y => 2 ≤ mult (σ + 2) (wForm σ (kerVec e p q x)) y) := by
    refine mem_filter.2 ⟨hTZ hx, ?_⟩
    exact (tang_iff he hk0 (hkT x hx)).2 (tanF_kerVec x)
  have hTgT : ∀ y ∈ (zeroSet (σ + 2) (wForm σ (kerVec e p q x))).filter
      (fun y => 2 ≤ mult (σ + 2) (wForm σ (kerVec e p q x)) y), y ∈ T → y = x := by
    intro y hy hyT
    by_contra hyx
    have hty := (tang_iff he hk0 (hkT y hyT)).1 (mem_filter.1 hy).2
    exact not_two_tanF e he hq B.card hkT hk0 hyx hty (tanF_kerVec x)
  have hTg1 := card_pos.2 ⟨x, hxTg⟩
  have hTcard := card_le_card hTZ
  rw [B.card] at hTcard
  have hcop : FormsCoprime (kerVec e p q x) := by
    by_contra h
    have := h4 h
    omega
  have h5 := cor_3_2 e he hq _ hcop
  by_cases hZT : zeroSet (σ + 2) (wForm σ (kerVec e p q x)) ⊆ T
  · exfalso
    have hZeq := subset_antisymm hZT hTZ
    have hsub : (zeroSet (σ + 2) (wForm σ (kerVec e p q x))).filter
        (fun y => 2 ≤ mult (σ + 2) (wForm σ (kerVec e p q x)) y) ⊆ {x} := fun y hy =>
      mem_singleton.2 (hTgT y hy (hZT (mem_filter.1 hy).1))
    have h1 := card_le_card hsub
    rw [card_singleton] at h1
    have hZc : (zeroSet (σ + 2) (wForm σ (kerVec e p q x))).card = 4 := by rw [hZeq, B.card]
    omega
  · obtain ⟨u, huZ, huT⟩ := not_subset.1 hZT
    refine ⟨u, huT, ?_⟩
    have hsub : insert u T ⊆ zeroSet (σ + 2) (wForm σ (kerVec e p q x)) := insert_subset huZ hTZ
    have hcard : (insert u T).card = 5 := by rw [card_insert_of_notMem huT, B.card]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm

/-- `u ∈ U_a`. -/
def IsUa (e : ℕ) (T : Finset (Option F)) (u : Option F) : Prop :=
  u ∉ T ∧ ∃ c ∈ vanishing σ (insert u T), c ≠ 0 ∧ ∃ x ∈ T, 2 ≤ mult (σ + 2) (wForm σ c) x

/-- `u ∈ U_b`. -/
def IsUb (e : ℕ) (T : Finset (Option F)) (u : Option F) : Prop :=
  u ∉ T ∧ ∃ c ∈ vanishing σ (insert u T), c ≠ 0 ∧ 2 ≤ mult (σ + 2) (wForm σ c) u

/-- `u` is unpaired: no block through `T` contains `u`. -/
def IsUnp (e : ℕ) (T : Finset (Option F)) (u : Option F) : Prop :=
  u ∉ T ∧ ∀ B ∈ dependentSixSets (F := F) σ, T ⊆ B → u ∉ B

theorem mem_insert_vanishing {S : Finset (Option F)} {c : Fin 6 → F} {u : Option F}
    (hu : codeword σ c u = 0) (hc : c ∈ vanishing σ S) : c ∈ vanishing σ (insert u S) := by
  intro y hy
  rcases mem_insert.1 hy with rfl | hy
  · exact hu
  · exact hc y hy

theorem isUa_iff (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q)
    (u : Option F) :
    IsUa e T u ↔ u ∈ T.biUnion fun x => zeroSet (σ + 2) (wForm σ (kerVec e p q x)) \ T := by
  rw [mem_biUnion]
  constructor
  · rintro ⟨huT, c, hc, hc0, x, hxT, hmx⟩
    have hcT := vanishing_anti (subset_insert u T) hc
    have htx := (tang_iff he hc0 (hc x (mem_insert_of_mem hxT))).1 hmx
    obtain ⟨l, rfl⟩ := eq_smul_kerVec he hq B hcT htx
    have hl : l ≠ 0 := by rintro rfl; exact hc0 (zero_smul _ _)
    have hu : codeword σ (l • kerVec e p q x) u = 0 := hc u (mem_insert_self u T)
    rw [codeword_smul] at hu
    refine ⟨x, hxT, mem_sdiff.2 ⟨?_, huT⟩⟩
    rw [mem_zeroSet_iff, ← codeword_eq e he]
    exact (mul_eq_zero.1 hu).resolve_left hl
  · rintro ⟨x, hxT, hu⟩
    obtain ⟨huZ, huT⟩ := mem_sdiff.1 hu
    have hk0 := kerVec_ne_zero he hq B x
    refine ⟨huT, kerVec e p q x,
      mem_insert_vanishing (codeword_of_mem_zeroSet e he huZ) (kerVec_mem B x), hk0, x, hxT, ?_⟩
    exact (tang_iff he hk0 (kerVec_mem B x x hxT)).2 (tanF_kerVec x)

theorem card_Ua (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q) :
    (T.biUnion fun x => zeroSet (σ + 2) (wForm σ (kerVec e p q x)) \ T).card = 4 := by
  rw [card_biUnion]
  · rw [← B.card, card_eq_sum_ones]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨u, huT, hZ⟩ := kerVec_zeroSet he hq B hx
    rw [hZ, card_sdiff_of_subset (subset_insert u T), card_insert_of_notMem huT]
    omega
  · intro x hx y hy hxy
    simp only [Function.onFun]
    rw [disjoint_left]
    intro u hux huy
    obtain ⟨huZx, huT⟩ := mem_sdiff.1 hux
    have huZy := (mem_sdiff.1 huy).1
    have hkx := mem_insert_vanishing (codeword_of_mem_zeroSet e he huZx) (kerVec_mem B x)
    have hky := mem_insert_vanishing (codeword_of_mem_zeroSet e he huZy) (kerVec_mem B y)
    obtain ⟨l, hl⟩ := eq_smul_of_finrank_one (B.fin1 u huT) hkx (kerVec_ne_zero he hq B x) hky
    have h1 : tanF σ (kerVec e p q y) x = 0 := by rw [hl, tanF_smul, tanF_kerVec, mul_zero]
    exact not_two_tanF e he hq B.card (kerVec_mem B y) (kerVec_ne_zero he hq B y) hxy h1
      (tanF_kerVec y)

theorem not_isUa_and_isUb (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (B : Setup e T p q) (u : Option F) : ¬ (IsUa e T u ∧ IsUb e T u) := by
  rintro ⟨⟨huT, c, hc, hc0, x, hxT, hmx⟩, ⟨-, c', hc', hc'0, hmu⟩⟩
  obtain ⟨l, rfl⟩ := eq_smul_of_finrank_one (B.fin1 u huT) hc hc0 hc'
  have hl : l ≠ 0 := by rintro rfl; exact hc'0 (zero_smul _ _)
  have htu := (tang_iff he hc'0 (hc' u (mem_insert_self u T))).1 hmu
  rw [tanF_smul] at htu
  have htu' := (mul_eq_zero.1 htu).resolve_left hl
  have htx := (tang_iff he hc0 (hc x (mem_insert_of_mem hxT))).1 hmx
  have hxu : x ≠ u := fun h => huT (h ▸ hxT)
  exact not_two_tanF e he hq B.card (vanishing_anti (subset_insert u T) hc) hc0 hxu htx htu'

theorem isUnp_iff (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q)
    (hdep : ∀ S : Finset (Option F), S.card = 6 →
      (Dependent σ S ↔ ∃ c : Fin 6 → F, c ≠ 0 ∧ zeroSet (σ + 2) (wForm σ c) = S))
    (u : Option F) : IsUnp e T u ↔ IsUa e T u ∨ IsUb e T u := by
  constructor
  · rintro ⟨huT, hunp⟩
    obtain ⟨c, hc, hc0⟩ := exists_ne_zero_of_finrank_pos (by rw [B.fin1 u huT]; norm_num)
    have hsub := subset_zeroSet e he hc
    have hcard : (insert u T).card = 5 := by rw [card_insert_of_notMem huT, B.card]
    have h6 := (lem_3_3_2 e he hq c hc0).2.1
    have hle := card_le_card hsub
    have hZ5 : (zeroSet (σ + 2) (wForm σ c)).card = 5 := by
      by_contra hne
      have hZ6 : (zeroSet (σ + 2) (wForm σ c)).card = 6 := by omega
      have hmem : zeroSet (σ + 2) (wForm σ c) ∈ dependentSixSets (F := F) σ :=
        (mem_dependentSixSets _ _).2 ⟨hZ6, (hdep _ hZ6).2 ⟨c, hc0, rfl⟩⟩
      exact hunp _ hmem ((subset_insert u T).trans hsub) (hsub (mem_insert_self u T))
    have hZeq := (eq_of_subset_of_card_le hsub (by omega)).symm
    have h1 := step1 e he hq hc0 hZ5
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < ((zeroSet (σ + 2) (wForm σ c)).filter
      fun x => 2 ≤ mult (σ + 2) (wForm σ c) x).card)
    obtain ⟨hxZ, hmx⟩ := mem_filter.1 hx
    rw [hZeq] at hxZ
    rcases mem_insert.1 hxZ with rfl | hxT
    · exact Or.inr ⟨huT, c, hc, hc0, hmx⟩
    · exact Or.inl ⟨huT, c, hc, hc0, x, hxT, hmx⟩
  · intro h
    obtain ⟨huT, c, hc, hc0, x, hmx⟩ : u ∉ T ∧ ∃ c ∈ vanishing σ (insert u T), c ≠ 0 ∧
        ∃ x, 2 ≤ mult (σ + 2) (wForm σ c) x := by
      rcases h with ⟨huT, c, hc, hc0, x, -, hmx⟩ | ⟨huT, c, hc, hc0, hmu⟩
      exacts [⟨huT, c, hc, hc0, x, hmx⟩, ⟨huT, c, hc, hc0, u, hmu⟩]
    refine ⟨huT, fun S hS hTS huS => ?_⟩
    obtain ⟨hS6, hSdep⟩ := (mem_dependentSixSets _ _).1 hS
    obtain ⟨c', hc'0, hc'S⟩ := (hdep S hS6).1 hSdep
    have hc' : c' ∈ vanishing σ (insert u T) := fun y hy =>
      codeword_of_mem_zeroSet e he (hc'S ▸ (insert_subset huS hTS) hy)
    obtain ⟨l, rfl⟩ := eq_smul_of_finrank_one (B.fin1 u huT) hc' hc'0 hc
    have hsub : S ⊆ zeroSet (σ + 2) (wForm σ (l • c')) := by
      intro y hy
      rw [mem_zeroSet_iff, ← codeword_eq e he, codeword_smul,
        codeword_of_mem_zeroSet e he (hc'S ▸ hy), mul_zero]
    have hP := mt (wForm_eq_zero_iff (sigma_ge e he)).1 hc0
    have hcap := cappedZeros_eq_card_add hP (natDegree_wForm_le _ (l • c'))
    have h6 := (lem_3_3_2 e he hq _ hc0).1
    have hle := card_le_card hsub
    have hx : x ∈ (zeroSet (σ + 2) (wForm σ (l • c'))).filter
        (fun x => 2 ≤ mult (σ + 2) (wForm σ (l • c')) x) := by
      refine mem_filter.2 ⟨?_, hmx⟩
      rw [mem_zeroSet_iff, ← (one_le_mult_iff hP (natDegree_wForm_le _ _) x)]
      omega
    have := card_pos.2 ⟨x, hx⟩
    omega

end Pencil

section Wronskian

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]

set_option hygiene false in
local notation "σ" => 2 ^ (e + 1)

/-- The Wronskian `P₀'P₁ + P₀P₁'` of the pencil, as a function on `PG(1,F)`. -/
def wr (e : ℕ) (p q : Fin 6 → F) (x : Option F) : F :=
  tanF σ p x * codeword σ q x + codeword σ p x * tanF σ q x

/-- The coefficients of `Ṽ ∈ W_σ` with `Ṽ(t^s)² = W(t)`. -/
def wrv (e : ℕ) (p q : Fin 6 → F) : Fin 6 → F :=
  ![(p 1 * q 0 + p 0 * q 1) ^ 2 ^ (2 * e),
    (p 1 * q 3 + p 4 * q 0 + p 3 * q 1 + p 0 * q 4) ^ 2 ^ (2 * e),
    (p 4 * q 3 + p 3 * q 4) ^ 2 ^ (2 * e),
    (p 1 * q 2 + p 2 * q 1) ^ 2 ^ (2 * e),
    (p 4 * q 2 + p 2 * q 4 + p 1 * q 5 + p 5 * q 1) ^ 2 ^ (2 * e),
    (p 4 * q 5 + p 5 * q 4) ^ 2 ^ (2 * e)]

theorem wrv_sq (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (p q : Fin 6 → F)
    (x : Option F) : (formEval (σ + 2) (wForm σ (wrv e p q)) (sPt e x)) ^ 2 = wr e p q x := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  cases x with
  | none =>
    simp only [sPt, Option.map_none, formEval_none, coeff_wForm_top (sigma_ge e he)]
    simp [wrv, sqrt_sq e hq, wr, tanF, codeword_none]
  | some t =>
    simp only [sPt, Option.map_some, formEval_some]
    rw [wForm_eq]
    have hy := ((lem_2_5_field e he hq).1 t).2.1
    have hy2 : (t ^ 2 ^ e) ^ 2 = t ^ σ := by rw [← pow_mul, ← pow_succ]
    simp only [partA, partB, eval_add, eval_C, eval_mul, eval_X, eval_pow, hy]
    simp only [CharTwo.add_sq, mul_pow, hy2, wrv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sqrt_sq e hq]
    simp only [wr, tanF, codeword, column, Fin.sum_univ_six, wExp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-(p 1 * q 1 * t + (p 1 * q 4 + p 4 * q 1) * t ^ σ * t +
      p 4 * q 4 * (t ^ σ) ^ 2 * t)) * h2

variable {e : ℕ} {T : Finset (Option F)} {p q : Fin 6 → F}

theorem wr_eq_zero_of_isUb (he : 2 ≤ e) (B : Setup e T p q) {u : Option F} (h : IsUb e T u) :
    wr e p q u = 0 := by
  obtain ⟨huT, c, hc, hc0, hmu⟩ := h
  have hcu : codeword σ c u = 0 := hc u (mem_insert_self u T)
  have htu := (tang_iff he hc0 hcu).1 hmu
  obtain ⟨α, β, rfl⟩ := B.span c (vanishing_anti (subset_insert u T) hc)
  rw [codeword_add_smul] at hcu
  rw [tanF_add_smul] at htu
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hα : α * wr e p q u = 0 := by
    unfold wr
    linear_combination codeword σ q u * htu + tanF σ q u * hcu -
      β * tanF σ q u * codeword σ q u * h2
  have hβ : β * wr e p q u = 0 := by
    unfold wr
    linear_combination tanF σ p u * hcu + codeword σ p u * htu -
      α * codeword σ p u * tanF σ p u * h2
  by_cases ha : α = 0
  · have hb : β ≠ 0 := by
      rintro rfl
      apply hc0
      simp [ha]
    exact (mul_eq_zero.1 hβ).resolve_left hb
  · exact (mul_eq_zero.1 hα).resolve_left ha

theorem isUb_of_wr (he : 2 ≤ e) (B : Setup e T p q) {u : Option F} (huT : u ∉ T)
    (h : wr e p q u = 0) : IsUb e T u := by
  have hcT := B.mem_add (codeword σ q u) (codeword σ p u)
  have hcu : codeword σ (codeword σ q u • p + codeword σ p u • q) u = 0 := by
    rw [codeword_add_smul, mul_comm, CharTwo.add_self_eq_zero]
  have hc0 : codeword σ q u • p + codeword σ p u • q ≠ 0 := by
    apply B.ne_zero
    rintro ⟨hq0, hp0⟩
    have hp' := mem_insert_vanishing hp0 B.mem_p
    have hq' := mem_insert_vanishing hq0 B.mem_q
    obtain ⟨l, hl⟩ := eq_smul_of_finrank_one (B.fin1 u huT) hp' B.p_ne_zero hq'
    have := B.ind l (-1) (by rw [hl]; simp)
    exact one_ne_zero (neg_eq_zero.1 this.2)
  refine ⟨huT, _, mem_insert_vanishing hcu hcT, hc0, (tang_iff he hc0 hcu).2 ?_⟩
  rw [tanF_add_smul]
  unfold wr at h
  linear_combination h

theorem formEval_zero_poly (d : ℕ) (y : Option F) : formEval d (0 : F[X]) y = 0 := by
  cases y <;> simp

theorem card_le_two (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q)
    (hne : ∃ x, wr e p q x ≠ 0) (U : Finset (Option F))
    (hU : ∀ u ∈ U, u ∉ T ∧ wr e p q u = 0) : U.card ≤ 2 := by
  have hv : wrv e p q ≠ 0 := by
    intro hv
    obtain ⟨x, hx⟩ := hne
    apply hx
    rw [← wrv_sq e he hq p q x, hv, wForm_zero, formEval_zero_poly]
    ring
  have hzero : ∀ y ∈ T ∪ U, wr e p q y = 0 := by
    intro y hy
    rcases mem_union.1 hy with hyT | hyU
    · have h1 : codeword σ p y = 0 := B.mem_p y hyT
      have h2 : codeword σ q y = 0 := B.mem_q y hyT
      simp [wr, h1, h2]
    · exact (hU y hyU).2
  have hsub : (T ∪ U).map ⟨sPt e, sPt_injective e he hq⟩ ⊆
      zeroSet (σ + 2) (wForm σ (wrv e p q)) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hz
    rw [mem_zeroSet_iff]
    have := wrv_sq e he hq p q y
    rw [hzero y hy] at this
    exact (pow_eq_zero_iff two_ne_zero).1 this
  have hdisj : Disjoint T U := disjoint_right.2 fun u hu => (hU u hu).1
  have h6 := (lem_3_3_2 e he hq _ hv).2.1
  have := card_le_card hsub
  rw [card_map, card_union_of_disjoint hdisj, B.card] at this
  omega

theorem exists_wr_ne (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q) :
    ∃ x, wr e p q x ≠ 0 := by
  have h4 := card_Ua he hq B
  obtain ⟨u, hu⟩ := card_pos.1 (by omega :
    0 < (T.biUnion fun x => zeroSet (σ + 2) (wForm σ (kerVec e p q x)) \ T).card)
  have hUa := (isUa_iff he hq B u).2 hu
  exact ⟨u, fun h => not_isUa_and_isUb he hq B u ⟨hUa, isUb_of_wr he B hUa.1 h⟩⟩

theorem card_filter_congr' {α : Type*} [Fintype α] {P Q : α → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ x, P x ↔ Q x) : (univ.filter P).card = (univ.filter Q).card := by
  rw [filter_congr fun x _ => h x]

open scoped Classical in
theorem card_filter_Ua (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q) :
    (univ.filter (IsUa e T)).card = 4 := by
  rw [← card_Ua he hq B]
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  exact isUa_iff he hq B u

open scoped Classical in
theorem card_filter_Ub_le (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (B : Setup e T p q) : (univ.filter (IsUb e T)).card ≤ 2 :=
  card_le_two he hq B (exists_wr_ne he hq B) _ fun u hu => by
    have := (mem_filter.1 hu).2
    exact ⟨this.1, wr_eq_zero_of_isUb he B this⟩

open scoped Classical in
theorem card_filter_Unp (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (B : Setup e T p q)
    (hdep : ∀ S : Finset (Option F), S.card = 6 →
      (Dependent σ S ↔ ∃ c : Fin 6 → F, c ≠ 0 ∧ zeroSet (σ + 2) (wForm σ c) = S)) :
    (univ.filter (IsUnp e T)).card =
      (univ.filter (IsUa e T)).card + (univ.filter (IsUb e T)).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_union]
    exact isUnp_iff he hq B hdep u
  · exact disjoint_filter.2 fun u _ h1 h2 => not_isUa_and_isUb he hq B u ⟨h1, h2⟩

end Wronskian

end Pencil

open scoped Classical in
/-- Proposition 3.5. -/
theorem prop_3_5 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (T : Finset (Option F)) (hT : T.card = 4) :
    (∀ c ∈ vanishing (2 ^ (e + 1)) T, c ≠ 0 →
        (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 5 →
        ((zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).filter fun x =>
          2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x).card = 1) ∧
      (∀ c ∈ vanishing (2 ^ (e + 1)) T, c ≠ 0 → ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x →
        mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) y < 2) ∧
      (univ.filter fun u => u ∉ T ∧ ∃ c ∈ vanishing (2 ^ (e + 1)) (insert u T), c ≠ 0 ∧
          ∃ x ∈ T, 2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x).card = 4 ∧
      (univ.filter fun u => u ∉ T ∧ ∃ c ∈ vanishing (2 ^ (e + 1)) (insert u T), c ≠ 0 ∧
          2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) u).card = 1 ∧
      (univ.filter fun u => u ∉ T ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card = 5 := by
  obtain ⟨hfin, -, -, hdep⟩ := prop_3_4 e he hq
  obtain ⟨hfin2, hfin1⟩ := hfin T hT
  obtain ⟨p, q, B⟩ := Pencil.exists_setup e hT hfin2 hfin1
  have hUa := Pencil.card_filter_Ua he hq B
  have hUb2 := Pencil.card_filter_Ub_le he hq B
  have hUnp := Pencil.card_filter_Unp he hq B hdep
  obtain ⟨N6, U, hNU, hU⟩ : ∃ N6 U : ℕ, Fintype.card F - 3 = 2 * N6 + U ∧
      U = (univ.filter (Pencil.IsUnp e T)).card :=
    ⟨_, _, eq_3_1 e he hq T hT, Pencil.card_filter_congr' fun u => Iff.rfl⟩
  have hQ : Fintype.card F = 2 * 2 ^ (2 * e) := by rw [hq, pow_succ, mul_comm]
  have hK : 2 ≤ 2 ^ (2 * e) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * e) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hUb1 : (univ.filter (Pencil.IsUb e T)).card = 1 := by
    generalize 2 ^ (2 * e) = K at hQ hK
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c _ hc h5
    exact Pencil.step1 e he hq hc h5
  · intro c hcT hc x hx y hy hxy hmx
    by_contra hmy
    push_neg at hmy
    exact Pencil.not_two_tanF e he hq hT hcT hc hxy
      ((Pencil.tang_iff he hc (hcT x hx)).1 hmx) ((Pencil.tang_iff he hc (hcT y hy)).1 hmy)
  · refine (Pencil.card_filter_congr' ?_).trans hUa
    exact fun u => Iff.rfl
  · refine (Pencil.card_filter_congr' ?_).trans hUb1
    exact fun u => Iff.rfl
  · have h5 : (univ.filter (Pencil.IsUnp e T)).card = 5 := by omega
    refine (Pencil.card_filter_congr' ?_).trans h5
    exact fun u => Iff.rfl

open scoped Classical in
/-- Proposition 3.5, last claim as in the paper: `N₅ = 5`. -/
theorem prop_3_5_N5 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ)
    (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (T : Finset (Option F)) (hT : T.card = 4) :
    (univ.filter fun c : Fin 6 → F => c ∈ vanishing (2 ^ (e + 1)) T ∧ c ≠ 0 ∧
        (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 5).card = 5 * (Fintype.card F - 1) := by
  have h5 := (prop_3_5 e he hq T hT).2.2.2.2
  obtain ⟨hm1, hm2⟩ := eq_3_1_members e he hq T hT
  obtain ⟨N6, U, hNU, hU, hN6⟩ : ∃ N6 U : ℕ, Fintype.card F - 3 = 2 * N6 + U ∧ U = 5 ∧
      N6 = ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card :=
    ⟨_, _, eq_3_1 e he hq T hT, (Pencil.card_filter_congr' fun u => Iff.rfl).trans h5, rfl⟩
  rw [hm2, ← hN6] at hm1
  have hq32 : 32 ≤ Fintype.card F := by
    rw [hq]
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 * e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : Fintype.card F - 3 = 2 * N6 + 5 := by rw [hNU, hU]
  rw [h3] at hm1
  generalize Fintype.card F - 1 = m at hm1 ⊢
  have : m * (2 * N6 + 5) = 2 * (m * N6) + 5 * m := by ring
  omega

end NMDSFourDesigns.Formal
