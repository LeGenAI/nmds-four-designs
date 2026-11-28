import CodingTheoryLib.research.NMDSFourDesigns.Main
import CodingTheoryLib.research.NMDSFourDesigns.Shells

/-!
# Corollary 3.8: the weight distributions of `C_σ` and `C_σ^⊥`

`q = 2^(2e+1)`, `e ≥ 2`, `σ = 2^(e+1)`, `n = q + 1`, `D = D_σ` the dependent 6-sets,
`b = |D| = (q-8) C(q+1,4) / 30`.

* `card_dependentSixSets`: `15 b = C(q+1,4) (q-8)/2`, double counting the pairs `(T, B)` with
  `|T| = 4`, `T ⊆ B ∈ D` in the `4-(q+1,6,(q-8)/2)` design of Theorem 1.1(2).
* `C_σ` (`cor_3_8_1`): the codewords are the value vectors of the members `c` of `W_σ`
  (injectively), with support the complement of the zero set `Z(c)`, `|Z(c)| ≤ 6` for `c ≠ 0`.
  Double counting pairs `(c ≠ 0, Z ⊆ Z(c))`, `|Z| = z`, gives `M_z = ∑_c C(|Z(c)|, z)`, and
  `M_z = C(n,z)(q^{6-z} - 1)` for `z ≤ 5`, `M_6 = (q-1) b` (dimensions of `vanishing σ Z`).
  Binomial inversion on `0..6` is a finite check (`binom_inv_six`).
* `C_σ^⊥` (`cor_3_8_2`): Möbius inversion on the subset lattice (`card_filter_eq_moebius`) with
  `|{y ∈ C^⊥ : supp y ⊆ R}| = q^{max(|R|-6,0)} + [R ∈ D](q-1)` (`card_depSet_eq`).
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

set_option linter.unusedSectionVars false

namespace WeightDistribution

/-! ## Generic counting -/

section Generic

variable {α β γ : Type*}

/-- Double counting a relation. -/
theorem sum_card_filter_comm (s : Finset β) (t : Finset γ) (r : β → γ → Prop)
    [∀ b c, Decidable (r b c)] :
    ∑ b ∈ s, (t.filter fun c => r b c).card = ∑ c ∈ t, (s.filter fun b => r b c).card := by
  simp only [card_filter]
  exact sum_comm

theorem neg_one_pow_sub_eq {m n : ℕ} (h : m ≤ n) :
    (-1 : ℤ) ^ (n - m) = (-1) ^ n * (-1) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, ← pow_add, show m + k + m = k + 2 * m by ring, pow_add, pow_mul]
  simp

variable [DecidableEq α]

/-- The alternating sum over the interval `[A, S]` of the subset lattice. -/
theorem sum_powerset_superset (A S : Finset α) :
    ∑ R ∈ S.powerset, (if A ⊆ R then (-1 : ℤ) ^ (S.card - R.card) else 0) =
      if A = S then 1 else 0 := by
  by_cases hAS : A ⊆ S
  · have key : ∑ R ∈ S.powerset, (if A ⊆ R then (-1 : ℤ) ^ (S.card - R.card) else 0) =
        ∑ T ∈ (S \ A).powerset, (-1 : ℤ) ^ ((S \ A).card - T.card) := by
      rw [← sum_filter]
      refine sum_nbij' (fun R => R \ A) (fun T => T ∪ A) ?_ ?_ ?_ ?_ ?_
      · intro R hR
        rw [mem_filter, mem_powerset] at hR
        rw [mem_powerset]
        exact sdiff_subset_sdiff hR.1 (Subset.refl A)
      · intro T hT
        rw [mem_powerset] at hT
        rw [mem_filter, mem_powerset]
        exact ⟨union_subset (hT.trans sdiff_subset) hAS, subset_union_right⟩
      · intro R hR
        rw [mem_filter] at hR
        exact sdiff_union_of_subset hR.2
      · intro T hT
        rw [mem_powerset] at hT
        have hdisj : Disjoint T A := by
          rw [disjoint_left]
          intro a ha haA
          exact (mem_sdiff.1 (hT ha)).2 haA
        exact union_sdiff_cancel_right hdisj
      · intro R hR
        rw [mem_filter, mem_powerset] at hR
        rw [card_sdiff_of_subset hAS, card_sdiff_of_subset hR.2]
        congr 1
        have h1 := card_le_card hR.1
        have h2 := card_le_card hR.2
        omega
    rw [key]
    have h2 : ∀ T ∈ (S \ A).powerset,
        (-1 : ℤ) ^ ((S \ A).card - T.card) = (-1) ^ (S \ A).card * (-1) ^ T.card := by
      intro T hT
      exact neg_one_pow_sub_eq (card_le_card (mem_powerset.1 hT))
    rw [sum_congr rfl h2, ← mul_sum, sum_powerset_neg_one_pow_card]
    by_cases hSA : S \ A = ∅
    · have hAeq : A = S := Subset.antisymm hAS (sdiff_eq_empty_iff_subset.1 hSA)
      rw [if_pos hSA, if_pos hAeq, hSA, card_empty, pow_zero, mul_one]
    · have hAne : A ≠ S := by
        rintro rfl
        exact hSA (Finset.sdiff_self A)
      rw [if_neg hSA, if_neg hAne, mul_zero]
  · rw [if_neg (fun h => hAS h.le)]
    refine sum_eq_zero fun R hR => ?_
    rw [if_neg]
    exact fun h => hAS (h.trans (mem_powerset.1 hR))

/-- Möbius inversion on the subset lattice: the number of elements with support exactly `S`. -/
theorem card_filter_eq_moebius [DecidableEq β] (X : Finset β) (sp : β → Finset α) (S : Finset α) :
    ((X.filter fun y => sp y = S).card : ℤ) =
      ∑ R ∈ S.powerset, (-1 : ℤ) ^ (S.card - R.card) * ((X.filter fun y => sp y ⊆ R).card : ℤ) := by
  have h1 : ∀ R ∈ S.powerset,
      (-1 : ℤ) ^ (S.card - R.card) * ((X.filter fun y => sp y ⊆ R).card : ℤ) =
        ∑ y ∈ X, if sp y ⊆ R then (-1 : ℤ) ^ (S.card - R.card) else 0 := by
    intro R _
    rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_powerset_superset]
  split_ifs <;> simp

/-- Binomial inversion on `{0, …, 6}`, a finite check. -/
theorem binom_inv_six : ∀ j < 7, ∀ k < 7,
    ∑ z ∈ Icc j 6, (-1 : ℤ) ^ (z - j) * (z.choose j : ℤ) * (k.choose z : ℤ) =
      if k = j then 1 else 0 := by
  decide

variable [Fintype α]

/-- The number of `w`-sets containing a given `k`-set. -/
theorem card_powersetCard_filter_superset (B : Finset α) (w : ℕ) :
    (((univ : Finset α).powersetCard w).filter fun S => B ⊆ S).card =
      if B.card ≤ w then (Fintype.card α - B.card).choose (w - B.card) else 0 := by
  split_ifs with h
  · rw [← Shells.card_filter_card_superset B w h]
    congr 1
    ext S
    simp [mem_powersetCard]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S hS hBS
    rw [mem_powersetCard] at hS
    exact h (hS.2 ▸ card_le_card hBS)

/-- The number of `t`-subsets of a `k`-set. -/
theorem card_powersetCard_filter_subset (B : Finset α) (t : ℕ) :
    (((univ : Finset α).powersetCard t).filter fun T => T ⊆ B).card = B.card.choose t := by
  rw [← card_powersetCard]
  congr 1
  ext T
  simp [mem_powersetCard, and_comm]

end Generic

/-! ## The number of blocks -/

section Specific

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- `b = |D_σ| = (q-8) C(q+1,4) / 30`: double counting `(T, B)`, `|T| = 4`, `T ⊆ B ∈ D_σ`. -/
theorem card_dependentSixSets (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    (dependentSixSets (F := F) (2 ^ (e + 1))).card =
      (Fintype.card F - 8) * (Fintype.card F + 1).choose 4 / 30 := by
  have hdes := (thm_1_1_2 e he hq).1
  rw [(prop_3_4 e he hq).2.1] at hdes
  obtain ⟨-, -, h6, hL⟩ := hdes
  set D := dependentSixSets (F := F) (2 ^ (e + 1)) with hD
  have key := sum_card_filter_comm ((univ : Finset (Option F)).powersetCard 4) D
    (fun T B => T ⊆ B)
  have hl : ∀ T ∈ (univ : Finset (Option F)).powersetCard 4,
      (D.filter fun B => T ⊆ B).card = (Fintype.card F - 8) / 2 := by
    intro T hT
    exact hL T (mem_powersetCard.1 hT).2
  have hr : ∀ B ∈ D,
      (((univ : Finset (Option F)).powersetCard 4).filter fun T => T ⊆ B).card = 15 := by
    intro B hB
    rw [card_powersetCard_filter_subset, h6 B hB]
    rfl
  rw [sum_congr rfl hl, sum_congr rfl hr, sum_const, sum_const, card_powersetCard, card_univ,
    Fintype.card_option, smul_eq_mul, smul_eq_mul] at key
  have hq32 := card_option_ge (F := F) e he hq
  have heven : Fintype.card F % 2 = 0 := by
    rw [hq, pow_succ]
    simp
  have hq8 : Fintype.card F - 8 = 2 * ((Fintype.card F - 8) / 2) := by omega
  symm
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  rw [hq8]
  calc 2 * ((Fintype.card F - 8) / 2) * (Fintype.card F + 1).choose 4
      = 2 * ((Fintype.card F + 1).choose 4 * ((Fintype.card F - 8) / 2)) := by ring
    _ = D.card * 30 := by rw [key]; ring

/-! ## The dual code -/

/-- The dual codewords supported on `R`: `q^{max(|R|-6,0)}`, times `q` on a block. -/
theorem card_depSet_eq (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (R : Finset (Option F)) :
    ((Shells.depSet (2 ^ (e + 1)) R).card : ℤ) = (Fintype.card F : ℤ) ^ (R.card - 6) +
      if R ∈ dependentSixSets (2 ^ (e + 1)) then (Fintype.card F : ℤ) - 1 else 0 := by
  have hτ := three_le_sigma e he
  have H5 := prop_3_4_1 e he hq (2 ^ (e + 1)) (Or.inr rfl)
  have H6 : ∀ c : Fin 6 → F, c ≠ 0 →
      (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card ≤ 6 :=
    fun c hc => (lem_3_3_2 e he hq c hc).2.1
  have hcard5 := five_le_card_option (F := F) e he hq
  by_cases h7 : 7 ≤ R.card
  · have hD : R ∉ dependentSixSets (F := F) (2 ^ (e + 1)) := by
      rw [mem_dependentSixSets]
      omega
    rw [Shells.card_depSet_of_card hτ H6 h7, if_neg hD]
    push_cast
    ring
  have hk := Shells.finrank_ker_depLin_add (F := F) (2 ^ (e + 1)) R
  rw [Shells.card_depSet]
  by_cases hD : R ∈ dependentSixSets (F := F) (2 ^ (e + 1))
  · have hR6 := ((mem_dependentSixSets _ R).1 hD).1
    obtain ⟨T, hTR, hT⟩ := exists_subset_card_eq (show 4 ≤ R.card by omega)
    have hv := finrank_vanishing_block H5 hT hD hTR
    rw [if_pos hD, hR6,
      show Module.finrank F (LinearMap.ker (Shells.depLin (2 ^ (e + 1)) R)) = 1 by omega]
    push_cast
    ring
  · have hnd : ¬ Dependent (2 ^ (e + 1)) R := by
      by_cases h6 : R.card = 6
      · intro hdep
        exact hD ((mem_dependentSixSets _ R).2 ⟨h6, hdep⟩)
      · exact not_dependent_of_card_le H5 hcard5 R (by omega)
    have hv := finrank_vanishing_of_not_dependent hnd
    rw [if_neg hD, show Module.finrank F (LinearMap.ker (Shells.depLin (2 ^ (e + 1)) R)) = 0 by omega,
      show R.card - 6 = 0 by omega]
    push_cast
    ring

open scoped Classical in
/-- The dual codewords with support exactly `S`, by Möbius inversion. -/
theorem card_dual_supp_eq (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (S : Finset (Option F)) :
    ((univ.filter fun y : Option F → F =>
        y ∈ dualCode (evalCode (F := F) (2 ^ (e + 1))) ∧ supp y = S).card : ℤ) =
      ∑ R ∈ S.powerset, (-1 : ℤ) ^ (S.card - R.card) * ((Fintype.card F : ℤ) ^ (R.card - 6) +
        if R ∈ dependentSixSets (2 ^ (e + 1)) then (Fintype.card F : ℤ) - 1 else 0) := by
  have h := card_filter_eq_moebius
    (univ.filter fun y : Option F → F => y ∈ dualCode (evalCode (F := F) (2 ^ (e + 1)))) supp S
  rw [filter_filter] at h
  rw [h]
  refine sum_congr rfl fun R _ => ?_
  rw [← card_depSet_eq e he hq R, filter_filter]
  congr 3

/-! ## The code -/

/-- Evaluation of the members of `W_σ` is injective. -/
theorem formEval_wForm_injective (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    Function.Injective fun c : Fin 6 → F => formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) := by
  have hτ := three_le_sigma e he
  intro c c' h
  simp only at h
  rw [← codeword_eq_formEval hτ, ← codeword_eq_formEval hτ] at h
  have h0 : formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) (c - c')) = 0 := by
    rw [← codeword_eq_formEval hτ]
    funext x
    have := congrFun h x
    simp only [codeword, Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.zero_apply] at this ⊢
    rw [this, sub_self]
  by_contra hne
  have hc : c - c' ≠ 0 := sub_ne_zero.2 hne
  have h6 := (lem_3_3_2 e he hq _ hc).2.1
  have hall : zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) (c - c')) = univ := by
    ext x
    simp [zeroSet, h0]
  rw [hall, card_univ, Fintype.card_option] at h6
  have := card_option_ge (F := F) e he hq
  omega

open scoped Classical in
/-- Codewords of weight `n - j` correspond to members with exactly `j` zeros. -/
theorem card_code_eq (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (j : ℕ)
    (hj : j ≤ 6) :
    (univ.filter fun x : Option F → F =>
        x ∈ evalCode (F := F) (2 ^ (e + 1)) ∧ (supp x).card = Fintype.card F + 1 - j).card =
      (univ.filter fun c : Fin 6 → F =>
        (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = j).card := by
  have hτ := three_le_sigma e he
  have hq32 := card_option_ge (F := F) e he hq
  symm
  refine card_bij (fun c _ => formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)) ?_ ?_ ?_
  · intro c hc
    rw [mem_filter] at hc ⊢
    refine ⟨mem_univ _, (mem_evalCode_iff hτ _).2 ⟨c, rfl⟩, ?_⟩
    rw [card_supp_formEval, hc.2]
  · intro c₁ _ c₂ _ h
    exact formEval_wForm_injective e he hq h
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨c, rfl⟩ := (mem_evalCode_iff hτ x).1 hx.2.1
    refine ⟨c, ?_, rfl⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have h1 := hx.2.2
    rw [card_supp_formEval] at h1
    have h2 := card_le_univ (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c))
    rw [Fintype.card_option] at h2
    omega

open scoped Classical in
/-- `M_z`: double counting the pairs `(c ≠ 0, Z)` with `|Z| = z`, `Z ⊆ Z(c)`. -/
theorem sum_choose_card_zeroSet (σ z : ℕ) (hτ : 3 ≤ σ) :
    ∑ c ∈ univ.filter (fun c : Fin 6 → F => c ≠ 0), (zeroSet (σ + 2) (wForm σ c)).card.choose z =
      ∑ Z ∈ (univ : Finset (Option F)).powersetCard z,
        (univ.filter fun c : Fin 6 → F => c ∈ vanishing σ Z ∧ c ≠ 0).card := by
  have h1 : ∀ c ∈ univ.filter (fun c : Fin 6 → F => c ≠ 0),
      (zeroSet (σ + 2) (wForm σ c)).card.choose z =
        (((univ : Finset (Option F)).powersetCard z).filter
          fun Z => Z ⊆ zeroSet (σ + 2) (wForm σ c)).card := by
    intro c _
    rw [card_powersetCard_filter_subset]
  rw [sum_congr rfl h1, sum_card_filter_comm (r := fun c Z => Z ⊆ zeroSet (σ + 2) (wForm σ c))]
  refine sum_congr rfl fun Z _ => ?_
  rw [filter_filter]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_vanishing_iff_subset hτ]
  tauto

open scoped Classical in
/-- `M_z = C(n,z) (q^{6-z} - 1)` for `z ≤ 5`: any five points are independent. -/
theorem sum_vanishing_le_five (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (z : ℕ)
    (hz : z ≤ 5) :
    ∑ Z ∈ (univ : Finset (Option F)).powersetCard z,
        (univ.filter fun c : Fin 6 → F => c ∈ vanishing (2 ^ (e + 1)) Z ∧ c ≠ 0).card =
      (Fintype.card F + 1).choose z * (Fintype.card F ^ (6 - z) - 1) := by
  have H5 := prop_3_4_1 e he hq (2 ^ (e + 1)) (Or.inr rfl)
  have hcard5 := five_le_card_option (F := F) e he hq
  rw [sum_congr rfl (g := fun _ => Fintype.card F ^ (6 - z) - 1), sum_const, card_powersetCard,
    card_univ, Fintype.card_option, smul_eq_mul]
  intro Z hZ
  rw [mem_powersetCard] at hZ
  rw [card_filter_mem_ne_zero]
  have := finrank_vanishing_of_not_dependent
    (not_dependent_of_card_le H5 hcard5 Z (by rw [hZ.2]; exact hz))
  rw [show Module.finrank F (vanishing (2 ^ (e + 1)) Z) = 6 - z by omega]

open scoped Classical in
/-- `M_6 = (q - 1) b`: a 6-set carries a line of members iff it is a block. -/
theorem sum_vanishing_six (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    ∑ Z ∈ (univ : Finset (Option F)).powersetCard 6,
        (univ.filter fun c : Fin 6 → F => c ∈ vanishing (2 ^ (e + 1)) Z ∧ c ≠ 0).card =
      (dependentSixSets (F := F) (2 ^ (e + 1))).card * (Fintype.card F - 1) := by
  have H5 := prop_3_4_1 e he hq (2 ^ (e + 1)) (Or.inr rfl)
  have h1 : ∀ Z ∈ (univ : Finset (Option F)).powersetCard 6,
      (univ.filter fun c : Fin 6 → F => c ∈ vanishing (2 ^ (e + 1)) Z ∧ c ≠ 0).card =
        if Z ∈ dependentSixSets (F := F) (2 ^ (e + 1)) then Fintype.card F - 1 else 0 := by
    intro Z hZ
    rw [mem_powersetCard] at hZ
    rw [card_filter_mem_ne_zero]
    split_ifs with hD
    · obtain ⟨T, hTZ, hT⟩ := exists_subset_card_eq (show 4 ≤ Z.card by omega)
      rw [finrank_vanishing_block H5 hT hD hTZ, pow_one]
    · have hnd : ¬ Dependent (2 ^ (e + 1)) Z := fun hdep =>
        hD ((mem_dependentSixSets _ Z).2 ⟨hZ.2, hdep⟩)
      have := finrank_vanishing_of_not_dependent hnd
      rw [show Module.finrank F (vanishing (2 ^ (e + 1)) Z) = 0 by omega, pow_zero, Nat.sub_self]
  rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul]
  congr 2
  ext Z
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_iff_right_iff_imp]
  intro hZ
  exact ((mem_dependentSixSets _ Z).1 hZ).1

open scoped Classical in
/-- Binomial inversion: the members with exactly `j ≤ 6` zeros. -/
theorem card_zeroSet_eq_inv (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (j : ℕ)
    (hj : j ≤ 6) :
    ((univ.filter fun c : Fin 6 → F =>
        (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = j).card : ℤ) =
      ∑ z ∈ Icc j 6, (-1 : ℤ) ^ (z - j) * (z.choose j : ℤ) *
        ((∑ c ∈ univ.filter (fun c : Fin 6 → F => c ≠ 0),
          (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card.choose z : ℕ) : ℤ) := by
  have hq32 := card_option_ge (F := F) e he hq
  simp only [Nat.cast_sum, mul_sum]
  rw [sum_comm]
  have h1 : ∀ c ∈ univ.filter (fun c : Fin 6 → F => c ≠ 0),
      ∑ z ∈ Icc j 6, (-1 : ℤ) ^ (z - j) * (z.choose j : ℤ) *
        (((zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card.choose z : ℕ) : ℤ) =
      if (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = j then 1 else 0 := by
    intro c hc
    have h6 := (lem_3_3_2 e he hq c (mem_filter.1 hc).2).2.1
    exact binom_inv_six j (by omega) _ (by omega)
  rw [sum_congr rfl h1, sum_boole, filter_filter]
  congr 2
  ext c
  simp only [mem_filter, mem_univ, true_and, iff_and_self]
  rintro hcj rfl
  rw [Shells.zeroSet_wForm_zero, card_univ, Fintype.card_option] at hcj
  omega

end Specific

end WeightDistribution

open WeightDistribution

open scoped Classical in
/-- Corollary 3.8(2): the weight distribution of `C_σ^⊥`. For every `w`, `C_σ^⊥` has
`C(n,w) ∑_{r=0}^{w} (-1)^{w-r} C(w,r) q^{max(r-6,0)} + (-1)^w (q-1) b C(n-6, w-6)` codewords of weight
`w`, the last term being `0` for `w < 6`. -/
theorem cor_3_8_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (w : ℕ) :
    (((univ.filter fun x : Option F → F =>
        x ∈ dualCode (evalCode (F := F) (2 ^ (e + 1))) ∧ (supp x).card = w).card : ℕ) : ℤ) =
      ((Fintype.card F + 1).choose w : ℤ) *
          ∑ r ∈ range (w + 1), (-1 : ℤ) ^ (w - r) * (w.choose r : ℤ) * (Fintype.card F : ℤ) ^ (r - 6) +
        (if 6 ≤ w then (-1 : ℤ) ^ w * ((Fintype.card F : ℤ) - 1) *
            (((Fintype.card F - 8) * (Fintype.card F + 1).choose 4 / 30 : ℕ) : ℤ) *
            ((Fintype.card F + 1 - 6).choose (w - 6) : ℤ)
          else 0) := by
  rw [← card_dependentSixSets e he hq]
  set D := dependentSixSets (F := F) (2 ^ (e + 1)) with hD
  -- split by the support
  have hfib : (univ.filter fun x : Option F → F =>
        x ∈ dualCode (evalCode (F := F) (2 ^ (e + 1))) ∧ (supp x).card = w).card =
      ∑ S ∈ (univ : Finset (Option F)).powersetCard w,
        (univ.filter fun y : Option F → F =>
          y ∈ dualCode (evalCode (F := F) (2 ^ (e + 1))) ∧ supp y = S).card := by
    rw [card_eq_sum_card_fiberwise (f := supp) (t := (univ : Finset (Option F)).powersetCard w)]
    · refine sum_congr rfl fun S hS => ?_
      rw [mem_powersetCard] at hS
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hy, -⟩, hyS⟩
        exact ⟨hy, hyS⟩
      · rintro ⟨hy, rfl⟩
        exact ⟨⟨hy, hS.2⟩, rfl⟩
    · intro y hy
      rw [mem_coe, mem_filter] at hy
      rw [mem_coe, mem_powersetCard]
      exact ⟨subset_univ _, hy.2.2⟩
  -- one support
  have hS : ∀ S ∈ (univ : Finset (Option F)).powersetCard w,
      ((univ.filter fun y : Option F → F =>
          y ∈ dualCode (evalCode (F := F) (2 ^ (e + 1))) ∧ supp y = S).card : ℤ) =
        ∑ r ∈ range (w + 1), (-1 : ℤ) ^ (w - r) * (w.choose r : ℤ) * (Fintype.card F : ℤ) ^ (r - 6) +
          ((D.filter fun B => B ⊆ S).card : ℤ) * ((-1 : ℤ) ^ w * ((Fintype.card F : ℤ) - 1)) := by
    intro S hS
    rw [mem_powersetCard] at hS
    rw [card_dual_supp_eq e he hq S, hS.2]
    simp only [mul_add, sum_add_distrib]
    congr 1
    · have h := sum_powerset_apply_card
        (fun k => (-1 : ℤ) ^ (w - k) * (Fintype.card F : ℤ) ^ (k - 6)) (x := S)
      beta_reduce at h
      rw [h, hS.2]
      refine sum_congr rfl fun r _ => ?_
      rw [nsmul_eq_mul]
      ring
    · have h1 : ∀ R ∈ S.powerset, (-1 : ℤ) ^ (w - R.card) *
          (if R ∈ D then (Fintype.card F : ℤ) - 1 else 0) =
          if R ∈ D then (-1 : ℤ) ^ w * ((Fintype.card F : ℤ) - 1) else 0 := by
        intro R hR
        split_ifs with hRD
        · have hR6 := ((mem_dependentSixSets _ R).1 hRD).1
          have hle : R.card ≤ w := hS.2 ▸ card_le_card (mem_powerset.1 hR)
          rw [neg_one_pow_sub_eq hle, hR6]
          ring
        · ring
      have hfe : S.powerset.filter (fun R => R ∈ D) = D.filter (fun B => B ⊆ S) := by
        ext R
        simp [and_comm]
      rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul, hfe]
  rw [hfib, Nat.cast_sum, sum_congr rfl hS, sum_add_distrib, sum_const, card_powersetCard, card_univ,
    Fintype.card_option, nsmul_eq_mul, ← sum_mul]
  -- the blocks inside the supports
  have hsw : ∑ S ∈ (univ : Finset (Option F)).powersetCard w, (D.filter fun B => B ⊆ S).card =
      D.card * (if 6 ≤ w then (Fintype.card F + 1 - 6).choose (w - 6) else 0) := by
    rw [sum_card_filter_comm (r := fun S B => B ⊆ S)]
    rw [sum_congr rfl (g := fun _ => if 6 ≤ w then (Fintype.card F + 1 - 6).choose (w - 6) else 0)]
    · rw [sum_const, smul_eq_mul]
    · intro B hB
      rw [card_powersetCard_filter_superset, ((mem_dependentSixSets _ B).1 hB).1,
        Fintype.card_option]
  have hsw' : ∑ S ∈ (univ : Finset (Option F)).powersetCard w,
      ((D.filter fun B => B ⊆ S).card : ℤ) =
      (D.card : ℤ) * (if 6 ≤ w then ((Fintype.card F + 1 - 6).choose (w - 6) : ℤ) else 0) := by
    rw [← Nat.cast_sum, hsw]
    split_ifs <;> push_cast <;> ring
  rw [hsw']
  split_ifs <;> ring

open scoped Classical in
/-- Corollary 3.8(1): the weight distribution of `C_σ`. With `n = q + 1` and `b = (q-8) C(q+1,4) / 30`
blocks, `b` is the number of blocks of `D_σ`, and `C_σ` has `A_{n-j} = ∑_{z=j}^{6} (-1)^{z-j} C(z,j) M_z`
codewords of weight `n - j` for `0 ≤ j ≤ 6`, where `M_z = C(n,z) (q^{6-z} - 1)` for `z ≤ 5` and
`M_6 = (q-1) b`, and none of weight `1, …, n-7`. -/
theorem cor_3_8_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6).card =
      (Fintype.card F - 8) * (Fintype.card F + 1).choose 4 / 30 ∧
    (∀ j ≤ 6,
      (((univ.filter fun x : Option F → F =>
          x ∈ evalCode (F := F) (2 ^ (e + 1)) ∧ (supp x).card = Fintype.card F + 1 - j).card : ℕ) : ℤ) =
        ∑ z ∈ Icc j 6, (-1 : ℤ) ^ (z - j) * (z.choose j : ℤ) *
          (if z ≤ 5 then ((Fintype.card F + 1).choose z : ℤ) * ((Fintype.card F : ℤ) ^ (6 - z) - 1)
           else ((Fintype.card F : ℤ) - 1) *
             (((Fintype.card F - 8) * (Fintype.card F + 1).choose 4 / 30 : ℕ) : ℤ))) ∧
      ∀ w, 1 ≤ w → w + 7 ≤ Fintype.card F + 1 →
        (univ.filter fun x : Option F → F =>
          x ∈ evalCode (F := F) (2 ^ (e + 1)) ∧ (supp x).card = w).card = 0 := by
  have hτ := three_le_sigma e he
  have hq32 := card_option_ge (F := F) e he hq
  refine ⟨by rw [(prop_3_4 e he hq).2.1]; exact card_dependentSixSets e he hq,
    fun j hj => ?_, fun w hw1 hw7 => ?_⟩
  · rw [card_code_eq e he hq j hj, card_zeroSet_eq_inv e he hq j hj]
    refine sum_congr rfl fun z hz => ?_
    rw [mem_Icc] at hz
    congr 1
    rw [sum_choose_card_zeroSet _ z hτ]
    split_ifs with hz5
    · rw [sum_vanishing_le_five e he hq z hz5]
      have h1 : 1 ≤ Fintype.card F ^ (6 - z) := Nat.one_le_pow _ _ (by omega)
      push_cast [h1]
      ring
    · obtain rfl : z = 6 := by omega
      rw [sum_vanishing_six e he hq, card_dependentSixSets e he hq]
      have h1 : 1 ≤ Fintype.card F := by omega
      push_cast [h1]
      ring
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨hx, hxw⟩
    obtain ⟨c, rfl⟩ := (mem_evalCode_iff hτ x).1 hx
    rw [card_supp_formEval] at hxw
    by_cases hc : c = 0
    · subst hc
      rw [Shells.zeroSet_wForm_zero, card_univ, Fintype.card_option] at hxw
      omega
    · have := (lem_3_3_2 e he hq c hc).2.1
      omega

end NMDSFourDesigns.Formal
