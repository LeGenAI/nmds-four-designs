import CodingTheoryLib.research.NMDSFourDesigns.Invariance
import CodingTheoryLib.research.NMDSFourDesigns.Zeros

/-!
# Theorem 1.1(1)(2), from Proposition 3.4, equation (3) and Proposition 3.5

The inputs from Propositions 3.4 and 3.5 enter as hypotheses here; `Main.lean` instantiates them.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial
open scoped Pointwise

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The support of the codeword of a member is the complement of its zero set. -/
theorem supp_formEval (d : ℕ) (f : F[X]) : supp (formEval d f) = univ \ zeroSet d f := by
  ext x
  simp [supp, zeroSet]

theorem card_supp_formEval (d : ℕ) (f : F[X]) :
    (supp (formEval d f)).card = Fintype.card F + 1 - (zeroSet d f).card := by
  rw [supp_formEval, card_univ_diff, Fintype.card_option]

theorem card_option_ge (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    32 ≤ Fintype.card F := by
  rw [hq]
  calc 32 = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ (2 * e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The design part of Theorem 1.1(2), from equation (3) and `N₅ = 5`. -/
theorem thm_1_1_2_of (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (hW : weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 = dependentSixSets (2 ^ (e + 1)))
    (heq : ∀ T : Finset (Option F), T.card = 4 →
      Fintype.card F - 3 =
        2 * ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card +
          (univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card)
    (hN5 : ∀ T : Finset (Option F), T.card = 4 →
      (univ.filter fun u => u ∉ T ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card = 5) :
    core.BlockDesign (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6) 4 6
        ((Fintype.card F - 8) / 2) ∧
      ∀ π ∈ PGammaL F, π • weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 =
        weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 := by
  have hq32 := card_option_ge (F := F) e he hq
  refine ⟨⟨by norm_num, by rw [Fintype.card_option]; omega, fun B hB => ?_, fun T hT => ?_⟩,
    weightShell_dual_invariant (2 ^ (e + 1)) (e + 1) (by omega) rfl 6⟩
  · exact ((mem_weightShell _ 6 B).1 hB).1
  · rw [core.blockIncidence, hW]
    have h1 := heq T hT
    rw [hN5 T hT] at h1
    omega

/-- Blocks exist: through every 4-set there are `(q-8)/2 > 0` of them. -/
theorem dependentSixSets_nonempty_of (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (heq : ∀ T : Finset (Option F), T.card = 4 →
      Fintype.card F - 3 =
        2 * ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card +
          (univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card)
    (hN5 : ∀ T : Finset (Option F), T.card = 4 →
      (univ.filter fun u => u ∉ T ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card = 5) :
    (dependentSixSets (F := F) (2 ^ (e + 1))).Nonempty := by
  have hq32 := card_option_ge (F := F) e he hq
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Option F))) (n := 4)
    (by rw [card_univ, Fintype.card_option]; omega)
  have h1 := heq T hT
  rw [hN5 T hT] at h1
  have hpos : 0 < ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card := by omega
  obtain ⟨B, hB⟩ := card_pos.1 hpos
  exact ⟨B, (mem_filter.1 hB).1⟩

/-- Theorem 1.1(1), from Proposition 3.4 and the existence of blocks. -/
theorem thm_1_1_1_of (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (h5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent (2 ^ (e + 1)) S)
    (hW : weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 = dependentSixSets (2 ^ (e + 1)))
    (hZ : ∀ S : Finset (Option F), S.card = 6 →
      (Dependent (2 ^ (e + 1)) S ↔
        ∃ c : Fin 6 → F, c ≠ 0 ∧ zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) = S))
    (hne : (dependentSixSets (F := F) (2 ^ (e + 1))).Nonempty) :
    Module.finrank F (evalCode (F := F) (2 ^ (e + 1))) = 6 ∧
      IsMinDist (evalCode (F := F) (2 ^ (e + 1))) (Fintype.card F - 5) ∧
      Module.finrank F (dualCode (evalCode (F := F) (2 ^ (e + 1)))) = Fintype.card F - 5 ∧
      IsMinDist (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 ∧
      NearMDS (evalCode (F := F) (2 ^ (e + 1))) := by
  set σ := 2 ^ (e + 1) with hσ
  have hq32 := card_option_ge (F := F) e he hq
  have hσ3 : 3 ≤ σ := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Zero sets of nonzero members have at most six points.
  have hzs : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (σ + 2) (wForm σ c)).card ≤ 6 :=
    fun c hc => (lem_3_3_2 e he hq c hc).2.1
  -- Codewords are the evaluations of members.
  have hcw : ∀ x, x ∈ evalCode (F := F) σ ↔ ∃ c : Fin 6 → F, formEval (σ + 2) (wForm σ c) = x :=
    mem_evalCode_iff hσ3
  -- A nonzero member gives a nonzero codeword of weight `q + 1 - |Z|`.
  have hwt : ∀ c : Fin 6 → F, c ≠ 0 →
      (supp (formEval (σ + 2) (wForm σ c))).card = Fintype.card F + 1 - (zeroSet (σ + 2) (wForm σ c)).card :=
    fun c _ => card_supp_formEval _ _
  have hne0 : ∀ c : Fin 6 → F, formEval (σ + 2) (wForm σ c) = 0 → c = 0 := by
    intro c h
    by_contra hc
    have hall : zeroSet (σ + 2) (wForm σ c) = univ := by
      ext x; simp [zeroSet, h]
    have := hzs c hc
    rw [hall, card_univ, Fintype.card_option] at this
    omega
  -- dimension 6
  have hdim : Module.finrank F (evalCode (F := F) σ) = 6 := by
    rw [evalCode_eq_range]
    have hinj : Function.Injective (evalLin (F := F) σ) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      apply hne0
      rw [← codeword_eq_formEval hσ3]
      funext x
      have := congrFun hc x
      rw [evalLin_apply] at this
      simpa [codeword] using this
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hdual : Module.finrank F (dualCode (evalCode (F := F) σ)) = Fintype.card F - 5 := by
    have := finrank_evalCode_add_finrank_dual (F := F) σ
    omega
  obtain ⟨B, hB⟩ := hne
  have hB6 := (mem_dependentSixSets σ B).1 hB
  have hminC : IsMinDist (evalCode (F := F) σ) (Fintype.card F - 5) := by
    refine ⟨?_, fun x hx hx0 => ?_⟩
    · obtain ⟨c, hc, hZc⟩ := (hZ B hB6.1).1 hB6.2
      refine ⟨_, (hcw _).2 ⟨c, rfl⟩, fun h0 => hc (hne0 c h0), ?_⟩
      rw [hwt c hc, hZc, hB6.1]
      omega
    · obtain ⟨c, rfl⟩ := (hcw x).1 hx
      have hc : c ≠ 0 := fun h => hx0 (by subst h; funext y; simp [wForm, formEval]; rcases y <;> simp)
      rw [hwt c hc]
      have := hzs c hc
      omega
  have hminD : IsMinDist (dualCode (evalCode (F := F) σ)) 6 := by
    refine ⟨?_, fun y hy hy0 => ?_⟩
    · rw [← hW] at hB
      obtain ⟨-, y, hy, hsupp⟩ := (mem_weightShell _ 6 B).1 hB
      refine ⟨y, hy, fun h => ?_, by rw [hsupp, hB6.1]⟩
      rw [h] at hsupp
      have : B = ∅ := by rw [← hsupp]; simp [supp]
      rw [this] at hB6
      simp at hB6
    · by_contra hlt
      push_neg at hlt
      obtain ⟨S, hsub, -, hS⟩ := exists_subsuperset_card_eq (s := supp y) (t := univ) (n := 5)
        (subset_univ _) (by omega) (by rw [card_univ, Fintype.card_option]; omega)
      exact h5 S hS ((dependent_iff_exists_dual σ S).2 ⟨y, hy, hy0, hsub⟩)
  refine ⟨hdim, hminC, hdual, hminD, ?_, ?_⟩
  · unfold AlmostMDS
    rw [Fintype.card_option, hdim]
    convert hminC using 1
  · unfold AlmostMDS
    rw [Fintype.card_option, hdual]
    convert hminD using 1
    omega

end NMDSFourDesigns.Formal
