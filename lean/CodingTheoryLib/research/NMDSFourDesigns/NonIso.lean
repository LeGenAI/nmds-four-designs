import CodingTheoryLib.research.NMDSFourDesigns.NonIsoCore
import CodingTheoryLib.research.NMDSFourDesigns.Main

/-!
# Theorem 1.2 and Corollary 4.4

`NonIsoCore.lean` with the inputs of Propositions 3.4 and 3.5, and Lemma 4.2 either from the cited
overgroup property (`thm_1_2`, `cor_4_4`) or from it as a hypothesis (`*_of_overgroup`).
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial
open scoped Pointwise

/-- Theorem 1.2 as in the paper. -/
theorem thm_1_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    autGroup (dependentSixSets (F := F) (2 ^ (e + 1))) = PGammaL F ∧
      autGroup (dependentSixSets (F := F) 4) = PGammaL F ∧
      ∀ π : Equiv.Perm (Option F), π • dependentSixSets (F := F) (2 ^ (e + 1)) ≠ dependentSixSets 4 :=
  thm_1_2_of e he hq (eq_3_1 e he hq) (unpaired_card_five e he hq) (fun D k => lem_4_2 e he hq D k)

/-- Theorem 1.2, with the cited overgroup property as a hypothesis. -/
theorem thm_1_2_of_overgroup {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (hover : OvergroupProperty F) :
    autGroup (dependentSixSets (F := F) (2 ^ (e + 1))) = PGammaL F ∧
      autGroup (dependentSixSets (F := F) 4) = PGammaL F ∧
      ∀ π : Equiv.Perm (Option F), π • dependentSixSets (F := F) (2 ^ (e + 1)) ≠ dependentSixSets 4 :=
  thm_1_2_of e he hq (eq_3_1 e he hq) (unpaired_card_five e he hq)
    (fun D k => lem_4_2_of_overgroup e he hq hover D k)

/-- Corollary 4.4 as in the paper. -/
theorem cor_4_4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    ¬ SemilinearlyEquivalent (dualCode (evalCode (F := F) (2 ^ (e + 1)))) (dualCode (evalCode (F := F) 4)) ∧
      ¬ SemilinearlyEquivalent (evalCode (F := F) (2 ^ (e + 1))) (evalCode (F := F) 4) ∧
      ∀ τ ∈ ({4, 2 ^ (e + 1)} : Finset ℕ),
        {π : Equiv.Perm (Option F) | ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
          semilinearMap π scal φ '' (dualCode (evalCode (F := F) τ) : Set (Option F → F)) =
            dualCode (evalCode (F := F) τ)} = (PGammaL F : Set (Equiv.Perm (Option F))) :=
  cor_4_4_of e he hq (eq_3_1 e he hq) (unpaired_card_five e he hq) (prop_3_4 e he hq).2.1
    (prop_3_4 e he hq).2.2.1 (fun D k => lem_4_2 e he hq D k)

/-- Corollary 4.4, with the cited overgroup property as a hypothesis. -/
theorem cor_4_4_of_overgroup {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (hover : OvergroupProperty F) :
    ¬ SemilinearlyEquivalent (dualCode (evalCode (F := F) (2 ^ (e + 1)))) (dualCode (evalCode (F := F) 4)) ∧
      ¬ SemilinearlyEquivalent (evalCode (F := F) (2 ^ (e + 1))) (evalCode (F := F) 4) ∧
      ∀ τ ∈ ({4, 2 ^ (e + 1)} : Finset ℕ),
        {π : Equiv.Perm (Option F) | ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
          semilinearMap π scal φ '' (dualCode (evalCode (F := F) τ) : Set (Option F → F)) =
            dualCode (evalCode (F := F) τ)} = (PGammaL F : Set (Equiv.Perm (Option F))) :=
  cor_4_4_of e he hq (eq_3_1 e he hq) (unpaired_card_five e he hq) (prop_3_4 e he hq).2.1
    (prop_3_4 e he hq).2.2.1 (fun D k => lem_4_2_of_overgroup e he hq hover D k)

end NMDSFourDesigns.Formal
