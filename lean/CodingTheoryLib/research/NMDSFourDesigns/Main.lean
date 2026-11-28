import CodingTheoryLib.research.NMDSFourDesigns.MainCore
import CodingTheoryLib.research.NMDSFourDesigns.ZeroSets
import CodingTheoryLib.research.NMDSFourDesigns.Pencil

/-!
# Theorem 1.1(1)(2)

`MainCore.lean` with the inputs of Propositions 3.4 and 3.5 and equation (3).
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial
open scoped Pointwise

theorem unpaired_card_five {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ)
    (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    ∀ T : Finset (Option F), T.card = 4 →
      (univ.filter fun u => u ∉ T ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card = 5 := fun T hT => by
  have := (prop_3_5 e he hq T hT).2.2.2.2
  convert this using 2

/-- Theorem 1.1(1): `C_σ` is `[q+1, 6, q-5]`, `C_σ^⊥` is `[q+1, q-5, 6]`, and both are near-MDS. -/
theorem thm_1_1_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    Module.finrank F (evalCode (F := F) (2 ^ (e + 1))) = 6 ∧
      IsMinDist (evalCode (F := F) (2 ^ (e + 1))) (Fintype.card F - 5) ∧
      Module.finrank F (dualCode (evalCode (F := F) (2 ^ (e + 1)))) = Fintype.card F - 5 ∧
      IsMinDist (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 ∧
      NearMDS (evalCode (F := F) (2 ^ (e + 1))) :=
  thm_1_1_1_of e he hq (fun S hS => prop_3_4_1 e he hq _ (Or.inr rfl) S hS) (prop_3_4 e he hq).2.1
    (prop_3_4 e he hq).2.2.2
    (dependentSixSets_nonempty_of e he hq (eq_3_1 e he hq) (unpaired_card_five e he hq))

/-- Theorem 1.1(2): the weight-6 shell of `C_σ^⊥` is a `PΓL(2,q)`-invariant `4-(q+1, 6, (q-8)/2)`
design. -/
theorem thm_1_1_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    core.BlockDesign (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6) 4 6
        ((Fintype.card F - 8) / 2) ∧
      ∀ π ∈ PGammaL F, π • weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 =
        weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 :=
  thm_1_1_2_of e he hq (prop_3_4 e he hq).2.1 (eq_3_1 e he hq) (unpaired_card_five e he hq)

end NMDSFourDesigns.Formal
