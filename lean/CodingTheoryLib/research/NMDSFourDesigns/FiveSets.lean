import CodingTheoryLib.research.NMDSFourDesigns.FiveSetsTau4
import CodingTheoryLib.research.NMDSFourDesigns.FiveSetsSigma
import CodingTheoryLib.research.NMDSFourDesigns.FiveSetsCover

/-!
# Theorem 4.5: the covered 5-sets

Part 1 combines the case `τ = 4` (`FiveSetsTau4.lean`, from Proposition 4.1(2)) and the case `τ = σ`
(`FiveSetsSigma.lean`, from Lemma 3.3(2) and Propositions 3.4, 3.5); part 2 follows by `3`-transitivity
(`FiveSetsCover.lean`).
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

theorem thm_4_5_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (τ : ℕ) (hτ : τ = 4 ∨ τ = 2 ^ (e + 1)) (c : F) (hc0 : c ≠ 0)
    (hc1 : c ≠ 1) :
    (univ.filter fun u => u ∉ ({none, some 0, some 1, some c} : Finset (Option F)) ∧
        ∀ B ∈ dependentSixSets τ, ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B → u ∉ B) =
      {some (1 + c), some (c / (1 + c)), some c⁻¹, some (c ^ 2), some (c ^ (Fintype.card F / 2))} := by
  rcases hτ with rfl | rfl
  · exact unpaired_tau4 e he hq c hc0 hc1
  · exact unpaired_sigma e he hq c hc0 hc1

theorem thm_4_5_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (S : Finset (Option F)) (hS : S.card = 5) :
    (∃ B ∈ dependentSixSets (2 ^ (e + 1)), S ⊆ B) ↔ ∃ B ∈ dependentSixSets 4, S ⊆ B :=
  thm_4_5_2_of e he hq (fun c hc0 hc1 => by
    rw [thm_4_5_1 e he hq _ (Or.inr rfl) c hc0 hc1, thm_4_5_1 e he hq _ (Or.inl rfl) c hc0 hc1]) S hS

end NMDSFourDesigns.Formal
