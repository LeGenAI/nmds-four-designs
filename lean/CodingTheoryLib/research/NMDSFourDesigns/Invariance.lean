import CodingTheoryLib.research.NMDSFourDesigns.Codes
import CodingTheoryLib.research.NMDSFourDesigns.Transport

/-!
# `PΓL(2,q)`-invariance of dependent sets and dual weight shells

By Lemma 2.8(2), every element of `PΓL(2,q)` is induced by a semilinear map carrying `C_τ` onto itself;
such a map carries dual codewords to dual codewords and moves their supports by the permutation.
-/

namespace NMDSFourDesigns.Formal

open Finset
open scoped Pointwise

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

theorem weightShell_dual_invariant (τ j : ℕ) (hj : 2 ≤ j) (hτ : τ = 2 ^ j) (w : ℕ) :
    ∀ π ∈ PGammaL F, π • weightShell (dualCode (evalCode (F := F) τ)) w =
      weightShell (dualCode (evalCode (F := F) τ)) w := by
  intro π hπ
  refine smul_eq_of_forall_mem (PGammaL F) _ (fun ρ hρ S hS => ?_) π hπ
  obtain ⟨scal, φ, h⟩ := (lem_2_8_2 (F := F) τ j hj hτ).1 ρ hρ
  exact semilinear_dual_weightShell (evalCode τ) ρ scal φ h w S hS

theorem dependent_image (τ j : ℕ) (hj : 2 ≤ j) (hτ : τ = 2 ^ j) (π : Equiv.Perm (Option F))
    (hπ : π ∈ PGammaL F) (S : Finset (Option F)) (hS : Dependent τ S) :
    Dependent τ (S.image π) := by
  obtain ⟨scal, φ, h⟩ := (lem_2_8_2 (F := F) τ j hj hτ).1 π hπ
  obtain ⟨y, hy, hy0, hyS⟩ := (dependent_iff_exists_dual τ S).1 hS
  obtain ⟨hy', hsupp⟩ := semilinear_dual (evalCode τ) π scal φ h y hy
  refine (dependent_iff_exists_dual τ _).2 ⟨_, hy', ?_, ?_⟩
  · intro h0
    apply hy0
    funext x
    by_contra hx
    have hmem : π x ∈ supp (semilinearMap π (fun k => (scal k)⁻¹) φ y) := by
      rw [hsupp]
      exact mem_image_of_mem π (by simpa [supp] using hx)
    simp [h0, supp] at hmem
  · rw [hsupp]
    exact image_subset_image hyS

theorem dependentSixSets_invariant (τ j : ℕ) (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    ∀ π ∈ PGammaL F, π • dependentSixSets (F := F) τ = dependentSixSets τ := by
  intro π hπ
  refine smul_eq_of_forall_mem (PGammaL F) _ (fun ρ hρ S hS => ?_) π hπ
  rw [mem_dependentSixSets] at hS ⊢
  exact ⟨by rw [card_image_of_injective _ ρ.injective, hS.1],
    dependent_image τ j hj hτ ρ hρ S hS.2⟩

end NMDSFourDesigns.Formal
