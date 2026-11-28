import CodingTheoryLib.research.NMDSFourDesigns.Invariance

/-!
# Theorem 4.5(2), reduced to normalized `4`-sets

`D_σ` and `D₄` are `PΓL(2,q)`-invariant (`dependentSixSets_invariant`, via `dependent_image`), and
`PGL(2,q)` is `3`-transitive, so a `5`-set may be moved to `{∞, 0, 1, c, u}`. Such a set lies in a
block iff `u` is not an unpaired point of `T = {∞, 0, 1, c}`; so if the unpaired points of every
`T = {∞, 0, 1, c}` agree for `D_σ` and `D₄` (Theorem 4.5(1)), the two designs cover the same `5`-sets.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

section FiveSetsCover

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Being covered by a block of `D_τ` is invariant under `PΓL(2,q)`. -/
private theorem fsc_covered_iff_image (τ j : ℕ) (hj : 2 ≤ j) (hτ : τ = 2 ^ j)
    (π : Equiv.Perm (Option F)) (hπ : π ∈ PGammaL F) (S : Finset (Option F)) :
    (∃ B ∈ dependentSixSets (F := F) τ, S ⊆ B) ↔
      ∃ B ∈ dependentSixSets (F := F) τ, S.image π ⊆ B := by
  have hmem : ∀ ρ : Equiv.Perm (Option F), ρ ∈ PGammaL F → ∀ B ∈ dependentSixSets (F := F) τ,
      B.image ρ ∈ dependentSixSets (F := F) τ := by
    intro ρ hρ B hB
    rw [mem_dependentSixSets] at hB ⊢
    exact ⟨by rw [card_image_of_injective _ ρ.injective, hB.1],
      dependent_image τ j hj hτ ρ hρ B hB.2⟩
  constructor
  · rintro ⟨B, hB, hSB⟩
    exact ⟨B.image π, hmem π hπ B hB, image_subset_image hSB⟩
  · rintro ⟨B, hB, hSB⟩
    refine ⟨B.image ⇑(π⁻¹), hmem π⁻¹ ((PGammaL F).inv_mem hπ) B hB, fun x hx => ?_⟩
    exact mem_image.2 ⟨π x, hSB (mem_image_of_mem π hx), Equiv.symm_apply_apply π x⟩

omit [CharP F 2] in
/-- `T ∪ {u}` lies in a block iff `u` is not an unpaired point of `T`. -/
private theorem fsc_covered_iff_not_unpaired (D : Finset (Finset (Option F)))
    (T : Finset (Option F)) (u : Option F) (huT : u ∉ T) :
    (∃ B ∈ D, insert u T ⊆ B) ↔
      u ∉ univ.filter fun u => u ∉ T ∧ ∀ B ∈ D, T ⊆ B → u ∉ B := by
  rw [mem_filter]
  constructor
  · rintro ⟨B, hB, hsub⟩ ⟨-, -, hno⟩
    exact hno B hB ((subset_insert u T).trans hsub) (hsub (mem_insert_self u T))
  · intro hn
    by_contra hne
    apply hn
    refine ⟨mem_univ _, huT, fun B hB hTB huB => hne ⟨B, hB, insert_subset huB hTB⟩⟩

omit [CharP F 2] in
/-- A `5`-set through `∞`, `0`, `1` is `{∞, 0, 1, c, u}` with `c, u ∉ {0, 1}` distinct. -/
private theorem fsc_normal_form (S : Finset (Option F)) (hS : S.card = 5) (hN : none ∈ S)
    (h0 : some 0 ∈ S) (h1 : some 1 ∈ S) :
    ∃ c u : F, c ≠ 0 ∧ c ≠ 1 ∧ some u ∉ ({none, some 0, some 1, some c} : Finset (Option F)) ∧
      S = insert (some u) ({none, some 0, some 1, some c} : Finset (Option F)) := by
  have hsub3 : ({none, some 0, some 1} : Finset (Option F)) ⊆ S := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hN
    · exact h0
    · exact h1
  have h3 : ({none, some 0, some 1} : Finset (Option F)).card = 3 := by simp
  have hRcard : (S \ {none, some 0, some 1}).card = 2 := by
    rw [card_sdiff_of_subset hsub3, hS, h3]
  obtain ⟨a, b, hab, hR⟩ := card_eq_two.1 hRcard
  have ha : a ∈ S \ {none, some 0, some 1} := by rw [hR]; simp
  have hb : b ∈ S \ {none, some 0, some 1} := by rw [hR]; simp
  rw [mem_sdiff] at ha hb
  obtain ⟨haS, haT⟩ := ha
  obtain ⟨hbS, hbT⟩ := hb
  rcases a with _ | c
  · simp at haT
  rcases b with _ | u
  · simp at hbT
  simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or,
    not_or] at haT hbT
  have hcu : c ≠ u := fun h => hab (by rw [h])
  refine ⟨c, u, haT.1, haT.2, ?_, ?_⟩
  · simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or, not_or]
    exact ⟨hbT.1, hbT.2, Ne.symm hcu⟩
  · ext w
    constructor
    · intro hw
      by_cases hw3 : w ∈ ({none, some 0, some 1} : Finset (Option F))
      · simp only [mem_insert, mem_singleton] at hw3 ⊢
        tauto
      · have : w ∈ S \ {none, some 0, some 1} := mem_sdiff.2 ⟨hw, hw3⟩
        rw [hR] at this
        simp only [mem_insert, mem_singleton] at this ⊢
        tauto
    · intro hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hbS
      · exact hN
      · exact h0
      · exact h1
      · exact haS

end FiveSetsCover

/-- Theorem 4.5(2), from Theorem 4.5(1) for normalized `4`-sets `{∞, 0, 1, c}`. -/
theorem thm_4_5_2_of {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (h : ∀ c : F, c ≠ 0 → c ≠ 1 →
      (univ.filter fun u => u ∉ ({none, some 0, some 1, some c} : Finset (Option F)) ∧
        ∀ B ∈ dependentSixSets (2 ^ (e + 1)), ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B → u ∉ B) =
      (univ.filter fun u => u ∉ ({none, some 0, some 1, some c} : Finset (Option F)) ∧
        ∀ B ∈ dependentSixSets 4, ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B → u ∉ B))
    (S : Finset (Option F)) (hS : S.card = 5) :
    (∃ B ∈ dependentSixSets (2 ^ (e + 1)), S ⊆ B) ↔ ∃ B ∈ dependentSixSets 4, S ⊆ B := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (by rw [hS]; norm_num : 2 < S.card)
  obtain ⟨π, hπ, hπx, hπy, hπz⟩ := exists_PGL2_to_none_zero_one hxy hxz hyz
  have hπ' := PGL2_le_PGammaL hπ
  rw [fsc_covered_iff_image (2 ^ (e + 1)) (e + 1) (by omega) rfl π hπ' S,
    fsc_covered_iff_image 4 2 le_rfl (by norm_num) π hπ' S]
  have hS' : (S.image π).card = 5 := by rw [card_image_of_injective _ π.injective, hS]
  obtain ⟨c, u, hc0, hc1, huT, hSeq⟩ := fsc_normal_form (S.image π) hS'
    (hπx ▸ mem_image_of_mem π hx) (hπy ▸ mem_image_of_mem π hy) (hπz ▸ mem_image_of_mem π hz)
  rw [hSeq, fsc_covered_iff_not_unpaired _ _ _ huT, fsc_covered_iff_not_unpaired _ _ _ huT,
    h c hc0 hc1]

end NMDSFourDesigns.Formal
