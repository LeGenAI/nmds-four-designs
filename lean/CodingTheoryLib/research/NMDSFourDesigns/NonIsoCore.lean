import CodingTheoryLib.research.NMDSFourDesigns.MainCore
import CodingTheoryLib.research.NMDSFourDesigns.Blocks
import CodingTheoryLib.research.NMDSFourDesigns.Differ
import CodingTheoryLib.research.NMDSFourDesigns.Aut

/-!
# Theorem 1.2 and Corollary 4.4, from Propositions 3.4 and 3.5

`D₄` has a block and a non-block through `0, ∞, 1` (explicit points `c, u, v`); `D_σ` has blocks and is
not complete by equation (3) and Proposition 3.5. With Lemma 4.2 and Proposition 4.3 this gives Theorem 1.2;
semilinear maps move weight shells, which gives Corollary 4.4. The inputs from Propositions 3.4 and 3.5
enter as hypotheses here; `NonIso.lean` instantiates them.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial
open scoped Pointwise

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

theorem esymm_two_four {R : Type*} [CommRing R] (a b c d : R) :
    (univ.val.map (![a, b, c, d] : Fin 4 → R)).esymm 2 =
      a * b + a * c + a * d + b * c + b * d + c * d := by
  simp [Multiset.esymm, Fin.univ_val_map, List.ofFn_succ, Multiset.powersetCard_coe,
    List.sublistsLen, List.sublistsLenAux]
  ring

theorem injective_four {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective (![a, b, c, d] : Fin 4 → α) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; revert h; simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
        hbc.symm, hbd.symm, hcd.symm])

/-- The six points `∞, 0, x₁, …, x₄`. -/
def sixSet (x : Fin 4 → F) : Finset (Option F) :=
  insert none (insert (some 0) (univ.image fun i => some (x i)))

theorem card_sixSet (x : Fin 4 → F) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) :
    (sixSet x).card = 6 := by
  rw [sixSet, card_insert_of_notMem, card_insert_of_notMem,
    card_image_of_injective univ
      (show Function.Injective (fun i => some (x i)) from (Option.some_injective F).comp hx)]
  · simp
  · simp [hx0]
  · simp

omit [DecidableEq F] [CharP F 2] in
theorem exists_not_mem_of_card_lt (s : Finset F) (hs : s.card < Fintype.card F) : ∃ x, x ∉ s := by
  by_contra h
  push_neg at h
  have := card_le_card (fun x (_ : x ∈ (univ : Finset F)) => h x)
  rw [card_univ] at this
  omega

/-- Points `1, c, u, v, v'`, distinct and nonzero, with `e₂(1,c,u,v) = 0 ≠ e₂(1,c,u,v')`. -/
theorem exists_points (hq : 16 ≤ Fintype.card F) :
    ∃ c u v v' : F, Function.Injective (![1, c, u, v] : Fin 4 → F) ∧
      (∀ i, (![1, c, u, v] : Fin 4 → F) i ≠ 0) ∧
      (univ.val.map (![1, c, u, v] : Fin 4 → F)).esymm 2 = 0 ∧
      Function.Injective (![1, c, u, v'] : Fin 4 → F) ∧
      (∀ i, (![1, c, u, v'] : Fin 4 → F) i ≠ 0) ∧
      (univ.val.map (![1, c, u, v'] : Fin 4 → F)).esymm 2 ≠ 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨c, hc⟩ := exists_not_mem_of_card_lt ([0, 1] : List F).toFinset
    (by have := List.toFinset_card_le ([0, 1] : List F); simp at this ⊢; omega)
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, not_or, or_false] at hc
  obtain ⟨hc0, hc1⟩ := hc
  have hc1' : 1 + c ≠ 0 := fun h => hc1 (by linear_combination h - h2)
  have hq2 : (X ^ 2 - C c : F[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) c
  obtain ⟨u, hu⟩ := exists_not_mem_of_card_lt
    (([0, 1, c, 1 + c, c / (1 + c), 1 / c, c ^ 2] : List F).toFinset ∪
      (X ^ 2 - C c : F[X]).roots.toFinset) (by
      have h1 := card_union_le (([0, 1, c, 1 + c, c / (1 + c), 1 / c, c ^ 2] : List F).toFinset)
        (X ^ 2 - C c : F[X]).roots.toFinset
      have h3 : (([0, 1, c, 1 + c, c / (1 + c), 1 / c, c ^ 2] : List F).toFinset).card ≤ 7 :=
        (List.toFinset_card_le _).trans (by simp)
      have h4 : (X ^ 2 - C c : F[X]).roots.toFinset.card ≤ 2 :=
        (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_X_pow_sub_C.le)
      omega)
  simp only [mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, Multiset.mem_toFinset,
    mem_roots hq2, IsRoot, eval_sub, eval_pow, eval_X, eval_C, not_or, or_false] at hu
  obtain ⟨⟨hu0, hu1, huc, hu1c, hu2, hu3, hu4⟩, hu5⟩ := hu
  have hD : 1 + c + u ≠ 0 := fun h => hu1c (by linear_combination h - (1 + c) * h2)
  obtain ⟨v, hv⟩ : ∃ v, v = (c + u + c * u) / (1 + c + u) := ⟨_, rfl⟩
  have hvD : v * (1 + c + u) = c + u + c * u := by rw [hv]; exact div_mul_cancel₀ _ hD
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hvD
    apply hu2
    rw [eq_div_iff hc1']
    linear_combination -hvD - c * h2
  have hv1 : v ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hvD
    apply hu3
    rw [eq_div_iff hc0]
    linear_combination -hvD
  have hvc : v ≠ c := by
    intro h1
    rw [h1] at hvD
    apply hu4
    linear_combination -hvD
  have hvu : v ≠ u := by
    intro h1
    rw [h1] at hvD
    apply hu5
    linear_combination hvD
  obtain ⟨v', hv'⟩ := exists_not_mem_of_card_lt ([0, 1, c, u, v] : List F).toFinset
    (by have := List.toFinset_card_le ([0, 1, c, u, v] : List F); simp at this ⊢; omega)
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, not_or, or_false] at hv'
  obtain ⟨hv'0, hv'1, hv'c, hv'u, hv'v⟩ := hv'
  refine ⟨c, u, v, v', injective_four (Ne.symm hc1) (Ne.symm hu1) (Ne.symm hv1) (Ne.symm huc)
      (Ne.symm hvc) (Ne.symm hvu), ?_, ?_,
    injective_four (Ne.symm hc1) (Ne.symm hu1) (Ne.symm hv'1) (Ne.symm huc) (Ne.symm hv'c)
      (Ne.symm hv'u), ?_, ?_⟩
  · intro i; fin_cases i
    · exact one_ne_zero
    · exact hc0
    · exact hu0
    · exact hv0
  · rw [esymm_two_four]
    linear_combination hvD + (c + u + c * u) * h2
  · intro i; fin_cases i
    · exact one_ne_zero
    · exact hc0
    · exact hu0
    · exact hv'0
  · rw [esymm_two_four]
    intro h
    have : (v' - v) * (1 + c + u) = 0 := by linear_combination h - hvD - (c + u + c * u) * h2
    rcases mul_eq_zero.mp this with h' | h'
    · exact hv'v (sub_eq_zero.mp h')
    · exact hD h'

/-- `D₄` has a block and is not complete. -/
theorem dependentSixSets_four_nonempty_not_complete (hq : 16 ≤ Fintype.card F) :
    (dependentSixSets (F := F) 4).Nonempty ∧ ¬ IsComplete (dependentSixSets (F := F) 4) 6 := by
  obtain ⟨c, u, v, v', hx, hx0, he, hx', hx0', he'⟩ := exists_points (F := F) hq
  have hdet : ∀ x : Fin 4 → F, (Matrix.of fun i j => x i ^ ((![0, 1, 3, 4] : Fin 4 → ℕ) j)).det =
      (Matrix.vandermonde x).det * (univ.val.map x).esymm 2 := fun x =>
    (prop_4_1_tau4 (0 : Fin 6 → F) x).2
  have hdep : ∀ x : Fin 4 → F, Function.Injective x → (∀ i, x i ≠ 0) →
      (Dependent 4 (sixSet x) ↔ (univ.val.map x).esymm 2 = 0) := by
    intro x hinj hnz
    have := prop_4_1_2 (F := F) 4 le_rfl x hinj hnz
    simp only [Nat.reduceSub] at this
    rw [sixSet, this, hdet, mul_eq_zero, or_iff_right ((Matrix.det_vandermonde_ne_zero_iff).2 hinj)]
  refine ⟨⟨sixSet ![1, c, u, v], (mem_dependentSixSets 4 _).2
    ⟨card_sixSet _ hx hx0, (hdep _ hx hx0).2 he⟩⟩, fun hc => ?_⟩
  have hmem : sixSet ![1, c, u, v'] ∈ dependentSixSets (F := F) 4 := by
    rw [hc, IsComplete] at *
    exact mem_powersetCard.2 ⟨subset_univ _, card_sixSet _ hx' hx0'⟩
  exact he' ((hdep _ hx' hx0').1 ((mem_dependentSixSets 4 _).1 hmem).2)

/-- `D_σ` is not complete: an unpaired point `u` of a 4-set `T` lies in no block through `T`. -/
theorem dependentSixSets_sigma_not_complete_of (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (hN5 : ∀ T : Finset (Option F), T.card = 4 →
      (univ.filter fun u => u ∉ T ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card = 5) :
    ¬ IsComplete (dependentSixSets (F := F) (2 ^ (e + 1))) 6 := by
  intro hc
  have hq32 := card_option_ge (F := F) e he hq
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Option F))) (n := 4)
    (by rw [card_univ, Fintype.card_option]; omega)
  have hpos : 0 < (univ.filter fun u => u ∉ T ∧
      ∀ B ∈ dependentSixSets (F := F) (2 ^ (e + 1)), T ⊆ B → u ∉ B).card := by rw [hN5 T hT]; norm_num
  obtain ⟨u, hu⟩ := card_pos.1 hpos
  obtain ⟨-, huT, hun⟩ := mem_filter.1 hu
  obtain ⟨w, hw⟩ : ∃ w, w ∉ insert u T := by
    by_contra h
    push_neg at h
    have := card_le_card (fun x (_ : x ∈ (univ : Finset (Option F))) => h x)
    rw [card_univ, Fintype.card_option, card_insert_of_notMem huT, hT] at this
    omega
  have hB : insert w (insert u T) ∈ dependentSixSets (F := F) (2 ^ (e + 1)) := by
    rw [hc]
    refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rw [card_insert_of_notMem hw, card_insert_of_notMem huT, hT]
  exact hun _ hB (fun x hx => mem_insert_of_mem (mem_insert_of_mem hx))
    (mem_insert_of_mem (mem_insert_self u T))

/-- Theorem 1.2, from equation (3), `N₅ = 5` and the conclusion `hL` of Lemma 4.2. -/
theorem thm_1_2_of (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (heq : ∀ T : Finset (Option F), T.card = 4 →
      Fintype.card F - 3 =
        2 * ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card +
          (univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card)
    (hN5 : ∀ T : Finset (Option F), T.card = 4 →
      (univ.filter fun u => u ∉ T ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card = 5)
    (hL : ∀ (D : Finset (Finset (Option F))) (k : ℕ), 2 ≤ k → k ≤ Fintype.card F - 1 →
      (∀ B ∈ D, B.card = k) → D.Nonempty → (∀ π ∈ PGammaL F, π • D = D) → ¬ IsComplete D k →
      autGroup D = PGammaL F ∧
        Subgroup.normalizer (PGammaL F : Set (Equiv.Perm (Option F))) = PGammaL F) :
    autGroup (dependentSixSets (F := F) (2 ^ (e + 1))) = PGammaL F ∧
      autGroup (dependentSixSets (F := F) 4) = PGammaL F ∧
      ∀ π : Equiv.Perm (Option F), π • dependentSixSets (F := F) (2 ^ (e + 1)) ≠ dependentSixSets 4 := by
  have hq32 := card_option_ge (F := F) e he hq
  have hcard : ∀ τ, ∀ B ∈ dependentSixSets (F := F) τ, B.card = 6 :=
    fun τ B hB => ((mem_dependentSixSets τ B).1 hB).1
  obtain ⟨hne4, hnc4⟩ := dependentSixSets_four_nonempty_not_complete (F := F) (by omega)
  have Lσ := hL (dependentSixSets (2 ^ (e + 1))) 6 (by norm_num) (by omega)
    (hcard _) (dependentSixSets_nonempty_of e he hq heq hN5)
    (dependentSixSets_invariant (2 ^ (e + 1)) (e + 1) (by omega) rfl)
    (dependentSixSets_sigma_not_complete_of e he hq hN5)
  have L4 := hL (dependentSixSets 4) 6 (by norm_num) (by omega) (hcard _) hne4
    (dependentSixSets_invariant 4 2 le_rfl (by norm_num)) hnc4
  refine ⟨Lσ.1, L4.1, fun π hπ => ?_⟩
  -- `π` conjugates `Aut(D_σ)` onto `Aut(D₄)`, so it normalises `PΓL(2,q)`.
  have hconj : autGroup (π • dependentSixSets (F := F) (2 ^ (e + 1))) =
      (autGroup (dependentSixSets (F := F) (2 ^ (e + 1)))).map (MulAut.conj π).toMonoidHom :=
    MulAction.stabilizer_smul_eq_stabilizer_map_conj π _
  rw [hπ, L4.1, Lσ.1] at hconj
  have hnorm : π ∈ Subgroup.normalizer (PGammaL F : Set (Equiv.Perm (Option F))) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      rw [hconj]
      exact Subgroup.mem_map.2 ⟨h, hh, by simp [MulAut.conj_apply]⟩
    · intro hh
      rw [hconj] at hh
      obtain ⟨h', hh', hEq⟩ := Subgroup.mem_map.1 hh
      have : h' = h := by
        simpa [MulAut.conj_apply] using hEq
      rw [← this]
      exact hh'
  rw [Lσ.2] at hnorm
  have := dependentSixSets_invariant (F := F) (2 ^ (e + 1)) (e + 1) (by omega) rfl π hnorm
  exact prop_4_3 e he hq (this.symm.trans hπ)

section Equivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype F] [CharP F 2] in
theorem supp_semilinearMap (π : ι ≃ ι) (scal : ι → Fˣ) (φ : F ≃+* F) (x : ι → F) :
    supp (semilinearMap π scal φ x) = (supp x).image π := by
  ext k
  simp only [supp, mem_filter, mem_univ, true_and, mem_image, semilinearMap, ne_eq, mul_eq_zero,
    Units.ne_zero, false_or, map_eq_zero_iff _ φ.injective]
  constructor
  · intro hk
    exact ⟨π.symm k, hk, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    simpa using hj

omit [CharP F 2] in
/-- A semilinear map carrying `C` onto `C'` carries the weight shells of `C` onto those of `C'`. -/
theorem weightShell_image_of_semilinear (C C' : Submodule F (ι → F)) (π : ι ≃ ι) (scal : ι → Fˣ)
    (φ : F ≃+* F) (h : semilinearMap π scal φ '' (C : Set (ι → F)) = C') (w : ℕ) :
    (weightShell C w).image (fun S => S.image π) = weightShell C' w := by
  ext T
  simp only [mem_image, mem_weightShell]
  constructor
  · rintro ⟨S, ⟨hS, x, hx, rfl⟩, rfl⟩
    refine ⟨by rw [card_image_of_injective _ π.injective, hS], semilinearMap π scal φ x, ?_,
      supp_semilinearMap π scal φ x⟩
    rw [← SetLike.mem_coe, ← h]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨hT, z, hz, rfl⟩
    have hz' : z ∈ semilinearMap π scal φ '' (C : Set (ι → F)) := by rw [h]; exact hz
    obtain ⟨x, hx, rfl⟩ := hz'
    refine ⟨supp x, ⟨?_, x, hx, rfl⟩, (supp_semilinearMap π scal φ x).symm⟩
    rw [supp_semilinearMap, card_image_of_injective _ π.injective] at hT
    exact hT

omit [CharP F 2] in
theorem semilinearMap_injective (π : ι ≃ ι) (scal : ι → Fˣ) (φ : F ≃+* F) :
    Function.Injective (semilinearMap π scal φ) :=
  Function.LeftInverse.injective (semilinearMap_inv π scal φ)

omit [CharP F 2] in
/-- If a semilinear map carries `C` onto itself, the inverted one carries `C^⊥` onto itself. -/
theorem semilinear_dual_eq (C : Submodule F (ι → F)) (π : ι ≃ ι) (scal : ι → Fˣ) (φ : F ≃+* F)
    (h : semilinearMap π scal φ '' (C : Set (ι → F)) = C) :
    semilinearMap π (fun k => (scal k)⁻¹) φ '' (dualCode C : Set (ι → F)) = dualCode C := by
  have hsub : semilinearMap π (fun k => (scal k)⁻¹) φ '' (dualCode C : Set (ι → F)) ⊆ dualCode C := by
    rintro _ ⟨y, hy, rfl⟩
    exact (semilinear_dual C π scal φ h y hy).1
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ (semilinearMap_injective _ _ _)]

end Equivalence

omit [Fintype F] [CharP F 2] in
theorem smul_eq_image_image (π : Equiv.Perm (Option F)) (D : Finset (Finset (Option F))) :
    π • D = D.image (fun S => S.image π) := by
  ext T
  simp only [Finset.mem_smul_finset, mem_image]
  constructor <;> rintro ⟨S, hS, rfl⟩ <;> exact ⟨S, hS, by rw [Finset.smul_finset_def]; rfl⟩

/-- Corollary 4.4, from Propositions 3.4 and 3.5 and the conclusion `hL` of Lemma 4.2. -/
theorem cor_4_4_of (e : ℕ) (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (heq : ∀ T : Finset (Option F), T.card = 4 →
      Fintype.card F - 3 =
        2 * ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card +
          (univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card)
    (hN5 : ∀ T : Finset (Option F), T.card = 4 →
      (univ.filter fun u => u ∉ T ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card = 5)
    (hWσ : weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 = dependentSixSets (2 ^ (e + 1)))
    (hW4 : weightShell (dualCode (evalCode (F := F) 4)) 6 = dependentSixSets 4)
    (hL : ∀ (D : Finset (Finset (Option F))) (k : ℕ), 2 ≤ k → k ≤ Fintype.card F - 1 →
      (∀ B ∈ D, B.card = k) → D.Nonempty → (∀ π ∈ PGammaL F, π • D = D) → ¬ IsComplete D k →
      autGroup D = PGammaL F ∧
        Subgroup.normalizer (PGammaL F : Set (Equiv.Perm (Option F))) = PGammaL F) :
    ¬ SemilinearlyEquivalent (dualCode (evalCode (F := F) (2 ^ (e + 1)))) (dualCode (evalCode (F := F) 4)) ∧
      ¬ SemilinearlyEquivalent (evalCode (F := F) (2 ^ (e + 1))) (evalCode (F := F) 4) ∧
      ∀ τ ∈ ({4, 2 ^ (e + 1)} : Finset ℕ),
        {π : Equiv.Perm (Option F) | ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
          semilinearMap π scal φ '' (dualCode (evalCode (F := F) τ) : Set (Option F → F)) =
            dualCode (evalCode (F := F) τ)} = (PGammaL F : Set (Equiv.Perm (Option F))) := by
  obtain ⟨hAσ, hA4, hiso⟩ := thm_1_2_of e he hq heq hN5 hL
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨π, scal, φ, h⟩
    have := weightShell_image_of_semilinear _ _ π scal φ h 6
    rw [hWσ, hW4, ← smul_eq_image_image] at this
    exact hiso π this
  · rintro ⟨π, scal, φ, h⟩
    have := weightShell_dual_of_equivalent _ _ π scal φ h 6
    rw [hWσ, hW4, ← smul_eq_image_image] at this
    exact hiso π this
  · intro τ hτ
    have hτ' : τ = 4 ∨ τ = 2 ^ (e + 1) := by simpa using hτ
    obtain ⟨j, hj, hτj, hW, hA⟩ : ∃ j, 2 ≤ j ∧ τ = 2 ^ j ∧
        weightShell (dualCode (evalCode (F := F) τ)) 6 = dependentSixSets τ ∧
        autGroup (dependentSixSets (F := F) τ) = PGammaL F := by
      rcases hτ' with rfl | rfl
      · exact ⟨2, le_rfl, by norm_num, hW4, hA4⟩
      · exact ⟨e + 1, by omega, rfl, hWσ, hAσ⟩
    ext π
    simp only [Set.mem_setOf_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨scal, φ, h⟩
      have := weightShell_image_of_semilinear _ _ π scal φ h 6
      rw [hW, ← smul_eq_image_image] at this
      rw [← hA]
      exact this
    · intro hπ
      obtain ⟨scal, φ, h⟩ := (lem_2_8_2 (F := F) τ j hj hτj).1 π hπ
      exact ⟨fun k => (scal k)⁻¹, φ, semilinear_dual_eq _ π scal φ h⟩

end NMDSFourDesigns.Formal
