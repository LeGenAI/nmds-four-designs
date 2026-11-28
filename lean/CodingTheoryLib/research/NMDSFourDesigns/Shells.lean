import CodingTheoryLib.research.NMDSFourDesigns.ZeroSets
import CodingTheoryLib.research.NMDSFourDesigns.Pencil

/-!
# Theorem 3.7: the weight shells of `C_σ` and `C_σ^⊥`

`q = 2^(2e+1)`, `e ≥ 2`, `σ = 2^(e+1)`, characteristic `2`.

* `C_σ`: the codeword of a member `P` has support the complement of `Z(P)`, `|Z(P)| ≤ 6`. Weight `q-5`
  gives the complements of the blocks, weight `q-4` the complements of the 5-sets in no block (a
  `4-(q+1,5,5)` design by `N₅ = 5`), and every `z`-set with `z ≤ 4` is an exact zero set (a union bound
  over `Λ_{R ∪ {u}}`), so every other nonempty shell is complete.
* `C_σ^⊥`: a set `S` carries a space of dependencies of dimension `|S| - 6 + dim Λ_S`
  (`finrank_ker_depLin_add`). For `|S| ≥ 7` this is `|S| - 6`. Weight `7` supports are the 7-sets with
  no block, a 7-set contains at most one block, and a count through a 4-set gives the `4`-design. For
  `8 ≤ w ≤ q` the `w` coordinate hyperplanes of the dependency space do not cover it.

The input from Proposition 3.5 (`N₅ = 5`) enters `thm_3_7_of` as a hypothesis; `thm_3_7`
instantiates it with `prop_3_5`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

set_option linter.unusedSectionVars false

namespace Shells

/-! ## Linear algebra of dependencies -/

section LinAlg

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The `6 × S` matrix whose columns are the columns of the points of `S`. -/
def colMat (τ : ℕ) (S : Finset (Option F)) : Matrix (Fin 6) S F :=
  Matrix.of fun i (x : S) => column τ (x : Option F) i

/-- The map `g ↦ ∑ₓ gₓ · column x` on functions on `S`; its kernel is the space of dependencies. -/
def depLin (τ : ℕ) (S : Finset (Option F)) : (S → F) →ₗ[F] (Fin 6 → F) := (colMat τ S).mulVecLin

theorem depLin_apply (τ : ℕ) (S : Finset (Option F)) (g : S → F) (i : Fin 6) :
    depLin τ S g i = ∑ x : S, g x * column τ (x : Option F) i := by
  simp only [depLin, colMat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact sum_congr rfl fun x _ => mul_comm _ _

/-- Rank-nullity on both sides: `dim deps + 6 = |S| + dim Λ_S`. -/
theorem finrank_ker_depLin_add (τ : ℕ) (S : Finset (Option F)) :
    Module.finrank F (LinearMap.ker (depLin τ S)) + 6 =
      S.card + Module.finrank F (vanishing τ S) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (depLin (F := F) τ S)
  have h2 := LinearMap.finrank_range_add_finrank_ker (restrictLin (F := F) τ S)
  have h3 : (colMat (F := F) τ S).transpose.rank = (colMat τ S).rank := Matrix.rank_transpose _
  have h4 : Module.finrank F (LinearMap.range (restrictLin (F := F) τ S)) =
      (colMat (F := F) τ S).transpose.rank := rfl
  have h5 : Module.finrank F (LinearMap.range (depLin (F := F) τ S)) =
      (colMat (F := F) τ S).rank := rfl
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  rw [Module.finrank_fin_fun] at h2
  rw [vanishing_eq_ker]
  omega

theorem dependent_iff_finrank_ker_pos (τ : ℕ) (S : Finset (Option F)) :
    Dependent τ S ↔ 0 < Module.finrank F (LinearMap.ker (depLin τ S)) := by
  rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Dependent, not_iff_not,
    Fintype.linearIndependent_iff, LinearMap.ker_eq_bot']
  have key : ∀ g : S → F, ∑ x, g x • column τ (x : Option F) = depLin τ S g := by
    intro g
    funext i
    rw [depLin_apply, Finset.sum_apply]
    rfl
  simp only [key]
  constructor
  · intro h g hg
    funext x
    exact h g hg x
  · intro h g hg x
    rw [h g hg]
    rfl

/-- Dual codewords supported on `S`. -/
noncomputable def depSet (τ : ℕ) (S : Finset (Option F)) : Finset (Option F → F) := by
  classical exact univ.filter fun y => y ∈ dualCode (evalCode (F := F) τ) ∧ supp y ⊆ S

theorem mem_depSet {τ : ℕ} {S : Finset (Option F)} {y : Option F → F} :
    y ∈ depSet τ S ↔ y ∈ dualCode (evalCode (F := F) τ) ∧ supp y ⊆ S := by
  classical
  simp [depSet]

theorem zero_mem_depSet (τ : ℕ) (S : Finset (Option F)) : (0 : Option F → F) ∈ depSet τ S := by
  rw [mem_depSet]
  refine ⟨Submodule.zero_mem _, fun x hx => ?_⟩
  simp [supp] at hx

theorem card_depSet (τ : ℕ) (S : Finset (Option F)) :
    (depSet τ S).card = Fintype.card F ^ Module.finrank F (LinearMap.ker (depLin τ S)) := by
  classical
  have hK : (univ.filter fun g : S → F => g ∈ LinearMap.ker (depLin τ S)).card =
      Fintype.card F ^ Module.finrank F (LinearMap.ker (depLin τ S)) := by
    rw [← Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (depLin τ S)),
      Fintype.card_subtype]
  rw [← hK]
  have hout : ∀ y ∈ depSet τ S, ∀ x ∉ S, y x = 0 := by
    intro y hy x hx
    by_contra hne
    exact hx ((mem_depSet.1 hy).2 (by simp [supp, hne]))
  refine card_nbij' (fun y (x : S) => y x) (fun g x => if h : x ∈ S then g ⟨x, h⟩ else 0)
    ?_ ?_ ?_ ?_
  · intro y hy
    have hy' := mem_depSet.1 (mem_coe.1 hy)
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, LinearMap.mem_ker]
    funext i
    rw [depLin_apply, Pi.zero_apply]
    have := (mem_dualCode_evalCode_iff τ y).1 hy'.1 i
    rw [sum_eq_sum_subtype S y (hout y hy) (fun x => column τ x i)] at this
    exact this
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, LinearMap.mem_ker] at hg
    rw [mem_coe, mem_depSet]
    refine ⟨(mem_dualCode_evalCode_iff τ _).2 fun i => ?_, fun x hx => ?_⟩
    · have hgi := congrFun hg i
      rw [depLin_apply, Pi.zero_apply] at hgi
      rw [sum_eq_sum_subtype S _ (fun x hx => by simp [hx])]
      rw [← hgi]
      refine sum_congr rfl fun x _ => ?_
      simp [x.2]
    · by_contra hxS
      simp [supp, hxS] at hx
  · intro y hy
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hout y (mem_coe.1 hy) x hx]
  · intro g _
    funext x
    simp
end LinAlg

/-! ## Dimension counts from five independent points and at most six zeros -/

section Generic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem not_cover_arith {q P m : ℕ} (hq : 2 ≤ q) (hP : 1 ≤ P) (hm : m ≤ q) :
    ¬ q * P - 1 ≤ m * (P - 1) := by
  intro h
  have h1 : m * (P - 1) ≤ q * (P - 1) := Nat.mul_le_mul_right _ hm
  have h2 : q * (P - 1) = q * P - q := Nat.mul_sub_one q P
  have h3 : q ≤ q * P := Nat.le_mul_of_pos_right q hP
  omega

theorem supp_codeword_eq (τ : ℕ) (c : Fin 6 → F) :
    supp (formEval (τ + 2) (wForm τ c)) = univ \ zeroSet (τ + 2) (wForm τ c) := by
  ext x
  simp [supp, zeroSet]

theorem zeroSet_wForm_zero (τ : ℕ) : zeroSet (τ + 2) (wForm τ (0 : Fin 6 → F)) = univ := by
  ext x
  rcases x with _ | t <;> simp [zeroSet, formEval]

theorem supp_smul_of_ne {y : Option F → F} {a : F} (ha : a ≠ 0) : supp (a • y) = supp y := by
  ext x
  simp [supp, ha]

theorem vanishing_eq_bot_of_card {τ : ℕ} (hτ : 3 ≤ τ)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    {S : Finset (Option F)} (hS : 7 ≤ S.card) : vanishing τ S = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  by_contra hc0
  have h1 := card_le_card ((mem_vanishing_iff_subset hτ c S).1 hc)
  have h2 := H6 c hc0
  omega

/-- For `|S| ≥ 7` the dual codewords supported on `S` form a space of dimension `|S| - 6`. -/
theorem card_depSet_of_card {τ : ℕ} (hτ : 3 ≤ τ)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    {S : Finset (Option F)} (hS : 7 ≤ S.card) :
    (depSet τ S).card = Fintype.card F ^ (S.card - 6) := by
  have h := finrank_ker_depLin_add (F := F) τ S
  rw [vanishing_eq_bot_of_card hτ H6 hS, finrank_bot] at h
  rw [card_depSet]
  congr 1
  omega

/-- Every set of at most four points, and at least one, is the exact zero set of a member: a union
bound over the members vanishing on one more point. -/
theorem exists_zeroSet_eq {τ : ℕ} (hτ : 3 ≤ τ)
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (hq32 : 32 ≤ Fintype.card F) (R : Finset (Option F)) (hR1 : 1 ≤ R.card) (hR4 : R.card ≤ 4) :
    ∃ c : Fin 6 → F, zeroSet (τ + 2) (wForm τ c) = R := by
  classical
  have hcard : 5 ≤ Fintype.card (Option F) := by rw [Fintype.card_option]; omega
  by_contra h
  push_neg at h
  have hV := finrank_vanishing_of_not_dependent (not_dependent_of_card_le H5 hcard R (by omega))
  have hsub : (univ.filter fun c : Fin 6 → F => c ∈ vanishing τ R ∧ c ≠ 0) ⊆
      (univ \ R).biUnion fun u =>
        univ.filter fun c : Fin 6 → F => c ∈ vanishing τ (insert u R) ∧ c ≠ 0 := by
    intro c hc
    rw [mem_filter] at hc
    obtain ⟨-, hcV, hc0⟩ := hc
    have hRZ := (mem_vanishing_iff_subset hτ c R).1 hcV
    obtain ⟨u, huZ, huR⟩ : ∃ u ∈ zeroSet (τ + 2) (wForm τ c), u ∉ R := by
      by_contra hcon
      push_neg at hcon
      exact h c (Subset.antisymm hcon hRZ)
    rw [mem_biUnion]
    refine ⟨u, by simp [huR], ?_⟩
    rw [mem_filter]
    exact ⟨mem_univ _, (mem_vanishing_iff_subset hτ c _).2 (insert_subset huZ hRZ), hc0⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [card_filter_mem_ne_zero] at h1
  have h3 : ∀ u ∈ univ \ R,
      (univ.filter fun c : Fin 6 → F => c ∈ vanishing τ (insert u R) ∧ c ≠ 0).card =
        Fintype.card F ^ (5 - R.card) - 1 := by
    intro u hu
    rw [card_filter_mem_ne_zero]
    have hu' : u ∉ R := (mem_sdiff.1 hu).2
    have := finrank_vanishing_of_not_dependent (not_dependent_of_card_le H5 hcard (insert u R)
      (by rw [card_insert_of_notMem hu']; omega))
    rw [card_insert_of_notMem hu'] at this
    rw [show Module.finrank F (vanishing τ (insert u R)) = 5 - R.card by omega]
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ R), card_univ,
    Fintype.card_option] at h1
  have h4 : Fintype.card F ^ Module.finrank F (vanishing τ R) =
      Fintype.card F * Fintype.card F ^ (5 - R.card) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h4] at h1
  exact not_cover_arith (by omega) (Nat.one_le_pow _ _ (by omega)) (by omega) h1

/-- For `8 ≤ |X| ≤ q` some dual codeword has support exactly `X`: the `|X|` coordinate hyperplanes of
the dependency space do not cover it. -/
theorem exists_dual_supp_eq {τ : ℕ} (hτ : 3 ≤ τ)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    (hq2 : 2 ≤ Fintype.card F) (X : Finset (Option F)) (hX8 : 8 ≤ X.card)
    (hXq : X.card ≤ Fintype.card F) :
    ∃ y ∈ dualCode (evalCode (F := F) τ), supp y = X := by
  classical
  by_contra h
  push_neg at h
  have hsub : (depSet τ X).erase 0 ⊆ X.biUnion fun x => (depSet τ (X.erase x)).erase 0 := by
    intro y hy
    rw [mem_erase] at hy
    obtain ⟨hy0, hy⟩ := hy
    rw [mem_depSet] at hy
    obtain ⟨x, hxX, hxy⟩ : ∃ x ∈ X, x ∉ supp y := by
      by_contra hcon
      push_neg at hcon
      exact h y hy.1 (Subset.antisymm hy.2 hcon)
    rw [mem_biUnion]
    refine ⟨x, hxX, mem_erase.2 ⟨hy0, mem_depSet.2 ⟨hy.1, fun z hz => mem_erase.2 ⟨?_, hy.2 hz⟩⟩⟩⟩
    rintro rfl
    exact hxy hz
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [card_erase_of_mem (zero_mem_depSet τ X), card_depSet_of_card hτ H6 (by omega)] at h1
  have h3 : ∀ x ∈ X, ((depSet τ (X.erase x)).erase 0).card = Fintype.card F ^ (X.card - 7) - 1 := by
    intro x hx
    rw [card_erase_of_mem (zero_mem_depSet τ _),
      card_depSet_of_card hτ H6 (by rw [card_erase_of_mem hx]; omega), card_erase_of_mem hx,
      show X.card - 1 - 6 = X.card - 7 by omega]
  rw [sum_congr rfl h3, sum_const, smul_eq_mul] at h1
  have h4 : Fintype.card F ^ (X.card - 6) = Fintype.card F * Fintype.card F ^ (X.card - 7) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h4] at h1
  exact not_cover_arith hq2 (Nat.one_le_pow _ _ (by omega)) hXq h1

/-- If the dependencies on `X` form a line, every one is a multiple of a nonzero one. -/
theorem eq_smul_of_card_depSet_eq {τ : ℕ} {X : Finset (Option F)}
    (hX : (depSet τ X).card = Fintype.card F) {y : Option F → F} (hy : y ∈ depSet τ X)
    (hy0 : y ≠ 0) {y' : Option F → F} (hy' : y' ∈ depSet τ X) : ∃ a : F, y' = a • y := by
  classical
  have hsub : univ.image (fun a : F => a • y) ⊆ depSet τ X := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := mem_image.1 hz
    rw [mem_depSet] at hy ⊢
    refine ⟨Submodule.smul_mem _ a hy.1, fun x hx => hy.2 ?_⟩
    simp only [supp, mem_filter, mem_univ, true_and, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact right_ne_zero_of_mul hx
  have hcard : (univ.image (fun a : F => a • y)).card = Fintype.card F := by
    rw [card_image_of_injective _ (smul_left_injective F hy0), card_univ]
  have heq := eq_of_subset_of_card_le hsub (by rw [hX, hcard])
  rw [← heq] at hy'
  obtain ⟨a, -, rfl⟩ := mem_image.1 hy'
  exact ⟨a, rfl⟩

theorem exists_dual_of_block {τ : ℕ}
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    {B : Finset (Option F)} (hB : B ∈ dependentSixSets τ) :
    ∃ y ∈ dualCode (evalCode (F := F) τ), supp y = B := by
  rw [← weightShell_dual_eq_dependentSixSets τ H5, mem_weightShell] at hB
  exact hB.2

/-- The 7-sets of weight `7` in `C^⊥` are those containing no block. -/
theorem mem_weightShell_seven_iff {τ : ℕ} (hτ : 3 ≤ τ)
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    (hq2 : 2 ≤ Fintype.card F) (X : Finset (Option F)) (hX : X.card = 7) :
    X ∈ weightShell (dualCode (evalCode (F := F) τ)) 7 ↔ ∀ B ∈ dependentSixSets τ, ¬ B ⊆ X := by
  have hD := card_depSet_of_card hτ H6 (S := X) (by omega)
  rw [hX, show 7 - 6 = 1 by rfl, pow_one] at hD
  rw [mem_weightShell]
  constructor
  · rintro ⟨-, y, hy, hyX⟩ B hB hBX
    obtain ⟨y', hy', hy'B⟩ := exists_dual_of_block H5 hB
    have hB6 := ((mem_dependentSixSets τ B).1 hB).1
    have hyD : y ∈ depSet τ X := mem_depSet.2 ⟨hy, hyX.le⟩
    have hy'D : y' ∈ depSet τ X := mem_depSet.2 ⟨hy', hy'B ▸ hBX⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [← hyX] at hX
      simp [supp] at hX
    obtain ⟨a, rfl⟩ := eq_smul_of_card_depSet_eq hD hyD hy0 hy'D
    by_cases ha : a = 0
    · subst ha
      rw [← hy'B] at hB6
      simp [supp] at hB6
    · rw [supp_smul_of_ne ha, hyX] at hy'B
      rw [← hy'B, hX] at hB6
      omega
  · intro hno
    refine ⟨hX, ?_⟩
    obtain ⟨y, hyD, hy0⟩ := exists_mem_ne (s := depSet τ X) (by rw [hD]; omega) 0
    obtain ⟨hy, hyX⟩ := mem_depSet.1 hyD
    refine ⟨y, hy, Subset.antisymm hyX ?_⟩
    intro x hxX
    by_contra hxy
    have h6 : (X.erase x).card = 6 := by rw [card_erase_of_mem hxX, hX]
    have hdep : Dependent τ (X.erase x) := by
      rw [dependent_iff_exists_dual]
      refine ⟨y, hy, hy0, fun z hz => mem_erase.2 ⟨?_, hyX hz⟩⟩
      rintro rfl
      exact hxy hz
    exact hno _ ((mem_dependentSixSets τ _).2 ⟨h6, hdep⟩) (erase_subset x X)

/-- A 7-set contains at most one block. -/
theorem block_unique_seven {τ : ℕ} (hτ : 3 ≤ τ)
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    {X : Finset (Option F)} (hX : X.card = 7) {B B' : Finset (Option F)}
    (hB : B ∈ dependentSixSets τ) (hB' : B' ∈ dependentSixSets τ) (hBX : B ⊆ X) (hB'X : B' ⊆ X) :
    B = B' := by
  have hD := card_depSet_of_card hτ H6 (S := X) (by omega)
  rw [hX, show 7 - 6 = 1 by rfl, pow_one] at hD
  obtain ⟨y, hy, hyB⟩ := exists_dual_of_block H5 hB
  obtain ⟨y', hy', hy'B⟩ := exists_dual_of_block H5 hB'
  have hB6 := ((mem_dependentSixSets τ B).1 hB).1
  have hB'6 := ((mem_dependentSixSets τ B').1 hB').1
  have hyD : y ∈ depSet τ X := mem_depSet.2 ⟨hy, hyB ▸ hBX⟩
  have hy'D : y' ∈ depSet τ X := mem_depSet.2 ⟨hy', hy'B ▸ hB'X⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [← hyB] at hB6
    simp [supp] at hB6
  obtain ⟨a, rfl⟩ := eq_smul_of_card_depSet_eq hD hyD hy0 hy'D
  by_cases ha : a = 0
  · subst ha
    rw [← hy'B] at hB'6
    simp [supp] at hB'6
  · rw [← hyB, ← hy'B, supp_smul_of_ne ha]

/-- Membership in a weight shell of `C_τ`: the support of a codeword is the complement of the zero
set of its member. -/
theorem mem_weightShell_evalCode_iff {τ : ℕ} (hτ : 3 ≤ τ) (w : ℕ) (S : Finset (Option F)) :
    S ∈ weightShell (evalCode (F := F) τ) w ↔
      S.card = w ∧ ∃ c : Fin 6 → F, univ \ zeroSet (τ + 2) (wForm τ c) = S := by
  rw [mem_weightShell]
  constructor
  · rintro ⟨hS, x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (mem_evalCode_iff hτ x).1 hx
    exact ⟨hS, c, (supp_codeword_eq τ c).symm⟩
  · rintro ⟨hS, c, rfl⟩
    exact ⟨hS, _, (mem_evalCode_iff hτ _).2 ⟨c, rfl⟩, supp_codeword_eq τ c⟩

/-- A 5-set is an exact zero set iff it lies in no block. -/
theorem exists_zeroSet_eq_five_iff {τ : ℕ} (hτ : 3 ≤ τ)
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    (hq32 : 32 ≤ Fintype.card F) (S : Finset (Option F)) (hS : S.card = 5) :
    (∃ c : Fin 6 → F, zeroSet (τ + 2) (wForm τ c) = S) ↔ ∀ B ∈ dependentSixSets τ, ¬ S ⊆ B := by
  have hV : Module.finrank F (vanishing τ S) = 1 := by
    have := finrank_vanishing_of_not_dependent (H5 S hS)
    omega
  constructor
  · rintro ⟨c, hc⟩ B hB hSB
    have hB' := (mem_dependentSixSets τ B).1 hB
    obtain ⟨c', hc'0, hc'B⟩ := (dependent_six_iff_of hτ H6 B hB'.1).1 hB'.2
    have hcV : c ∈ vanishing τ S := (mem_vanishing_iff_subset hτ c S).2 hc.ge
    have hc'V : c' ∈ vanishing τ S := (mem_vanishing_iff_subset hτ c' S).2 (hc'B ▸ hSB)
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_one hV hc'V hc'0 hcV
    by_cases ha : a = 0
    · subst ha
      rw [zero_smul, zeroSet_wForm_zero] at hc
      have := card_le_card (hc ▸ hSB)
      rw [card_univ, Fintype.card_option, hB'.1] at this
      omega
    · rw [zeroSet_wForm_smul hτ c' ha, hc'B] at hc
      rw [hc, hS] at hB'
      omega
  · intro hno
    obtain ⟨c, hcV, hc0⟩ := exists_mem_ne_zero_of_finrank_pos (V := vanishing τ S) (by omega)
    have hSZ := (mem_vanishing_iff_subset hτ c S).1 hcV
    refine ⟨c, ?_⟩
    have h6 := H6 c hc0
    by_cases h : (zeroSet (τ + 2) (wForm τ c)).card = 6
    · exfalso
      exact hno _ ((mem_dependentSixSets τ _).2
        ⟨h, (dependent_six_iff_of hτ H6 _ h).2 ⟨c, hc0, rfl⟩⟩) hSZ
    · exact (eq_of_subset_of_card_le hSZ (by have := card_le_card hSZ; omega)).symm

end Generic

/-! ## Counting sets through a 4-set -/

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of `k`-sets containing a given set `U`. -/
theorem card_filter_card_superset (U : Finset α) (k : ℕ) (hk : U.card ≤ k) :
    (univ.filter fun X : Finset α => X.card = k ∧ U ⊆ X).card =
      (Fintype.card α - U.card).choose (k - U.card) := by
  rw [← card_univ, ← card_sdiff_of_subset (subset_univ U), ← card_powersetCard]
  refine card_nbij' (fun X => X \ U) (fun Y => Y ∪ U) ?_ ?_ ?_ ?_
  · intro X hX
    rw [mem_coe, mem_filter] at hX
    rw [mem_coe, mem_powersetCard]
    refine ⟨fun x hx => ?_, by rw [card_sdiff_of_subset hX.2.2, hX.2.1]⟩
    rw [mem_sdiff] at hx ⊢
    exact ⟨mem_univ _, hx.2⟩
  · intro Y hY
    rw [mem_coe, mem_powersetCard] at hY
    rw [mem_coe, mem_filter]
    have hdisj : Disjoint Y U := by
      rw [disjoint_left]
      intro a ha haU
      exact (mem_sdiff.1 (hY.1 ha)).2 haU
    refine ⟨mem_univ _, by rw [card_union_of_disjoint hdisj, hY.2]; omega, subset_union_right⟩
  · intro X hX
    rw [mem_coe, mem_filter] at hX
    exact sdiff_union_of_subset hX.2.2
  · intro Y hY
    rw [mem_coe, mem_powersetCard] at hY
    have hdisj : Disjoint Y U := by
      rw [disjoint_left]
      intro a ha haU
      exact (mem_sdiff.1 (hY.1 ha)).2 haU
    exact union_sdiff_cancel_right hdisj

/-- In a family of 6-sets with `λ₄ = L`, double counting gives `3 λ₃ = (n - 3) L`. -/
theorem card_filter_superset_three (𝓑 : Finset (Finset α)) (h6 : ∀ B ∈ 𝓑, B.card = 6) (L : ℕ)
    (hL : ∀ T : Finset α, T.card = 4 → (𝓑.filter fun B => T ⊆ B).card = L)
    (R : Finset α) (hR : R.card = 3) :
    3 * (𝓑.filter fun B => R ⊆ B).card = (Fintype.card α - 3) * L := by
  have key : ∑ B ∈ 𝓑.filter (fun B => R ⊆ B), (B \ R).card =
      ∑ u ∈ univ \ R, (𝓑.filter fun B => insert u R ⊆ B).card := by
    have h1 : ∀ B ∈ 𝓑.filter (fun B => R ⊆ B),
        (B \ R).card = ∑ u ∈ univ \ R, if u ∈ B then 1 else 0 := by
      intro B _
      rw [← card_filter]
      congr 1
      ext u
      simp [and_comm]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← card_filter, filter_filter]
    congr 1
    ext B
    simp [insert_subset_iff, and_comm]
  have h2 : ∀ B ∈ 𝓑.filter (fun B => R ⊆ B), (B \ R).card = 3 := by
    intro B hB
    have := mem_filter.1 hB
    rw [card_sdiff_of_subset this.2, h6 B this.1, hR]
  have h3 : ∀ u ∈ univ \ R, (𝓑.filter fun B => insert u R ⊆ B).card = L := by
    intro u hu
    exact hL _ (by rw [card_insert_of_notMem (mem_sdiff.1 hu).2, hR])
  rw [sum_congr rfl h2, sum_congr rfl h3, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    card_sdiff_of_subset (subset_univ R), card_univ, hR] at key
  rw [mul_comm, key]

/-- The blocks meeting a 4-set in exactly three points. -/
theorem card_filter_inter_three (𝓑 : Finset (Finset α)) (h6 : ∀ B ∈ 𝓑, B.card = 6) (L : ℕ)
    (hL : ∀ T : Finset α, T.card = 4 → (𝓑.filter fun B => T ⊆ B).card = L)
    (T : Finset α) (hT : T.card = 4) :
    (𝓑.filter fun B => (T ∩ B).card = 3).card = 4 * ((Fintype.card α - 3) * L / 3 - L) := by
  have hU : (𝓑.filter fun B => (T ∩ B).card = 3) =
      T.biUnion fun t => 𝓑.filter fun B => T.erase t ⊆ B ∧ t ∉ B := by
    ext B
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hB, h3⟩
      have hsd : (T \ B).card = 1 := by
        rw [card_sdiff, inter_comm, h3, hT]
      obtain ⟨t, ht⟩ := card_eq_one.1 hsd
      have htT : t ∈ T \ B := by rw [ht]; exact mem_singleton_self t
      rw [mem_sdiff] at htT
      refine ⟨t, htT.1, hB, fun x hx => ?_, htT.2⟩
      rw [mem_erase] at hx
      by_contra hxB
      have : x ∈ T \ B := mem_sdiff.2 ⟨hx.2, hxB⟩
      rw [ht, mem_singleton] at this
      exact hx.1 this
    · rintro ⟨t, htT, hB, hsub, htB⟩
      refine ⟨hB, ?_⟩
      have : T ∩ B = T.erase t := by
        ext x
        simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨hxT, hxB⟩
          exact ⟨fun hxt => htB (hxt ▸ hxB), hxT⟩
        · rintro ⟨hxt, hxT⟩
          exact ⟨hxT, hsub (mem_erase.2 ⟨hxt, hxT⟩)⟩
      rw [this, card_erase_of_mem htT, hT]
  rw [hU, card_biUnion]
  · have h1 : ∀ t ∈ T, (𝓑.filter fun B => T.erase t ⊆ B ∧ t ∉ B).card =
        (Fintype.card α - 3) * L / 3 - L := by
      intro t ht
      have h3 := card_filter_superset_three 𝓑 h6 L hL (T.erase t)
        (by rw [card_erase_of_mem ht, hT])
      have h4 := card_filter_add_card_filter_not (s := 𝓑.filter fun B => T.erase t ⊆ B)
        (fun B => t ∈ B)
      rw [filter_filter, filter_filter] at h4
      have h5 : (𝓑.filter fun B => T.erase t ⊆ B ∧ t ∈ B) = 𝓑.filter fun B => T ⊆ B := by
        refine filter_congr fun B _ => ?_
        conv_rhs => rw [← insert_erase ht]
        rw [insert_subset_iff, and_comm]
      rw [h5, hL T hT] at h4
      omega
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, hT]
  · intro t ht t' ht' hne
    rw [Function.onFun, disjoint_left]
    intro B hB hB'
    rw [mem_filter] at hB hB'
    exact hB'.2.2 (hB.2.1 (mem_erase.2 ⟨fun h => hne h.symm, ht'⟩))

/-- The 7-sets through a 4-set that contain no block, when every 7-set contains at most one. -/
theorem card_seven_no_block (𝓑 : Finset (Finset α)) (h6 : ∀ B ∈ 𝓑, B.card = 6) (L : ℕ)
    (hL : ∀ T : Finset α, T.card = 4 → (𝓑.filter fun B => T ⊆ B).card = L)
    (huniq : ∀ X : Finset α, X.card = 7 → ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ⊆ X → B' ⊆ X → B = B')
    (T : Finset α) (hT : T.card = 4) :
    ((univ.filter fun X : Finset α => X.card = 7 ∧ ∀ B ∈ 𝓑, ¬ B ⊆ X).filter fun X => T ⊆ X).card +
        ((Fintype.card α - 6) * L + 4 * ((Fintype.card α - 3) * L / 3 - L)) =
      (Fintype.card α - 4).choose 3 := by
  set All := univ.filter fun X : Finset α => X.card = 7 ∧ T ⊆ X with hAll
  have hAllc : All.card = (Fintype.card α - 4).choose 3 := by
    rw [hAll, card_filter_card_superset T 7 (by omega), hT]
  have hsplit := card_filter_add_card_filter_not (s := All) (fun X => ∀ B ∈ 𝓑, ¬ B ⊆ X)
  have hgood : (All.filter fun X => ∀ B ∈ 𝓑, ¬ B ⊆ X) =
      (univ.filter fun X : Finset α => X.card = 7 ∧ ∀ B ∈ 𝓑, ¬ B ⊆ X).filter fun X => T ⊆ X := by
    ext X
    simp only [hAll, mem_filter, mem_univ, true_and]
    tauto
  have hbad : (All.filter fun X => ¬ ∀ B ∈ 𝓑, ¬ B ⊆ X) =
      𝓑.biUnion fun B => univ.filter fun X : Finset α => X.card = 7 ∧ T ∪ B ⊆ X := by
    ext X
    simp only [hAll, mem_filter, mem_univ, true_and, mem_biUnion, union_subset_iff]
    push_neg
    constructor
    · rintro ⟨⟨h7, hTX⟩, B, hB, hBX⟩
      exact ⟨B, hB, h7, hTX, hBX⟩
    · rintro ⟨B, hB, h7, hTX, hBX⟩
      exact ⟨⟨h7, hTX⟩, B, hB, hBX⟩
  have hg : ∀ B ∈ 𝓑, (univ.filter fun X : Finset α => X.card = 7 ∧ T ∪ B ⊆ X).card =
      (if T ⊆ B then Fintype.card α - 6 else 0) + (if (T ∩ B).card = 3 then 1 else 0) := by
    intro B hB
    have hu := card_union_add_card_inter T B
    rw [hT, h6 B hB] at hu
    have hiT : (T ∩ B).card ≤ 4 := hT ▸ card_le_card inter_subset_left
    have hsubiff : T ⊆ B ↔ (T ∩ B).card = 4 := by
      constructor
      · intro h
        rw [inter_eq_left.2 h, hT]
      · intro h
        exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by rw [h, hT]))
    by_cases hTB : T ⊆ B
    · have h4 := hsubiff.1 hTB
      rw [if_pos hTB, if_neg (by omega), card_filter_card_superset _ 7 (by omega)]
      rw [show (T ∪ B).card = 6 by omega, show 7 - 6 = 1 by rfl, Nat.choose_one_right, add_zero]
    · rw [if_neg hTB]
      by_cases h3 : (T ∩ B).card = 3
      · rw [if_pos h3, card_filter_card_superset _ 7 (by omega),
          show (T ∪ B).card = 7 by omega, Nat.sub_self, Nat.choose_zero_right]
      · rw [if_neg h3, card_eq_zero, filter_eq_empty_iff]
        rintro X - ⟨h7, hX⟩
        have := card_le_card hX
        have : (T ∩ B).card ≠ 4 := fun h => hTB (hsubiff.2 h)
        omega
  have hbadc : (All.filter fun X => ¬ ∀ B ∈ 𝓑, ¬ B ⊆ X).card =
      (Fintype.card α - 6) * L + 4 * ((Fintype.card α - 3) * L / 3 - L) := by
    rw [hbad, card_biUnion, sum_congr rfl hg, sum_add_distrib, ← sum_filter, ← sum_filter,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, hL T hT,
      card_filter_inter_three 𝓑 h6 L hL T hT, mul_comm]
    intro B hB B' hB' hne
    rw [Function.onFun, disjoint_left]
    intro X hX hX'
    rw [mem_filter, union_subset_iff] at hX hX'
    exact hne (huniq X hX.2.1 B hB B' hB' hX.2.2.2 hX'.2.2.2)
  rw [← hgood, ← hbadc, hsplit, hAllc]


/-- The 5-sets through a 4-set `T` lying in no block are `T ∪ {u}`, `u` unpaired. -/
theorem card_five_no_block (𝓑 : Finset (Finset α)) (T : Finset α) (hT : T.card = 4) :
    ((univ.filter fun S : Finset α => S.card = 5 ∧ ∀ B ∈ 𝓑, ¬ S ⊆ B).filter fun S => T ⊆ S).card =
      (univ.filter fun u => u ∉ T ∧ ∀ B ∈ 𝓑, T ⊆ B → u ∉ B).card := by
  have himg : ((univ.filter fun S : Finset α => S.card = 5 ∧ ∀ B ∈ 𝓑, ¬ S ⊆ B).filter
      fun S => T ⊆ S) =
      (univ.filter fun u => u ∉ T ∧ ∀ B ∈ 𝓑, T ⊆ B → u ∉ B).image fun u => insert u T := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨⟨h5, hno⟩, hTS⟩
      have hsd : (S \ T).card = 1 := by rw [card_sdiff_of_subset hTS, h5, hT]
      obtain ⟨u, hu⟩ := card_eq_one.1 hsd
      have huS : u ∈ S \ T := by rw [hu]; exact mem_singleton_self u
      rw [mem_sdiff] at huS
      have hS : insert u T = S := by
        apply eq_of_subset_of_card_le (insert_subset huS.1 hTS)
        rw [card_insert_of_notMem huS.2, hT, h5]
      exact ⟨u, ⟨huS.2, fun B hB hTB huB => hno B hB (hS ▸ insert_subset huB hTB)⟩, hS⟩
    · rintro ⟨u, ⟨huT, hu⟩, rfl⟩
      refine ⟨⟨by rw [card_insert_of_notMem huT, hT], fun B hB hsub => ?_⟩, subset_insert u T⟩
      exact hu B hB ((subset_insert u T).trans hsub) (hsub (mem_insert_self u T))
  rw [himg, card_image_of_injOn]
  intro u hu v hv huv
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu hv
  have huv' : insert u T = insert v T := huv
  have : u ∈ insert v T := by rw [← huv']; exact mem_insert_self u T
  rw [mem_insert] at this
  rcases this with h | h
  · exact h
  · exact absurd h hu.1

theorem arith_seven (q : ℕ) (hq8 : 8 ≤ q) (h6 : q % 6 = 2) :
    (q + 1 - 6) * ((q - 8) / 2) + 4 * ((q + 1 - 3) * ((q - 8) / 2) / 3 - (q - 8) / 2) =
      7 * ((q - 8) * (q - 5) / 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 6 * k + 8 := ⟨(q - 8) / 6, by omega⟩
  have e1 : (6 * k + 8 - 8) / 2 = 3 * k := by omega
  have e2 : 6 * k + 8 + 1 - 6 = 6 * k + 3 := by omega
  have e3 : 6 * k + 8 + 1 - 3 = 6 * k + 6 := by omega
  have e4 : (6 * k + 8 - 8) * (6 * k + 8 - 5) = 6 * (k * (6 * k + 3)) := by
    rw [show 6 * k + 8 - 8 = 6 * k by omega, show 6 * k + 8 - 5 = 6 * k + 3 by omega]
    ring
  rw [e1, e2, e3, e4, Nat.mul_div_cancel_left _ (by norm_num : 0 < 6)]
  have e5 : (6 * k + 6) * (3 * k) / 3 = (6 * k + 6) * k := by
    rw [show (6 * k + 6) * (3 * k) = 3 * ((6 * k + 6) * k) by ring,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
  rw [e5]
  have e6 : (6 * k + 6) * k - 3 * k = 6 * k * k + 3 * k := by
    have : (6 * k + 6) * k = 6 * k * k + 3 * k + 3 * k := by ring
    omega
  rw [e6]
  ring

theorem card_mod_six (e : ℕ) : 2 ^ (2 * e + 1) % 6 = 2 := by
  have h1 : 4 ^ e % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2 : 2 ^ (2 * e + 1) = 2 * 4 ^ e := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [h2, show (6 : ℕ) = 2 * 3 by rfl, Nat.mul_mod_mul_left, h1]

end Count

end Shells

open Shells

/-- Theorem 3.7, with `N₅ = 5` (Proposition 3.5) as a hypothesis. -/
theorem thm_3_7_of {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (hN5 : ∀ T : Finset (Option F), T.card = 4 →
      (univ.filter fun u => u ∉ T ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card = 5) :
    core.BlockDesign (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 7) 4 7
        ((Fintype.card F - 3).choose 3 - 7 * ((Fintype.card F - 8) * (Fintype.card F - 5) / 6)) ∧
      core.BlockDesign (univ.filter fun S : Finset (Option F) => S.card = 5 ∧
          ∀ B ∈ weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6, ¬ S ⊆ B) 4 5 5 ∧
      weightShell (evalCode (F := F) (2 ^ (e + 1))) (Fintype.card F - 4) =
        (univ.filter fun S : Finset (Option F) => S.card = 5 ∧
          ∀ B ∈ weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6, ¬ S ⊆ B).image
          (fun S => univ \ S) ∧
      weightShell (evalCode (F := F) (2 ^ (e + 1))) (Fintype.card F - 5) =
        (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6).image (fun S => univ \ S) ∧
      (∀ w, w ≠ Fintype.card F - 5 → w ≠ Fintype.card F - 4 →
        (weightShell (evalCode (F := F) (2 ^ (e + 1))) w).Nonempty →
        weightShell (evalCode (F := F) (2 ^ (e + 1))) w = univ.powersetCard w) ∧
      ∀ w, w ≠ 6 → w ≠ 7 → (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) w).Nonempty →
        weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) w = univ.powersetCard w := by
  have hτ : 3 ≤ 2 ^ (e + 1) := three_le_sigma e he
  have H5 := prop_3_4_1 e he hq (2 ^ (e + 1)) (Or.inr rfl)
  have H6 : ∀ c : Fin 6 → F, c ≠ 0 →
      (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card ≤ 6 :=
    fun c hc => (lem_3_3_2 e he hq c hc).2.1
  have hq32 : 32 ≤ Fintype.card F := by
    rw [hq]
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 * e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard5 : 5 ≤ Fintype.card (Option F) := by rw [Fintype.card_option]; omega
  have hW := weightShell_dual_eq_dependentSixSets (F := F) (2 ^ (e + 1)) H5
  have hL4 : ∀ T : Finset (Option F), T.card = 4 →
      ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card = (Fintype.card F - 8) / 2 := by
    intro T hT
    have h1 := eq_3_1 e he hq T hT
    rw [hN5 T hT] at h1
    omega
  have h6B : ∀ B ∈ dependentSixSets (F := F) (2 ^ (e + 1)), B.card = 6 :=
    fun B hB => ((mem_dependentSixSets _ B).1 hB).1
  have hcompl : ∀ Z : Finset (Option F), (univ \ Z).card = Fintype.card F + 1 - Z.card := by
    intro Z
    rw [card_univ_diff, Fintype.card_option]
  have hZle : ∀ Z : Finset (Option F), Z.card ≤ Fintype.card F + 1 := by
    intro Z
    have := card_le_univ Z
    rwa [Fintype.card_option] at this
  refine ⟨⟨by norm_num, by rw [Fintype.card_option]; omega,
      fun X hX => ((mem_weightShell _ 7 X).1 hX).1, fun T hT => ?_⟩,
    ⟨by norm_num, by rw [Fintype.card_option]; omega, fun S hS => (mem_filter.1 hS).2.1,
      fun T hT => ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- weight 7 in the dual code
    have hshell : weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 7 =
        univ.filter fun X : Finset (Option F) => X.card = 7 ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), ¬ B ⊆ X := by
      ext X
      rw [mem_filter]
      constructor
      · intro hX
        have h7 := ((mem_weightShell _ 7 X).1 hX).1
        exact ⟨mem_univ _, h7, (mem_weightShell_seven_iff hτ H5 H6 (by omega) X h7).1 hX⟩
      · rintro ⟨-, h7, hno⟩
        exact (mem_weightShell_seven_iff hτ H5 H6 (by omega) X h7).2 hno
    rw [core.blockIncidence, hshell]
    have h := card_seven_no_block (dependentSixSets (F := F) (2 ^ (e + 1))) h6B _ hL4
      (fun X hX B hB B' hB' hBX hB'X => block_unique_seven hτ H5 H6 hX hB hB' hBX hB'X) T hT
    rw [Fintype.card_option, show Fintype.card F + 1 - 4 = Fintype.card F - 3 by omega,
      arith_seven (Fintype.card F) (by omega) (by rw [hq]; exact card_mod_six e)] at h
    omega
  · -- the 4-(q+1,5,5) design
    rw [core.blockIncidence, hW, card_five_no_block _ T hT, hN5 T hT]
  · -- weight q - 4 in the code
    ext S'
    rw [mem_weightShell_evalCode_iff hτ, mem_image]
    constructor
    · rintro ⟨hS', c, rfl⟩
      have hZ5 : (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 5 := by
        rw [hcompl] at hS'
        have := hZle (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c))
        omega
      refine ⟨_, ?_, rfl⟩
      rw [mem_filter, hW]
      exact ⟨mem_univ _, hZ5,
        (exists_zeroSet_eq_five_iff hτ H5 H6 hq32 _ hZ5).1 ⟨c, rfl⟩⟩
    · rintro ⟨S, hS, rfl⟩
      rw [mem_filter, hW] at hS
      obtain ⟨c, hc⟩ := (exists_zeroSet_eq_five_iff hτ H5 H6 hq32 S hS.2.1).2 hS.2.2
      refine ⟨?_, c, by rw [hc]⟩
      rw [hcompl, hS.2.1]
      omega
  · -- weight q - 5 in the code
    ext S'
    rw [mem_weightShell_evalCode_iff hτ, mem_image, hW]
    constructor
    · rintro ⟨hS', c, rfl⟩
      have hZ6 : (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 6 := by
        rw [hcompl] at hS'
        have := hZle (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c))
        omega
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zeroSet_wForm_zero, card_univ, Fintype.card_option] at hZ6
        omega
      exact ⟨_, (mem_dependentSixSets _ _).2
        ⟨hZ6, (dependent_six_iff_of hτ H6 _ hZ6).2 ⟨c, hc0, rfl⟩⟩, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      have hB' := (mem_dependentSixSets _ B).1 hB
      obtain ⟨c, -, hc⟩ := (dependent_six_iff_of hτ H6 B hB'.1).1 hB'.2
      refine ⟨?_, c, by rw [hc]⟩
      rw [hcompl, hB'.1]
      omega
  · -- the other shells of the code
    rintro w hw5 hw4 ⟨S0, hS0⟩
    ext S
    constructor
    · intro hS
      exact mem_powersetCard.2 ⟨subset_univ _, ((mem_weightShell _ _ _).1 hS).1⟩
    · intro hS
      rw [mem_powersetCard] at hS
      rw [mem_weightShell_evalCode_iff hτ]
      refine ⟨hS.2, ?_⟩
      obtain ⟨hS0w, c0, rfl⟩ := (mem_weightShell_evalCode_iff hτ w S0).1 hS0
      suffices h : ∃ c : Fin 6 → F, zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) = univ \ S by
        obtain ⟨c, hc⟩ := h
        exact ⟨c, by rw [hc, sdiff_sdiff_eq_self (subset_univ S)]⟩
      have hR : (univ \ S).card = Fintype.card F + 1 - w := by rw [hcompl, hS.2]
      rw [hcompl] at hS0w
      have hz := hZle (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c0))
      by_cases hc0 : c0 = 0
      · subst hc0
        refine ⟨0, ?_⟩
        rw [zeroSet_wForm_zero] at hS0w ⊢
        rw [card_univ, Fintype.card_option] at hS0w
        have hS0 : S = ∅ := card_eq_zero.1 (by omega)
        rw [hS0, sdiff_empty]
      · have h6 := H6 c0 hc0
        set z := (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c0)).card with hzdef
        have hz5 : z ≠ 5 := fun h => hw4 (by omega)
        have hz6 : z ≠ 6 := fun h => hw5 (by omega)
        by_cases hz0 : z = 0
        · refine ⟨c0, ?_⟩
          rw [card_eq_zero.1 (hzdef ▸ hz0 : (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c0)).card = 0),
            card_eq_zero.1 (show (univ \ S).card = 0 by omega)]
        · exact exists_zeroSet_eq hτ H5 hq32 (univ \ S) (by omega) (by omega)
  · -- the other shells of the dual code
    rintro w hw6 hw7 ⟨X0, hX0⟩
    ext X
    constructor
    · intro hX
      exact mem_powersetCard.2 ⟨subset_univ _, ((mem_weightShell _ _ _).1 hX).1⟩
    · intro hX
      rw [mem_powersetCard] at hX
      rw [mem_weightShell]
      refine ⟨hX.2, ?_⟩
      obtain ⟨hX0w, y0, hy0, hy0X⟩ := (mem_weightShell _ _ _).1 hX0
      have hwle := hZle X0
      rw [hX0w] at hwle
      by_cases hw0 : w = 0
      · subst hw0
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [card_eq_zero.1 hX.2]
        simp [supp]
      by_cases hw5' : w ≤ 5
      · exfalso
        have hy00 : y0 ≠ 0 := by
          rintro rfl
          rw [← hy0X] at hX0w
          simp [supp] at hX0w
          omega
        exact not_dependent_of_card_le H5 hcard5 X0 (by omega)
          ((dependent_iff_exists_dual _ _).2 ⟨y0, hy0, hy00, hy0X.le⟩)
      by_cases hwq : w ≤ Fintype.card F
      · exact exists_dual_supp_eq hτ H6 (by omega) X (by omega) (by omega)
      · have hXu : X = univ := eq_univ_of_card X (by rw [Fintype.card_option]; omega)
        have hX0u : X0 = univ := eq_univ_of_card X0 (by rw [Fintype.card_option]; omega)
        exact ⟨y0, hy0, by rw [hy0X, hXu, hX0u]⟩

/-- The two forms of `λ₇` in Theorem 3.7(1): `C(q-3,3) - (7/6)(q-8)(q-5) = (q-5)(q²-14q+68)/6` for
`q ≥ 32`, `q ≡ 2 (mod 3)`, `q` even (all divisions are exact). -/
theorem lambda7_closed (q : ℕ) (h32 : 32 ≤ q) (h3 : q % 3 = 2) (h2 : q % 2 = 0) :
    (q - 3).choose 3 - 7 * ((q - 8) * (q - 5) / 6) = (q - 5) * (q ^ 2 - 14 * q + 68) / 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 8 := ⟨q - 8, by omega⟩
  have e1 : k + 8 - 3 = k + 5 := by omega
  have e2 : k + 8 - 8 = k := by omega
  have e3 : k + 8 - 5 = k + 3 := by omega
  rw [e1, e2, e3]
  have hc : 6 * (k + 5).choose 3 = (k + 5) * (k + 4) * (k + 3) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (k + 5) 3
    have hd : (k + 5).descFactorial 3 = (k + 5) * (k + 4) * (k + 3) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
      have h1 : k + 5 - 2 = k + 3 := by omega
      have h2 : k + 5 - 1 = k + 4 := by omega
      rw [h1, h2, Nat.sub_zero]; ring
    rw [hd] at h
    rw [h]; rfl
  obtain ⟨m, rfl⟩ : 6 ∣ k := by omega
  have ha : 6 * m * (6 * m + 3) / 6 = m * (6 * m + 3) := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [ha]
  have hsq : 14 * (6 * m + 8) ≤ (6 * m + 8) ^ 2 := by nlinarith
  have hle : 7 * (m * (6 * m + 3)) ≤ (6 * m + 5).choose 3 := by nlinarith
  have key : (6 * m + 3) * ((6 * m + 8) ^ 2 - 14 * (6 * m + 8) + 68) =
      ((6 * m + 5).choose 3 - 7 * (m * (6 * m + 3))) * 6 := by
    zify [hsq, hle] at hc ⊢
    linear_combination (-1 : ℤ) * hc
  exact (Nat.div_eq_of_eq_mul_left (by norm_num) key).symm

/-- Theorem 3.7: all weight shells of `C_σ` and `C_σ^⊥`. -/
theorem thm_3_7 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    core.BlockDesign (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 7) 4 7
        ((Fintype.card F - 3).choose 3 - 7 * ((Fintype.card F - 8) * (Fintype.card F - 5) / 6)) ∧
      (Fintype.card F - 3).choose 3 - 7 * ((Fintype.card F - 8) * (Fintype.card F - 5) / 6) =
        (Fintype.card F - 5) * (Fintype.card F ^ 2 - 14 * Fintype.card F + 68) / 6 ∧
      core.BlockDesign (univ.filter fun S : Finset (Option F) => S.card = 5 ∧
          ∀ B ∈ weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6, ¬ S ⊆ B) 4 5 5 ∧
      weightShell (evalCode (F := F) (2 ^ (e + 1))) (Fintype.card F - 4) =
        (univ.filter fun S : Finset (Option F) => S.card = 5 ∧
          ∀ B ∈ weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6, ¬ S ⊆ B).image
          (fun S => univ \ S) ∧
      weightShell (evalCode (F := F) (2 ^ (e + 1))) (Fintype.card F - 5) =
        (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6).image (fun S => univ \ S) ∧
      (∀ w, w ≠ Fintype.card F - 5 → w ≠ Fintype.card F - 4 →
        (weightShell (evalCode (F := F) (2 ^ (e + 1))) w).Nonempty →
        weightShell (evalCode (F := F) (2 ^ (e + 1))) w = univ.powersetCard w) ∧
      ∀ w, w ≠ 6 → w ≠ 7 → (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) w).Nonempty →
        weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) w = univ.powersetCard w :=
  by
    have h := thm_3_7_of e he hq fun T hT => (prop_3_5 e he hq T hT).2.2.2.2
    have h32 : 32 ≤ Fintype.card F := by
      rw [hq]
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (2 * e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : Fintype.card F % 3 = 2 := by
      rw [hq, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have h2 : Fintype.card F % 2 = 0 := by
      rw [hq, pow_succ, Nat.mul_mod_left]
    exact ⟨h.1, lambda7_closed _ h32 h3 h2, h.2⟩

end NMDSFourDesigns.Formal
