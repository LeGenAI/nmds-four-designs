import CodingTheoryLib.research.NMDSFourDesigns.Defs

/-!
# The evaluation code, its dual, dependent sets and weight shells

Generic facts for any exponent `τ`: `C_τ` is the range of the evaluation map, its dual is the kernel of
the parity-check map `y ↦ ∑ₓ yₓ · column x`, a set of points is dependent iff a nonzero dual codeword is
supported on it, and `dim C_τ + dim C_τ^⊥ = q + 1`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The generator matrix: rows indexed by the six coefficients, columns by the points. -/
def genMatrix (τ : ℕ) : Matrix (Fin 6) (Option F) F := fun i x => column τ x i

/-- The evaluation map `c ↦ (∑ᵢ cᵢ · column x i)ₓ`. -/
def evalLin (τ : ℕ) : (Fin 6 → F) →ₗ[F] (Option F → F) := (genMatrix (F := F) τ).transpose.mulVecLin

theorem evalLin_apply (τ : ℕ) (c : Fin 6 → F) (x : Option F) :
    evalLin τ c x = ∑ i, c i * column τ x i := by
  simp only [evalLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    genMatrix]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem evalCode_eq_range (τ : ℕ) : evalCode (F := F) τ = LinearMap.range (evalLin τ) := by
  rw [evalCode, ← Fintype.range_linearCombination]
  congr 1
  apply LinearMap.ext
  intro c
  funext x
  rw [evalLin_apply, Fintype.linearCombination_apply, Finset.sum_apply]
  exact sum_congr rfl fun i _ => by simp [smul_eq_mul]

theorem mem_evalCode_iff_column (τ : ℕ) (y : Option F → F) :
    y ∈ evalCode τ ↔ ∃ c : Fin 6 → F, ∀ x, y x = ∑ i, c i * column τ x i := by
  rw [evalCode_eq_range, LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun x => evalLin_apply τ c x⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun x => by rw [evalLin_apply, hc]⟩

/-- The parity-check map `y ↦ ∑ₓ yₓ · column x`. -/
def checkLin (τ : ℕ) : (Option F → F) →ₗ[F] (Fin 6 → F) := (genMatrix (F := F) τ).mulVecLin

theorem checkLin_apply (τ : ℕ) (y : Option F → F) (i : Fin 6) :
    checkLin τ y i = ∑ x, y x * column τ x i := by
  simp only [checkLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, genMatrix]
  exact sum_congr rfl fun x _ => mul_comm _ _

theorem mem_dualCode_evalCode_iff (τ : ℕ) (y : Option F → F) :
    y ∈ dualCode (evalCode (F := F) τ) ↔ ∀ i, ∑ x, y x * column τ x i = 0 := by
  constructor
  · intro hy i
    have := hy (fun x => column τ x i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [← this]
    exact sum_congr rfl fun x _ => mul_comm _ _
  · intro hy z hz
    rw [mem_evalCode_iff_column] at hz
    obtain ⟨c, hc⟩ := hz
    simp_rw [hc, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    calc ∑ x, c i * column τ x i * y x = c i * ∑ x, y x * column τ x i := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [hy i, mul_zero]

theorem dualCode_evalCode_eq_ker (τ : ℕ) :
    dualCode (evalCode (F := F) τ) = LinearMap.ker (checkLin τ) := by
  ext y
  rw [mem_dualCode_evalCode_iff, LinearMap.mem_ker, funext_iff]
  simp only [checkLin_apply, Pi.zero_apply]

theorem finrank_evalCode_add_finrank_dual (τ : ℕ) :
    Module.finrank F (evalCode (F := F) τ) + Module.finrank F (dualCode (evalCode (F := F) τ)) =
      Fintype.card F + 1 := by
  have h1 : Module.finrank F (evalCode (F := F) τ) = (genMatrix (F := F) τ).rank := by
    rw [evalCode_eq_range, evalLin, ← Matrix.rank_transpose]
    rfl
  have h2 := LinearMap.finrank_range_add_finrank_ker (checkLin (F := F) τ)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h2
  rw [h1, dualCode_evalCode_eq_ker, ← h2]
  rfl

/-- A sum over all points of a function vanishing off `S` is the sum over `S` as a subtype. -/
theorem sum_eq_sum_subtype (S : Finset (Option F)) (y : Option F → F) (hy : ∀ x ∉ S, y x = 0)
    (f : Option F → F) : ∑ x, y x * f x = ∑ x : S, y x * f x := by
  rw [Finset.sum_coe_sort S (fun x => y x * f x)]
  exact (Finset.sum_subset (subset_univ S) fun x _ hx => by simp [hy x hx]).symm

/-- A set of points is dependent iff a nonzero dual codeword is supported on it. -/
theorem dependent_iff_exists_dual (τ : ℕ) (S : Finset (Option F)) :
    Dependent τ S ↔ ∃ y ∈ dualCode (evalCode (F := F) τ), y ≠ 0 ∧ supp y ⊆ S := by
  classical
  rw [Dependent, Fintype.linearIndependent_iff]
  push_neg
  constructor
  · rintro ⟨g, hg, x0, hx0⟩
    set y : Option F → F := fun x => if h : x ∈ S then g ⟨x, h⟩ else 0 with hydef
    have hyout : ∀ x ∉ S, y x = 0 := fun x hx => by simp [hydef, hx]
    have hyin : ∀ x : S, y x = g x := fun x => by simp [hydef, x.2]
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_dualCode_evalCode_iff]
      intro i
      have := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [sum_eq_sum_subtype S y hyout, ← this]
      exact sum_congr rfl fun x _ => by rw [hyin]
    · intro h
      exact hx0 (by rw [← hyin, h, Pi.zero_apply])
    · intro x hx
      rw [supp, mem_filter] at hx
      by_contra hxS
      exact hx.2 (hyout x hxS)
  · rintro ⟨y, hy, hy0, hyS⟩
    have hyout : ∀ x ∉ S, y x = 0 := fun x hx => by
      by_contra hne
      exact hx (hyS (by rw [supp, mem_filter]; exact ⟨mem_univ _, hne⟩))
    refine ⟨fun x => y x, ?_, ?_⟩
    · funext i
      rw [mem_dualCode_evalCode_iff] at hy
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← sum_eq_sum_subtype S y hyout (fun x => column τ x i), hy i]
    · by_contra h
      push_neg at h
      apply hy0
      funext x
      by_cases hx : x ∈ S
      · exact h ⟨x, hx⟩
      · exact hyout x hx

theorem mem_weightShell {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Submodule F (ι → F)) (w : ℕ)
    (S : Finset ι) : S ∈ weightShell C w ↔ S.card = w ∧ ∃ x ∈ C, supp x = S := by
  classical
  simp [weightShell]

theorem mem_dependentSixSets (τ : ℕ) (S : Finset (Option F)) :
    S ∈ dependentSixSets (F := F) τ ↔ S.card = 6 ∧ Dependent τ S := by
  classical
  simp [dependentSixSets]

/-- If any five points are independent, the weight-6 shell of the dual code is the set of dependent
6-sets. -/
theorem weightShell_dual_eq_dependentSixSets (τ : ℕ)
    (h5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S) :
    weightShell (dualCode (evalCode (F := F) τ)) 6 = dependentSixSets τ := by
  ext S
  rw [mem_weightShell, mem_dependentSixSets]
  constructor
  · rintro ⟨hS, y, hy, rfl⟩
    refine ⟨hS, (dependent_iff_exists_dual τ _).2 ⟨y, hy, ?_, subset_refl _⟩⟩
    rintro rfl
    simp [supp] at hS
  · rintro ⟨hS, hdep⟩
    obtain ⟨y, hy, hy0, hyS⟩ := (dependent_iff_exists_dual τ S).1 hdep
    refine ⟨hS, y, hy, ?_⟩
    by_contra hne
    have hlt : (supp y).card < 6 := hS ▸ card_lt_card (ssubset_of_subset_of_ne hyS hne)
    obtain ⟨S', hyS', hS'S, hS'⟩ :=
      exists_subsuperset_card_eq hyS (n := 5) (by omega) (by omega)
    exact h5 S' hS' ((dependent_iff_exists_dual τ S').2 ⟨y, hy, hy0, hyS'⟩)

section Semilinear

open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A semilinear map carrying `C` onto itself carries the dual code into itself, with the scalars
inverted, and moves supports by the coordinate permutation. -/
theorem semilinear_dual (C : Submodule F (ι → F)) (π : ι ≃ ι) (scal : ι → Fˣ) (φ : F ≃+* F)
    (h : semilinearMap π scal φ '' (C : Set (ι → F)) = C) (y : ι → F) (hy : y ∈ dualCode C) :
    semilinearMap π (fun k => (scal k)⁻¹) φ y ∈ dualCode C ∧
      supp (semilinearMap π (fun k => (scal k)⁻¹) φ y) = (supp y).image π := by
  constructor
  · intro z hz
    have hz' : z ∈ semilinearMap π scal φ '' (C : Set (ι → F)) := by rw [h]; exact hz
    obtain ⟨x, hx, rfl⟩ := hz'
    have key : ∀ k, semilinearMap π scal φ x k * semilinearMap π (fun k => (scal k)⁻¹) φ y k =
        φ (x (π.symm k) * y (π.symm k)) := fun k => by
      simp only [semilinearMap, map_mul]
      have : (scal k : F) * ((scal k)⁻¹ : Fˣ) = 1 := by simp
      calc _ = ((scal k : F) * ((scal k)⁻¹ : Fˣ)) * (φ (x (π.symm k)) * φ (y (π.symm k))) := by
            ring
        _ = _ := by rw [this, one_mul]
    simp_rw [key]
    rw [← map_sum, Equiv.sum_comp π.symm (fun j => x j * y j), hy x hx, map_zero]
  · ext k
    simp only [supp, mem_filter, mem_univ, true_and, mem_image, semilinearMap, ne_eq, mul_eq_zero,
      Units.ne_zero, false_or, map_eq_zero_iff _ φ.injective]
    constructor
    · intro hk
      exact ⟨π.symm k, hk, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj

/-- Under such a map, the weight shells of the dual code are permuted by the coordinate
permutation. -/
theorem semilinear_dual_weightShell (C : Submodule F (ι → F)) (π : ι ≃ ι) (scal : ι → Fˣ)
    (φ : F ≃+* F) (h : semilinearMap π scal φ '' (C : Set (ι → F)) = C) (w : ℕ) (S : Finset ι)
    (hS : S ∈ weightShell (dualCode C) w) : S.image π ∈ weightShell (dualCode C) w := by
  rw [mem_weightShell] at hS ⊢
  obtain ⟨hcard, y, hy, rfl⟩ := hS
  obtain ⟨hy', hsupp⟩ := semilinear_dual C π scal φ h y hy
  refine ⟨by rw [card_image_of_injective _ π.injective, hcard], _, hy', hsupp⟩

/-- A family of sets of points that is mapped into itself by every element of a group is invariant. -/
theorem smul_eq_of_forall_mem (G : Subgroup (Equiv.Perm ι)) (D : Finset (Finset ι))
    (hD : ∀ π ∈ G, ∀ S ∈ D, S.image π ∈ D) (π : Equiv.Perm ι) (hπ : π ∈ G) : π • D = D := by
  have hsub : ∀ ρ ∈ G, ρ • D ⊆ D := fun ρ hρ T hT => by
    rw [Finset.mem_smul_finset] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    have : ρ • S = S.image ρ := by
      rw [Finset.smul_finset_def]; rfl
    rw [this]
    exact hD ρ hρ S hS
  apply eq_of_subset_of_card_le (hsub π hπ)
  rw [Finset.card_smul_finset]

end Semilinear

section SemilinearPair

open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse of a semilinear map is semilinear. -/
def semilinearInvScal (π : ι ≃ ι) (scal : ι → Fˣ) (φ : F ≃+* F) : ι → Fˣ :=
  fun j => Units.map (φ.symm : F →* F) (scal (π j))⁻¹

theorem semilinearMap_inv (π : ι ≃ ι) (scal : ι → Fˣ) (φ : F ≃+* F) (x : ι → F) :
    semilinearMap π.symm (semilinearInvScal π scal φ) φ.symm (semilinearMap π scal φ x) = x := by
  funext j
  simp only [semilinearMap, semilinearInvScal, Equiv.symm_symm, Units.coe_map, MonoidHom.coe_coe,
    map_mul, RingEquiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem semilinearMap_inv' (π : ι ≃ ι) (scal : ι → Fˣ) (φ : F ≃+* F) (x : ι → F) :
    semilinearMap π scal φ (semilinearMap π.symm (semilinearInvScal π scal φ) φ.symm x) = x := by
  funext k
  simp only [semilinearMap, semilinearInvScal, Equiv.symm_symm, Units.coe_map, MonoidHom.coe_coe,
    map_mul, RingEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-- If a semilinear map carries `C` onto `C'`, its inverse carries `C'` onto `C`. -/
theorem semilinear_image_inv (C C' : Submodule F (ι → F)) (π : ι ≃ ι) (scal : ι → Fˣ)
    (φ : F ≃+* F) (h : semilinearMap π scal φ '' (C : Set (ι → F)) = C') :
    semilinearMap π.symm (semilinearInvScal π scal φ) φ.symm '' (C' : Set (ι → F)) = C := by
  rw [← h, Set.image_image]
  simp_rw [semilinearMap_inv]
  exact Set.image_id' _

/-- A semilinear map carrying `C` onto `C'` carries the dual of `C` into the dual of `C'`, with the
scalars inverted, moving supports by the coordinate permutation. -/
theorem semilinear_dual₂ (C C' : Submodule F (ι → F)) (π : ι ≃ ι) (scal : ι → Fˣ) (φ : F ≃+* F)
    (h : semilinearMap π scal φ '' (C : Set (ι → F)) = C') (y : ι → F) (hy : y ∈ dualCode C) :
    semilinearMap π (fun k => (scal k)⁻¹) φ y ∈ dualCode C' ∧
      supp (semilinearMap π (fun k => (scal k)⁻¹) φ y) = (supp y).image π := by
  constructor
  · intro z hz
    have hz' : z ∈ semilinearMap π scal φ '' (C : Set (ι → F)) := by rw [h]; exact hz
    obtain ⟨x, hx, rfl⟩ := hz'
    have key : ∀ k, semilinearMap π scal φ x k * semilinearMap π (fun k => (scal k)⁻¹) φ y k =
        φ (x (π.symm k) * y (π.symm k)) := fun k => by
      simp only [semilinearMap, map_mul]
      have : (scal k : F) * ((scal k)⁻¹ : Fˣ) = 1 := by simp
      calc _ = ((scal k : F) * ((scal k)⁻¹ : Fˣ)) * (φ (x (π.symm k)) * φ (y (π.symm k))) := by
            ring
        _ = _ := by rw [this, one_mul]
    simp_rw [key]
    rw [← map_sum, Equiv.sum_comp π.symm (fun j => x j * y j), hy x hx, map_zero]
  · ext k
    simp only [supp, mem_filter, mem_univ, true_and, mem_image, semilinearMap, ne_eq, mul_eq_zero,
      Units.ne_zero, false_or, map_eq_zero_iff _ φ.injective]
    constructor
    · intro hk
      exact ⟨π.symm k, hk, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj

/-- A semilinear map carrying `C` onto `C'` moves the weight shells of `C^⊥` into those of `C'^⊥`. -/
theorem semilinear_dual_weightShell₂ (C C' : Submodule F (ι → F)) (π : ι ≃ ι) (scal : ι → Fˣ)
    (φ : F ≃+* F) (h : semilinearMap π scal φ '' (C : Set (ι → F)) = C') (w : ℕ) (S : Finset ι)
    (hS : S ∈ weightShell (dualCode C) w) : S.image π ∈ weightShell (dualCode C') w := by
  rw [mem_weightShell] at hS ⊢
  obtain ⟨hcard, y, hy, rfl⟩ := hS
  obtain ⟨hy', hsupp⟩ := semilinear_dual₂ C C' π scal φ h y hy
  exact ⟨by rw [card_image_of_injective _ π.injective, hcard], _, hy', hsupp⟩

/-- Semilinearly equivalent codes have duals whose weight shells are carried onto each other by one
coordinate permutation. -/
theorem weightShell_dual_of_equivalent (C C' : Submodule F (ι → F)) (π : ι ≃ ι) (scal : ι → Fˣ)
    (φ : F ≃+* F) (h : semilinearMap π scal φ '' (C : Set (ι → F)) = C') (w : ℕ) :
    (weightShell (dualCode C) w).image (fun S => S.image π) = weightShell (dualCode C') w := by
  apply eq_of_subset_of_card_le
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
    exact semilinear_dual_weightShell₂ C C' π scal φ h w S hS
  · have hinv := semilinear_image_inv C C' π scal φ h
    have hsub : (weightShell (dualCode C') w).image (fun S => S.image π.symm) ⊆
        weightShell (dualCode C) w := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
      exact semilinear_dual_weightShell₂ C' C π.symm _ _ hinv w S hS
    have hinj : ∀ (σ : ι ≃ ι), Function.Injective fun S : Finset ι => S.image σ := fun σ S T hST => by
      have := congrArg (fun U => U.image σ.symm) hST
      simpa [image_image] using this
    calc (weightShell (dualCode C') w).card =
        ((weightShell (dualCode C') w).image (fun S => S.image π.symm)).card :=
          (card_image_of_injective _ (hinj π.symm)).symm
      _ ≤ (weightShell (dualCode C) w).card := card_le_card hsub
      _ = ((weightShell (dualCode C) w).image (fun S => S.image π)).card :=
          (card_image_of_injective _ (hinj π)).symm

end SemilinearPair

end NMDSFourDesigns.Formal
