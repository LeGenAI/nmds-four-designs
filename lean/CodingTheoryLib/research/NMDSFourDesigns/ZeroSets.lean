import CodingTheoryLib.research.NMDSFourDesigns.Codes
import CodingTheoryLib.research.NMDSFourDesigns.Zeros

/-!
# Zero sets of members of `W_σ` through four points (Proposition 3.4, equation (3))

`q = 2^(2e+1)`, `e ≥ 2`, `σ = 2^(e+1)`, characteristic `2`.

* `prop_3_4_1`: for `τ ∈ {4, σ}`, any five points are independent for `W_τ`;
* `prop_3_4`: `Λ_T = vanishing σ T` has dimension `2` for `|T| = 4` and `Λ_{T ∪ {u}}` dimension `1`;
  the weight-6 shells of `C_σ^⊥`, `C_4^⊥` are the dependent 6-sets; a 6-set is dependent iff it is the
  zero set of a nonzero member of `W_σ`;
* `prop_3_4_4_blocks`: blocks through `T` are the zero sets of members of `Λ_T` with six zeros,
  unique up to scalars;
* `eq_3_1`, `eq_3_1_members`: `q - 3 = 2 N₆ + N₅`, counting points and counting members.

Reusable pieces (any `τ`):
* `restrictLin`, `vanishing_eq_ker`, `finrank_vanishing_add_finrank_span`: `vanishing τ S` is the
  kernel of the restriction to `S`, of dimension `6 - rank`;
* `finrank_vanishing_of_not_dependent`, `lt_finrank_vanishing_of_dependent`;
* `mem_zeroSet_wForm_iff`, `mem_vanishing_iff_subset`: `c ∈ vanishing τ S ↔ S ⊆ zeroSet (wForm τ c)`;
* `crossPoly`: `A B' - A' B`, which vanishes identically on a 2-dimensional `vanishing τ S`, `|S| = 5`;
* `not_dependent_five_of_hat`: five points are independent once nonzero members of `Ŵ_τ` have capped
  zero count `≤ 3`;
* `card_filter_mem_ne_zero`: a subspace `V` of `F^6` has `q^dim V - 1` nonzero vectors.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

set_option linter.unusedSectionVars false

/-! ## Restriction to a set of points -/

section Restrict

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem mem_vanishing_iff (τ : ℕ) (S : Finset (Option F)) (c : Fin 6 → F) :
    c ∈ vanishing τ S ↔ ∀ x ∈ S, ∑ i, c i * column τ x i = 0 := Iff.rfl

/-- The restriction of a coefficient vector to the points of `S`. -/
def restrictLin (τ : ℕ) (S : Finset (Option F)) : (Fin 6 → F) →ₗ[F] (S → F) :=
  (Matrix.of fun (x : S) (i : Fin 6) => column τ (x : Option F) i).mulVecLin

theorem restrictLin_apply (τ : ℕ) (S : Finset (Option F)) (c : Fin 6 → F) (x : S) :
    restrictLin τ S c x = ∑ i, c i * column τ (x : Option F) i := by
  simp only [restrictLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem vanishing_eq_ker (τ : ℕ) (S : Finset (Option F)) :
    vanishing τ S = LinearMap.ker (restrictLin τ S) := by
  ext c
  rw [mem_vanishing_iff, LinearMap.mem_ker, funext_iff]
  simp only [restrictLin_apply, Pi.zero_apply]
  constructor
  · intro h x
    exact h x x.2
  · intro h x hx
    exact h ⟨x, hx⟩

theorem finrank_vanishing_add_finrank_span (τ : ℕ) (S : Finset (Option F)) :
    Module.finrank F (vanishing τ S) +
      Module.finrank F (Submodule.span F (Set.range fun x : S => column τ (x : Option F))) = 6 := by
  have h := LinearMap.finrank_range_add_finrank_ker (restrictLin (F := F) τ S)
  rw [Module.finrank_fin_fun] at h
  have : Module.finrank F (LinearMap.range (restrictLin (F := F) τ S)) =
      Module.finrank F (Submodule.span F (Set.range fun x : S => column τ (x : Option F))) := by
    have h' : Module.finrank F (LinearMap.range (restrictLin (F := F) τ S)) =
        (Matrix.of fun (x : S) (i : Fin 6) => column τ (x : Option F) i).rank := rfl
    rw [h', Matrix.rank_eq_finrank_span_row]
    rfl
  rw [vanishing_eq_ker]
  omega

theorem finrank_vanishing_of_not_dependent {τ : ℕ} {S : Finset (Option F)} (h : ¬ Dependent τ S) :
    Module.finrank F (vanishing τ S) + S.card = 6 := by
  have h1 := finrank_vanishing_add_finrank_span (F := F) τ S
  unfold Dependent at h
  rw [not_not] at h
  rw [finrank_span_eq_card h, Fintype.card_coe] at h1
  exact h1

theorem lt_finrank_vanishing_of_dependent {τ : ℕ} {S : Finset (Option F)} (h : Dependent τ S) :
    6 < Module.finrank F (vanishing τ S) + S.card := by
  have h1 := finrank_vanishing_add_finrank_span (F := F) τ S
  have h2 : Module.finrank F (Submodule.span F (Set.range fun x : S => column τ (x : Option F))) ≤
      S.card := by
    have := finrank_range_le_card (R := F) (fun x : S => column τ (x : Option F))
    rw [Fintype.card_coe] at this
    exact this
  have h3 : Module.finrank F (Submodule.span F (Set.range fun x : S => column τ (x : Option F))) ≠
      S.card := by
    intro heq
    apply h
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe]
    exact heq.symm
  omega

theorem exists_mem_ne_zero_of_finrank_pos {V : Submodule F (Fin 6 → F)}
    (h : 0 < Module.finrank F V) : ∃ c ∈ V, c ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hV
  rw [hV, finrank_bot] at h
  exact lt_irrefl 0 h

theorem dependent_mono {τ : ℕ} {S S' : Finset (Option F)} (h : S ⊆ S') (hS : Dependent τ S) :
    Dependent τ S' := by
  rw [dependent_iff_exists_dual] at hS ⊢
  obtain ⟨y, hy, hy0, hyS⟩ := hS
  exact ⟨y, hy, hy0, hyS.trans h⟩

theorem sum_column_some (τ : ℕ) (c : Fin 6 → F) (t : F) :
    ∑ i, c i * column τ (some t) i =
      (c 0 + c 1 * t + c 2 * t ^ 2) + t ^ τ * (c 3 + c 4 * t + c 5 * t ^ 2) := by
  simp only [column, Fin.sum_univ_six, wExp]
  simp
  ring

theorem sum_column_none (τ : ℕ) (c : Fin 6 → F) : ∑ i, c i * column τ none i = c 5 := by
  simp [column, Pi.single_apply]

theorem mem_zeroSet_wForm_iff {τ : ℕ} (hτ : 3 ≤ τ) (c : Fin 6 → F) (x : Option F) :
    x ∈ zeroSet (τ + 2) (wForm τ c) ↔ ∑ i, c i * column τ x i = 0 := by
  rw [mem_zeroSet_iff, ← codeword_eq_formEval hτ]
  rfl

theorem mem_vanishing_iff_subset {τ : ℕ} (hτ : 3 ≤ τ) (c : Fin 6 → F) (S : Finset (Option F)) :
    c ∈ vanishing τ S ↔ S ⊆ zeroSet (τ + 2) (wForm τ c) := by
  rw [mem_vanishing_iff, Finset.subset_iff]
  simp only [mem_zeroSet_wForm_iff hτ]

theorem zeroSet_wForm_smul {τ : ℕ} (hτ : 3 ≤ τ) (c : Fin 6 → F) {a : F} (ha : a ≠ 0) :
    zeroSet (τ + 2) (wForm τ (a • c)) = zeroSet (τ + 2) (wForm τ c) := by
  ext x
  rw [mem_zeroSet_wForm_iff hτ, mem_zeroSet_wForm_iff hτ]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_eq_zero, ha, false_or]

/-- A nonzero form of degree `d` vanishing on `S` has capped zero count at least `|S|`. -/
theorem card_le_cappedZeros_of_vanish {d : ℕ} {f : F[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ d)
    (S : Finset (Option F)) (hS : ∀ x ∈ S, formEval d f x = 0) : S.card ≤ cappedZeros d f := by
  have hsub : S ⊆ zeroSet d f := fun x hx => mem_zeroSet_iff.2 (hS x hx)
  exact (card_le_card hsub).trans (card_zeroSet_le_cappedZeros hf hd)

/-- A nonzero form of degree `d` vanishes on at most `d` points. -/
theorem card_le_of_vanish {d : ℕ} {f : F[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ d)
    (S : Finset (Option F)) (hS : ∀ x ∈ S, formEval d f x = 0) : S.card ≤ d := by
  calc S.card = ∑ _x ∈ S, 1 := by simp
    _ ≤ ∑ x ∈ S, mult d f x := sum_le_sum fun x hx => (one_le_mult_iff hf hd x).2 (hS x hx)
    _ ≤ ∑ x, mult d f x := sum_le_sum_of_subset (subset_univ S)
    _ ≤ d := sum_mult_le hd

end Restrict

/-! ## Five points are independent -/

section Five

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `A B' - A' B` for `c = (A, B)`, `c' = (A', B')`. -/
noncomputable def crossPoly (c c' : Fin 6 → F) : F[X] :=
  C (c 0 * c' 3 - c' 0 * c 3) +
  C (c 0 * c' 4 + c 1 * c' 3 - c' 0 * c 4 - c' 1 * c 3) * X +
  C (c 0 * c' 5 + c 1 * c' 4 + c 2 * c' 3 - c' 0 * c 5 - c' 1 * c 4 - c' 2 * c 3) * X ^ 2 +
  C (c 1 * c' 5 + c 2 * c' 4 - c' 1 * c 5 - c' 2 * c 4) * X ^ 3 +
  C (c 2 * c' 5 - c' 2 * c 5) * X ^ 4

theorem natDegree_crossPoly_le (c c' : Fin 6 → F) : (crossPoly c c').natDegree ≤ 4 := by
  unfold crossPoly
  compute_degree

theorem coeff_crossPoly_four (c c' : Fin 6 → F) :
    (crossPoly c c').coeff 4 = c 2 * c' 5 - c' 2 * c 5 := by
  simp only [crossPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num

theorem coeff_crossPoly_three (c c' : Fin 6 → F) :
    (crossPoly c c').coeff 3 = c 1 * c' 5 + c 2 * c' 4 - c' 1 * c 5 - c' 2 * c 4 := by
  simp only [crossPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num

theorem eval_crossPoly_eq_zero {τ : ℕ} {c c' : Fin 6 → F} {t : F}
    (hc : ∑ i, c i * column τ (some t) i = 0) (hc' : ∑ i, c' i * column τ (some t) i = 0) :
    (crossPoly c c').eval t = 0 := by
  rw [sum_column_some] at hc hc'
  have : (crossPoly c c').eval t =
      (c 0 + c 1 * t + c 2 * t ^ 2) * (c' 3 + c' 4 * t + c' 5 * t ^ 2) -
        (c' 0 + c' 1 * t + c' 2 * t ^ 2) * (c 3 + c 4 * t + c 5 * t ^ 2) := by
    simp [crossPoly]
    ring
  rw [this]
  linear_combination (c' 3 + c' 4 * t + c' 5 * t ^ 2) * hc - (c 3 + c 4 * t + c 5 * t ^ 2) * hc'

/-- On five points, `A B' - A' B` vanishes for any two members vanishing there. -/
theorem crossPoly_eq_zero {τ : ℕ} {S : Finset (Option F)} (hS : S.card = 5) {c c' : Fin 6 → F}
    (hc : c ∈ vanishing τ S) (hc' : c' ∈ vanishing τ S) : crossPoly c c' = 0 := by
  by_contra hne
  have := card_le_of_vanish hne (natDegree_crossPoly_le c c') S ?_
  · omega
  intro x hx
  cases x with
  | none =>
    have h5 := hc none hx
    have h5' := hc' none hx
    rw [sum_column_none] at h5 h5'
    simp [formEval, coeff_crossPoly_four, h5, h5']
  | some t => exact eval_crossPoly_eq_zero (hc _ hx) (hc' _ hx)

/-- In a subspace of dimension `≥ 2` on which two coordinates are proportional, some nonzero vector
has both coordinates zero. -/
theorem exists_ne_zero_two_coords {V : Submodule F (Fin 6 → F)} (hV : 2 ≤ Module.finrank F V)
    (j k : Fin 6) (hcross : ∀ c ∈ V, ∀ c' ∈ V, c j * c' k = c' j * c k) :
    ∃ c ∈ V, c ≠ 0 ∧ c j = 0 ∧ c k = 0 := by
  by_contra hcon
  push_neg at hcon
  let φ : V →ₗ[F] F × F :=
    ((LinearMap.proj j).comp V.subtype).prod ((LinearMap.proj k).comp V.subtype)
  have hφ : ∀ v : V, φ v = ((v : Fin 6 → F) j, (v : Fin 6 → F) k) := fun v => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [hφ, Prod.mk_eq_zero] at hv
    by_contra hv0
    exact hcon v v.2 (fun h => hv0 (Subtype.ext h)) hv.1 hv.2
  have hrange : LinearMap.range φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj]
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self] at hle
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  obtain ⟨v, hv⟩ : ((1 : F), (0 : F)) ∈ LinearMap.range φ := by rw [hrange]; trivial
  obtain ⟨w, hw⟩ : ((0 : F), (1 : F)) ∈ LinearMap.range φ := by rw [hrange]; trivial
  rw [hφ, Prod.mk.injEq] at hv hw
  have := hcross v v.2 w w.2
  rw [hv.1, hv.2, hw.1, hw.2] at this
  simp at this

theorem eval_hatForm_four (τ : ℕ) (h : Fin 4 → F) (t : F) :
    (hatForm τ h).eval t = h 0 + h 1 * t + t ^ τ * (h 2 + h 3 * t) := by
  simp [hatForm_eq]

theorem coeff_hatForm_succ {τ : ℕ} (hτ : 2 ≤ τ) (h : Fin 4 → F) :
    (hatForm τ h).coeff (τ + 1) = h 3 := by
  have := coeff_hatForm_hatExp hτ h 3
  simpa [hatExp] using this

/-- Any five points are independent for `W_τ`, given Lemma 3.3(1) for `Ŵ_τ`. -/
theorem not_dependent_five_of_hat {τ : ℕ} (hτ2 : 2 ≤ τ)
    (H1 : ∀ h : Fin 4 → F, h ≠ 0 → cappedZeros (τ + 1) (hatForm τ h) ≤ 3)
    (S : Finset (Option F)) (hS : S.card = 5) : ¬ Dependent τ S := by
  intro hdep
  have hV : 2 ≤ Module.finrank F (vanishing τ S) := by
    have := lt_finrank_vanishing_of_dependent hdep
    omega
  have hcr : ∀ c ∈ vanishing τ S, ∀ c' ∈ vanishing τ S, crossPoly c c' = 0 :=
    fun c hc c' hc' => crossPoly_eq_zero hS hc hc'
  obtain ⟨c, hcV, hc0, hc2, hc5, hc4⟩ : ∃ c ∈ vanishing τ S, c ≠ 0 ∧ c 2 = 0 ∧ c 5 = 0 ∧
      (none ∈ S → c 4 = 0) := by
    by_cases hn : none ∈ S
    · have h5 : ∀ c ∈ vanishing τ S, c 5 = 0 := fun c hc => by
        have := hc none hn
        rwa [sum_column_none] at this
      obtain ⟨c, hcV, hc0, h2, h4⟩ := exists_ne_zero_two_coords hV 2 4 (fun c hc c' hc' => by
        have := congrArg (coeff · 3) (hcr c hc c' hc')
        simp only [coeff_crossPoly_three, h5 c hc, h5 c' hc', coeff_zero] at this
        linear_combination this)
      exact ⟨c, hcV, hc0, h2, h5 c hcV, fun _ => h4⟩
    · obtain ⟨c, hcV, hc0, h2, h5⟩ := exists_ne_zero_two_coords hV 2 5 (fun c hc c' hc' => by
        have := congrArg (coeff · 4) (hcr c hc c' hc')
        simp only [coeff_crossPoly_four, coeff_zero] at this
        linear_combination this)
      exact ⟨c, hcV, hc0, h2, h5, fun h => absurd h hn⟩
  set h : Fin 4 → F := ![c 0, c 1, c 3, c 4] with hdef
  have hh0 : h ≠ 0 := by
    intro hh
    apply hc0
    have e0 := congrFun hh 0
    have e1 := congrFun hh 1
    have e2 := congrFun hh 2
    have e3 := congrFun hh 3
    simp [hdef] at e0 e1 e2 e3
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3, hc2, hc5]
  have hzero : ∀ x ∈ S, formEval (τ + 1) (hatForm τ h) x = 0 := by
    intro x hx
    cases x with
    | none =>
      simp only [formEval, coeff_hatForm_succ hτ2]
      simpa [hdef] using hc4 hx
    | some t =>
      have := hcV _ hx
      rw [sum_column_some, hc2, hc5] at this
      simp only [formEval, eval_hatForm_four]
      simp only [hdef]
      simp
      linear_combination this
  have h1 := card_le_cappedZeros_of_vanish ((hatForm_eq_zero_iff hτ2).not.2 hh0)
    (natDegree_hatForm_le τ h) S hzero
  have h2 := H1 h hh0
  omega

end Five


/-! ## Four points, blocks and the count (equation (3)), for a general exponent -/

section General

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem not_dependent_of_card_le {τ : ℕ}
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (hcard : 5 ≤ Fintype.card (Option F)) (S : Finset (Option F)) (hS : S.card ≤ 5) :
    ¬ Dependent τ S := by
  obtain ⟨S', hSS', -, hS'⟩ := exists_subsuperset_card_eq (subset_univ S) hS (by rwa [card_univ])
  exact fun h => H5 S' hS' (dependent_mono hSS' h)

theorem finrank_vanishing_four_of {τ : ℕ}
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (hcard : 5 ≤ Fintype.card (Option F)) (T : Finset (Option F)) (hT : T.card = 4) :
    Module.finrank F (vanishing τ T) = 2 := by
  have := finrank_vanishing_of_not_dependent (not_dependent_of_card_le H5 hcard T (by omega))
  omega

theorem finrank_vanishing_insert_of {τ : ℕ}
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (T : Finset (Option F)) (hT : T.card = 4) (u : Option F) (hu : u ∉ T) :
    Module.finrank F (vanishing τ (insert u T)) = 1 := by
  have hc : (insert u T).card = 5 := by rw [card_insert_of_notMem hu, hT]
  have := finrank_vanishing_of_not_dependent (H5 _ hc)
  omega

theorem vanishing_anti {τ : ℕ} {S S' : Finset (Option F)} (h : S ⊆ S') :
    vanishing τ S' ≤ vanishing τ S :=
  fun _ hc x hx => hc x (h hx)

/-- A 6-set is dependent iff it is the zero set of a nonzero member (given `≤ 6` zeros). -/
theorem dependent_six_iff_of {τ : ℕ} (hτ : 3 ≤ τ)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    (S : Finset (Option F)) (hS : S.card = 6) :
    Dependent τ S ↔ ∃ c : Fin 6 → F, c ≠ 0 ∧ zeroSet (τ + 2) (wForm τ c) = S := by
  constructor
  · intro hdep
    have h1 := lt_finrank_vanishing_of_dependent hdep
    obtain ⟨c, hcV, hc0⟩ := exists_mem_ne_zero_of_finrank_pos (V := vanishing τ S) (by omega)
    refine ⟨c, hc0, ?_⟩
    have hsub := (mem_vanishing_iff_subset hτ c S).1 hcV
    exact (eq_of_subset_of_card_le hsub (by rw [hS]; exact H6 c hc0)).symm
  · rintro ⟨c, hc0, hZ⟩
    by_contra hind
    have h1 := finrank_vanishing_of_not_dependent hind
    have hcV : c ∈ vanishing τ S := (mem_vanishing_iff_subset hτ c S).2 hZ.ge
    have h0 : Module.finrank F (vanishing τ S) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at h0
    rw [h0, Submodule.mem_bot] at hcV
    exact hc0 hcV

theorem exists_smul_eq_of_finrank_one {V : Submodule F (Fin 6 → F)}
    (hV : Module.finrank F V = 1) {c c' : Fin 6 → F} (hc : c ∈ V) (hc0 : c ≠ 0) (hc' : c' ∈ V) :
    ∃ a : F, c' = a • c := by
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨c, hc⟩ : V)
    (fun h => hc0 (congrArg Subtype.val h))).1 hV ⟨c', hc'⟩
  exact ⟨a, by simpa using (congrArg Subtype.val ha).symm⟩

theorem exists_mem_sdiff_of_block {T B : Finset (Option F)} (hT : T.card = 4) (hB : B.card = 6)
    (hTB : T ⊆ B) : ∃ u ∈ B, u ∉ T := by
  have : (B \ T).card = 2 := by rw [card_sdiff_of_subset hTB]; omega
  obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < (B \ T).card)
  rw [mem_sdiff] at hu
  exact ⟨u, hu⟩

theorem finrank_vanishing_block {τ : ℕ}
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    {T : Finset (Option F)} (hT : T.card = 4) {B : Finset (Option F)}
    (hB : B ∈ dependentSixSets τ) (hTB : T ⊆ B) : Module.finrank F (vanishing τ B) = 1 := by
  rw [mem_dependentSixSets] at hB
  have h1 := lt_finrank_vanishing_of_dependent hB.2
  obtain ⟨u, huB, huT⟩ := exists_mem_sdiff_of_block hT hB.1 hTB
  have h2 := Submodule.finrank_mono (vanishing_anti (τ := τ) (insert_subset huB hTB))
  rw [finrank_vanishing_insert_of H5 T hT u huT] at h2
  omega

/-- Two blocks through `T ∪ {u}` coincide. -/
theorem block_unique {τ : ℕ} (hτ : 3 ≤ τ)
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    {T : Finset (Option F)} (hT : T.card = 4) {u : Option F} (hu : u ∉ T)
    {B₁ B₂ : Finset (Option F)} (hB₁ : B₁ ∈ dependentSixSets τ) (hB₂ : B₂ ∈ dependentSixSets τ)
    (h₁ : insert u T ⊆ B₁) (h₂ : insert u T ⊆ B₂) : B₁ = B₂ := by
  rw [mem_dependentSixSets] at hB₁ hB₂
  obtain ⟨c₁, hc₁, rfl⟩ := (dependent_six_iff_of hτ H6 B₁ hB₁.1).1 hB₁.2
  obtain ⟨c₂, hc₂, rfl⟩ := (dependent_six_iff_of hτ H6 _ hB₂.1).1 hB₂.2
  have hV₁ : c₁ ∈ vanishing τ (insert u T) := (mem_vanishing_iff_subset hτ _ _).2 h₁
  have hV₂ : c₂ ∈ vanishing τ (insert u T) := (mem_vanishing_iff_subset hτ _ _).2 h₂
  obtain ⟨a, rfl⟩ :=
    exists_smul_eq_of_finrank_one (finrank_vanishing_insert_of H5 T hT u hu) hV₁ hc₁ hV₂
  have ha : a ≠ 0 := by
    rintro rfl
    exact hc₂ (zero_smul F c₁)
  rw [zeroSet_wForm_smul hτ c₁ ha]

theorem blocks_of {τ : ℕ} (hτ : 3 ≤ τ)
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    (T : Finset (Option F)) (hT : T.card = 4) :
    (∀ c ∈ vanishing τ T, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card = 6 →
        zeroSet (τ + 2) (wForm τ c) ∈ dependentSixSets τ ∧ T ⊆ zeroSet (τ + 2) (wForm τ c)) ∧
      ∀ B ∈ dependentSixSets (F := F) τ, T ⊆ B →
        ∃ c ∈ vanishing τ T, c ≠ 0 ∧ zeroSet (τ + 2) (wForm τ c) = B ∧
          ∀ c' ∈ vanishing τ T, c' ≠ 0 → zeroSet (τ + 2) (wForm τ c') = B →
            ∃ a : F, c' = a • c := by
  refine ⟨fun c hc hc0 h6 => ⟨?_, (mem_vanishing_iff_subset hτ c T).1 hc⟩, fun B hB hTB => ?_⟩
  · rw [mem_dependentSixSets]
    exact ⟨h6, (dependent_six_iff_of hτ H6 _ h6).2 ⟨c, hc0, rfl⟩⟩
  · have hB' := (mem_dependentSixSets τ B).1 hB
    obtain ⟨c, hc0, hZ⟩ := (dependent_six_iff_of hτ H6 B hB'.1).1 hB'.2
    have hcB : c ∈ vanishing τ B := (mem_vanishing_iff_subset hτ c B).2 hZ.ge
    refine ⟨c, vanishing_anti hTB hcB, hc0, hZ, fun c' _ hc'0 hZ' => ?_⟩
    have hc'B : c' ∈ vanishing τ B := (mem_vanishing_iff_subset hτ c' B).2 hZ'.ge
    exact exists_smul_eq_of_finrank_one (finrank_vanishing_block H5 hT hB hTB) hcB hc0 hc'B

theorem eq_3_1_of {τ : ℕ} (hτ : 3 ≤ τ)
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    (T : Finset (Option F)) (hT : T.card = 4) :
    Fintype.card F - 3 =
      2 * ((dependentSixSets τ).filter fun B => T ⊆ B).card +
        (univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets τ, T ⊆ B → u ∉ B).card := by
  set DT := (dependentSixSets (F := F) τ).filter fun B => T ⊆ B with hDT
  set U := univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets τ, T ⊆ B → u ∉ B with hU
  set P := DT.biUnion fun B => B \ T with hP
  have hPU : P ∪ U = univ \ T := by
    ext u
    simp only [hP, hU, hDT, mem_union, mem_biUnion, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (⟨B, -, -, huT⟩ | ⟨huT, -⟩) <;> exact huT
    · intro huT
      by_cases h : ∃ B ∈ dependentSixSets τ, T ⊆ B ∧ u ∈ B
      · obtain ⟨B, hB, hTB, huB⟩ := h
        exact Or.inl ⟨B, ⟨hB, hTB⟩, huB, huT⟩
      · push_neg at h
        exact Or.inr ⟨huT, fun B hB hTB => h B hB hTB⟩
  have hdisj : Disjoint P U := by
    rw [disjoint_left]
    intro u hPu hUu
    simp only [hP, hU, hDT, mem_biUnion, mem_filter, mem_sdiff, mem_univ, true_and] at hPu hUu
    obtain ⟨B, ⟨hB, hTB⟩, huB, -⟩ := hPu
    exact hUu.2 B hB hTB huB
  have hcardP : P.card = 2 * DT.card := by
    rw [hP, card_biUnion]
    · rw [sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
      intro B hB
      rw [hDT, mem_filter] at hB
      rw [card_sdiff_of_subset hB.2, ((mem_dependentSixSets τ B).1 hB.1).1, hT]
    · intro B₁ hB₁ B₂ hB₂ hne
      rw [Function.onFun, disjoint_left]
      intro u hu₁ hu₂
      rw [mem_sdiff] at hu₁ hu₂
      have hB₁' := (mem_filter.1 (mem_coe.1 hB₁))
      have hB₂' := (mem_filter.1 (mem_coe.1 hB₂))
      exact hne (block_unique hτ H5 H6 hT hu₁.2 hB₁'.1 hB₂'.1 (insert_subset hu₁.1 hB₁'.2)
        (insert_subset hu₂.1 hB₂'.2))
  have h1 := card_union_of_disjoint hdisj
  rw [hPU, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_option, hT, hcardP] at h1
  omega

/-- The number of nonzero vectors of a subspace of `F^6`. -/
theorem card_filter_mem_ne_zero (V : Submodule F (Fin 6 → F))
    [DecidablePred fun c : Fin 6 → F => c ∈ V ∧ c ≠ 0] :
    (univ.filter fun c : Fin 6 → F => c ∈ V ∧ c ≠ 0).card =
      Fintype.card F ^ Module.finrank F V - 1 := by
  classical
  have h1 : (univ.filter fun c : Fin 6 → F => c ∈ V).card =
      Fintype.card F ^ Module.finrank F V := by
    rw [← Module.card_eq_pow_finrank (K := F) (V := V), Fintype.card_subtype]
  have h2 : (univ.filter fun c : Fin 6 → F => c ∈ V ∧ c ≠ 0) =
      (univ.filter fun c : Fin 6 → F => c ∈ V).erase 0 := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    tauto
  rw [h2, card_erase_of_mem (by simp), h1]

open scoped Classical in
/-- Equation (3), counting members of `Λ_T`, for a general exponent. -/
theorem eq_3_1_members_of {τ : ℕ} (hτ : 3 ≤ τ)
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    (T : Finset (Option F)) (hT : T.card = 4) :
    (Fintype.card F - 1) * (Fintype.card F - 3) =
        2 * (univ.filter fun c : Fin 6 → F => c ∈ vanishing τ T ∧ c ≠ 0 ∧
            (zeroSet (τ + 2) (wForm τ c)).card = 6).card +
          (univ.filter fun c : Fin 6 → F => c ∈ vanishing τ T ∧ c ≠ 0 ∧
            (zeroSet (τ + 2) (wForm τ c)).card = 5).card ∧
      (univ.filter fun c : Fin 6 → F => c ∈ vanishing τ T ∧ c ≠ 0 ∧
          (zeroSet (τ + 2) (wForm τ c)).card = 6).card =
        (Fintype.card F - 1) * ((dependentSixSets τ).filter fun B => T ⊆ B).card := by
  set N := univ.filter fun c : Fin 6 → F => c ∈ vanishing τ T ∧ c ≠ 0 with hN
  have hTZ : ∀ c ∈ N, T ⊆ zeroSet (τ + 2) (wForm τ c) ∧
      (zeroSet (τ + 2) (wForm τ c)).card ≤ 6 := by
    intro c hc
    rw [hN, mem_filter] at hc
    exact ⟨(mem_vanishing_iff_subset hτ c T).1 hc.2.1, H6 c hc.2.2⟩
  have hN6 : (N.filter fun c => (zeroSet (τ + 2) (wForm τ c)).card = 6) =
      univ.filter fun c : Fin 6 → F => c ∈ vanishing τ T ∧ c ≠ 0 ∧
        (zeroSet (τ + 2) (wForm τ c)).card = 6 := by
    ext c
    simp [hN, and_assoc]
  have hN5 : (N.filter fun c => (zeroSet (τ + 2) (wForm τ c)).card = 5) =
      univ.filter fun c : Fin 6 → F => c ∈ vanishing τ T ∧ c ≠ 0 ∧
        (zeroSet (τ + 2) (wForm τ c)).card = 5 := by
    ext c
    simp [hN, and_assoc]
  have hA : ∑ c ∈ N, (zeroSet (τ + 2) (wForm τ c) \ T).card =
      2 * (N.filter fun c => (zeroSet (τ + 2) (wForm τ c)).card = 6).card +
        (N.filter fun c => (zeroSet (τ + 2) (wForm τ c)).card = 5).card := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨hsub, hle⟩ := hTZ c hc
    rw [card_sdiff_of_subset hsub, hT]
    have := card_le_card hsub
    rw [hT] at this
    split_ifs <;> omega
  have hB : ∑ c ∈ N, (zeroSet (τ + 2) (wForm τ c) \ T).card =
      (Fintype.card F - 3) * (Fintype.card F - 1) := by
    have h1 : ∀ c, (zeroSet (τ + 2) (wForm τ c) \ T).card =
        ∑ u ∈ univ \ T, if u ∈ zeroSet (τ + 2) (wForm τ c) then 1 else 0 := by
      intro c
      rw [← card_filter]
      congr 1
      ext u
      simp only [mem_sdiff, mem_filter, mem_univ, true_and]
      tauto
    simp_rw [h1]
    rw [sum_comm, sum_congr rfl (g := fun _ => Fintype.card F - 1)]
    · rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ T), card_univ,
        Fintype.card_option, hT]
      congr 1
    · intro u hu
      rw [mem_sdiff] at hu
      rw [← card_filter]
      have : (N.filter fun c => u ∈ zeroSet (τ + 2) (wForm τ c)) =
          univ.filter fun c : Fin 6 → F => c ∈ vanishing τ (insert u T) ∧ c ≠ 0 := by
        ext c
        simp only [hN, mem_filter, mem_univ, true_and]
        rw [mem_vanishing_iff_subset hτ c T, mem_vanishing_iff_subset hτ c (insert u T),
          insert_subset_iff]
        tauto
      rw [this, card_filter_mem_ne_zero, finrank_vanishing_insert_of H5 T hT u hu.2, pow_one]
  refine ⟨?_, ?_⟩
  · rw [← hN6, ← hN5, ← hA, hB, mul_comm]
  · rw [card_eq_sum_card_fiberwise (f := fun c => zeroSet (τ + 2) (wForm τ c))
      (t := (dependentSixSets τ).filter fun B => T ⊆ B)]
    · rw [sum_congr rfl (g := fun _ => Fintype.card F - 1), sum_const, smul_eq_mul, mul_comm]
      intro B hB
      rw [mem_filter] at hB
      have hB6 := ((mem_dependentSixSets τ B).1 hB.1).1
      have hfib : ((univ.filter fun c : Fin 6 → F => c ∈ vanishing τ T ∧ c ≠ 0 ∧
          (zeroSet (τ + 2) (wForm τ c)).card = 6).filter
            fun c => zeroSet (τ + 2) (wForm τ c) = B) =
          univ.filter fun c : Fin 6 → F => c ∈ vanishing τ B ∧ c ≠ 0 := by
        ext c
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨-, hc0, -⟩, hcB⟩
          exact ⟨(mem_vanishing_iff_subset hτ c B).2 hcB.ge, hc0⟩
        · rintro ⟨hcB, hc0⟩
          have hsub := (mem_vanishing_iff_subset hτ c B).1 hcB
          have heq : zeroSet (τ + 2) (wForm τ c) = B :=
            (eq_of_subset_of_card_le hsub (by rw [hB6]; exact H6 c hc0)).symm
          exact ⟨⟨vanishing_anti hB.2 hcB, hc0, by rw [heq, hB6]⟩, heq⟩
      rw [hfib, card_filter_mem_ne_zero, finrank_vanishing_block H5 hT hB.1 hB.2, pow_one]
    · intro c hc
      rw [mem_coe, mem_filter] at hc
      obtain ⟨-, hcT, hc0, h6⟩ := hc
      obtain ⟨hD, hTZ⟩ := (blocks_of hτ H5 H6 T hT).1 c hcT hc0 h6
      exact mem_coe.2 (mem_filter.2 ⟨hD, hTZ⟩)

end General

/-! ## The statements of the paper -/

section Final

theorem two_le_tau_of {e τ : ℕ} (hτ : τ = 4 ∨ τ = 2 ^ (e + 1)) : 2 ≤ τ := by
  rcases hτ with rfl | rfl
  · norm_num
  · have : 2 ^ 1 ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this

theorem three_le_sigma (e : ℕ) (he : 2 ≤ e) : 3 ≤ 2 ^ (e + 1) := by
  have : 2 ^ 3 ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem five_le_card_option {F : Type*} [Fintype F] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) : 5 ≤ Fintype.card (Option F) := by
  rw [Fintype.card_option, hq]
  have : 2 ^ 5 ≤ 2 ^ (2 * e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Proposition 3.4(1), for `τ = σ` and also for `τ = 4`: any five points are independent. -/
theorem prop_3_4_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (τ : ℕ) (hτ : τ = 4 ∨ τ = 2 ^ (e + 1))
    (S : Finset (Option F)) (hS : S.card = 5) :
    ¬ Dependent τ S :=
  not_dependent_five_of_hat (two_le_tau_of hτ) (fun h hh => lem_3_3_1 e he hq τ hτ h hh) S hS

/-- Proposition 3.4(2)-(4). -/
theorem prop_3_4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    (∀ T : Finset (Option F), T.card = 4 →
        Module.finrank F (vanishing (2 ^ (e + 1)) T) = 2 ∧
          ∀ u ∉ T, Module.finrank F (vanishing (2 ^ (e + 1)) (insert u T)) = 1) ∧
      weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 = dependentSixSets (2 ^ (e + 1)) ∧
      weightShell (dualCode (evalCode (F := F) 4)) 6 = dependentSixSets 4 ∧
      ∀ S : Finset (Option F), S.card = 6 →
        (Dependent (2 ^ (e + 1)) S ↔
          ∃ c : Fin 6 → F, c ≠ 0 ∧ zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) = S) := by
  have H5 := prop_3_4_1 e he hq (2 ^ (e + 1)) (Or.inr rfl)
  have H5' := prop_3_4_1 e he hq 4 (Or.inl rfl)
  have H6 : ∀ c : Fin 6 → F, c ≠ 0 →
      (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card ≤ 6 :=
    fun c hc => (lem_3_3_2 e he hq c hc).2.1
  exact ⟨fun T hT => ⟨finrank_vanishing_four_of H5 (five_le_card_option e he hq) T hT,
      fun u hu => finrank_vanishing_insert_of H5 T hT u hu⟩,
    weightShell_dual_eq_dependentSixSets _ H5, weightShell_dual_eq_dependentSixSets _ H5',
    fun S hS => dependent_six_iff_of (three_le_sigma e he) H6 S hS⟩

/-- Proposition 3.4(4) for the blocks through four points, with uniqueness up to scalars. -/
theorem prop_3_4_4_blocks {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ)
    (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (T : Finset (Option F)) (hT : T.card = 4) :
    (∀ c ∈ vanishing (2 ^ (e + 1)) T, c ≠ 0 → (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 6 →
        zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ∈ dependentSixSets (2 ^ (e + 1)) ∧
          T ⊆ zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)) ∧
      ∀ B ∈ dependentSixSets (F := F) (2 ^ (e + 1)), T ⊆ B →
        ∃ c ∈ vanishing (2 ^ (e + 1)) T, c ≠ 0 ∧ zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) = B ∧
          ∀ c' ∈ vanishing (2 ^ (e + 1)) T, c' ≠ 0 → zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c') = B →
            ∃ a : F, c' = a • c :=
  blocks_of (three_le_sigma e he) (prop_3_4_1 e he hq (2 ^ (e + 1)) (Or.inr rfl))
    (fun c hc => (lem_3_3_2 e he hq c hc).2.1) T hT

/-- Equation (3): `q - 3 = 2 N₆ + N₅`, with `N₆` the number of blocks through `T` and `N₅` the number
of unpaired points. -/
theorem eq_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (T : Finset (Option F)) (hT : T.card = 4) :
    Fintype.card F - 3 =
      2 * ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card +
        (univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card :=
  eq_3_1_of (three_le_sigma e he) (prop_3_4_1 e he hq (2 ^ (e + 1)) (Or.inr rfl))
    (fun c hc => (lem_3_3_2 e he hq c hc).2.1) T hT

open scoped Classical in
/-- Equation (3) as in the paper, counting members of `Λ_T`: `q - 3 = 2 N₆ + N₅`, where `N_k` is the
number of members up to scalars with exactly `k` zeros (so `(q - 1) N_k` nonzero vectors), and `N₆` is
the number of blocks through `T`. -/
theorem eq_3_1_members {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ)
    (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (T : Finset (Option F)) (hT : T.card = 4) :
    (Fintype.card F - 1) * (Fintype.card F - 3) =
        2 * (univ.filter fun c : Fin 6 → F => c ∈ vanishing (2 ^ (e + 1)) T ∧ c ≠ 0 ∧
            (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 6).card +
          (univ.filter fun c : Fin 6 → F => c ∈ vanishing (2 ^ (e + 1)) T ∧ c ≠ 0 ∧
            (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 5).card ∧
      (univ.filter fun c : Fin 6 → F => c ∈ vanishing (2 ^ (e + 1)) T ∧ c ≠ 0 ∧
          (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 6).card =
        (Fintype.card F - 1) * ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card :=
  eq_3_1_members_of (three_le_sigma e he) (prop_3_4_1 e he hq (2 ^ (e + 1)) (Or.inr rfl))
    (fun c hc => (lem_3_3_2 e he hq c hc).2.1) T hT

end Final

end NMDSFourDesigns.Formal
