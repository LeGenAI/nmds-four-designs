import CodingTheoryLib.research.NMDSFourDesigns.DefsUnique

/-!
# Lemma 5.1: the invariant subspaces of a monomial action of `PGL(2,q)`

Lemma 5.1 of `papers/nmds_four_designs/paper.tex`: if `ρ` is a monomial action of `PGL(2,q)` on
`F^{q+1}` that permutes the coordinates as `PGL(2,q)` permutes `PG(1,q)`, then after a rescaling of the
coordinates its invariant subspaces are the images under evaluation of the `GL(2,q)`-submodules of one
space `M_d`.

Proof outline.
* `lineMap g` is the action of `g ∈ GL(2,F)` on `PG(1,F)`; it is the Möbius map of `g`, so
  `g ↦ lineMap g` maps `GL(2,F)` onto `PGL2 F` (`piGL`, `piGL_surj`).
* A cocycle is a nowhere vanishing `c : GL(2,F) → PG(1,F) → F` with
  `c(g₁g₂, Q) = c(g₁, Q) c(g₂, g₁⁻¹Q)`. The coefficients `cocS` of `ρ` and the coefficients `cocB m` of the
  action `f ↦ det(g)^m (g f)` on `M_{2m}` are cocycles. A cocycle that is trivial at `∞` on the stabiliser
  of `∞` is a coboundary (`IsCocycle.coboundary`).
* On the stabiliser of `∞` the quotient `cocS / cocB m` is a character, trivial on scalars and (in
  characteristic `2`) on unipotents, so it is determined by its values on `diag(x, 1)`, which form a
  character `x ↦ x^k` of the cyclic group `F^×`; with `m ≡ -k` it is trivial.
-/

namespace NMDSFourDesigns.Formal

open Finset NMDSFourDesigns
open scoped Matrix

set_option linter.unusedSectionVars false

/-! The helpers live in `NMDSFourDesigns.Formal.Induced`. -/

namespace Induced

variable {F : Type*} [Field F] [DecidableEq F]

local notation "GL₂" => Matrix.GeneralLinearGroup (Fin 2) F

/-! ### Points of `PG(1,F)` from nonzero vectors -/

/-- The point of `PG(1,F)` spanned by a vector (`∞` for the vectors `(u, 0)`). -/
def normPt (w : Fin 2 → F) : Option F := if w 1 = 0 then none else some (w 0 / w 1)

/-- The scalar `λ(w)` with `w = λ(w) v_P`, `P = normPt w`. -/
def lam (w : Fin 2 → F) : F := if w 1 = 0 then w 0 else w 1

lemma lam_smul (c : F) (w : Fin 2 → F) : lam (c • w) = c * lam w := by
  by_cases hc : c = 0
  · subst hc; simp [lam]
  · by_cases h : w 1 = 0 <;> simp [lam, h, hc]

lemma normPt_smul {c : F} (hc : c ≠ 0) (w : Fin 2 → F) : normPt (c • w) = normPt w := by
  by_cases h : w 1 = 0 <;> simp [normPt, h, hc, mul_div_mul_left]

lemma lam_smul_homVec (w : Fin 2 → F) : lam w • homVec (normPt w) = w := by
  funext i
  by_cases h : w 1 = 0
  · fin_cases i <;> simp [lam, normPt, homVec, h]
  · fin_cases i <;> simp [lam, normPt, homVec, h, mul_div_cancel₀]

lemma lam_ne_zero {w : Fin 2 → F} (hw : w ≠ 0) : lam w ≠ 0 := by
  intro h
  apply hw
  have := lam_smul_homVec w
  rw [h, zero_smul] at this
  exact this.symm

lemma normPt_homVec (P : Option F) : normPt (homVec P) = P := by
  cases P <;> simp [normPt, homVec]

lemma lam_homVec (P : Option F) : lam (homVec P) = 1 := by
  cases P <;> simp [lam, homVec]

lemma homVec_ne_zero (P : Option F) : homVec P ≠ 0 := by
  intro h
  cases P with
  | none => have h0 := congrFun h 0; simp [homVec] at h0
  | some t => have h1 := congrFun h 1; simp [homVec] at h1

lemma mem_Md {d : ℕ} {f : (Fin 2 → F) → F} :
    f ∈ Md d ↔ f 0 = 0 ∧ ∀ (c : F) (v : Fin 2 → F), c ≠ 0 → f (c • v) = c ^ d * f v := Iff.rfl

lemma Md_apply {d : ℕ} {f : (Fin 2 → F) → F} (hf : f ∈ Md d) {w : Fin 2 → F} (hw : w ≠ 0) :
    f w = lam w ^ d * f (homVec (normPt w)) := by
  conv_lhs => rw [← lam_smul_homVec w]
  exact (mem_Md.mp hf).2 _ _ (lam_ne_zero hw)

lemma evalAt_apply (f : (Fin 2 → F) → F) (P : Option F) : evalAt f P = f (homVec P) := rfl

lemma mulVec_two (A : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F) :
    A *ᵥ v = ![A 0 0 * v 0 + A 0 1 * v 1, A 1 0 * v 0 + A 1 1 * v 1] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### The action of `GL(2,F)` on `PG(1,F)` -/

lemma GL_det_ne_zero (g : GL₂) : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

lemma coe_mkOfDetNeZero (A : Matrix (Fin 2) (Fin 2) F) (h : A.det ≠ 0) :
    ((Matrix.GeneralLinearGroup.mkOfDetNeZero A h : GL₂) : Matrix (Fin 2) (Fin 2) F) = A := rfl

lemma GL_mulVec_ne_zero (g : GL₂) {v : Fin 2 → F} (hv : v ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) F) *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun u => ((g⁻¹ : GL₂) : Matrix (Fin 2) (Fin 2) F) *ᵥ u) h
  simpa [Matrix.mulVec_mulVec] using this

/-- The action of `g ∈ GL(2,F)` on `PG(1,F)`. -/
def lineMap (g : GL₂) (P : Option F) : Option F :=
  normPt ((g : Matrix (Fin 2) (Fin 2) F) *ᵥ homVec P)

lemma lineMap_mul (g h : GL₂) (P : Option F) : lineMap (g * h) P = lineMap g (lineMap h P) := by
  unfold lineMap
  rw [Units.val_mul, ← Matrix.mulVec_mulVec]
  conv_lhs => rw [← lam_smul_homVec ((h : Matrix (Fin 2) (Fin 2) F) *ᵥ homVec P)]
  rw [Matrix.mulVec_smul, normPt_smul (lam_ne_zero (GL_mulVec_ne_zero h (homVec_ne_zero P)))]

lemma lineMap_one (P : Option F) : lineMap (1 : GL₂) P = P := by
  simp [lineMap, normPt_homVec]

lemma lineMap_inv_self (g : GL₂) (P : Option F) : lineMap g⁻¹ (lineMap g P) = P := by
  rw [← lineMap_mul, inv_mul_cancel, lineMap_one]

lemma lineMap_self_inv (g : GL₂) (P : Option F) : lineMap g (lineMap g⁻¹ P) = P := by
  rw [← lineMap_mul, mul_inv_cancel, lineMap_one]

lemma lineMap_inv_eq {g : GL₂} {P Q : Option F} (h : lineMap g P = Q) : lineMap g⁻¹ Q = P := by
  rw [← h, lineMap_inv_self]

/-- `g ↦ lineMap g` as a homomorphism to the permutations of `PG(1,F)`. -/
def permGL : GL₂ →* Equiv.Perm (Option F) where
  toFun g := ⟨lineMap g, lineMap g⁻¹, lineMap_inv_self g, lineMap_self_inv g⟩
  map_one' := by ext P; simp [lineMap_one]
  map_mul' g h := by ext P; simp [lineMap_mul]

lemma permGL_apply (g : GL₂) (P : Option F) : permGL g P = lineMap g P := rfl

lemma permGL_eq_moebius (g : GL₂) :
    ⇑(permGL g) = moebius F ((g : Matrix (Fin 2) (Fin 2) F) 0 0) ((g : Matrix (Fin 2) (Fin 2) F) 0 1)
      ((g : Matrix (Fin 2) (Fin 2) F) 1 0) ((g : Matrix (Fin 2) (Fin 2) F) 1 1) (RingEquiv.refl F) := by
  funext P
  cases P with
  | none => simp [permGL_apply, lineMap, mulVec_two, normPt, homVec, moebius]
  | some t => simp [permGL_apply, lineMap, mulVec_two, normPt, homVec, moebius]

lemma permGL_mem (g : GL₂) : permGL g ∈ PGL2 F := by
  refine Subgroup.subset_closure ⟨_, _, _, _, ?_, permGL_eq_moebius g⟩
  rw [← Matrix.det_fin_two]
  exact GL_det_ne_zero g

lemma PGL2_le_range : PGL2 F ≤ (permGL (F := F)).range := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro σ ⟨a, b, c, d, hdet, hσ⟩
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [Matrix.det_fin_two_of]),
    Equiv.ext fun P => ?_⟩
  rw [permGL_eq_moebius, hσ]
  simp

/-- The map `GL(2,F) → PGL2 F`. -/
def piGL : GL₂ →* PGL2 F := (permGL (F := F)).codRestrict (PGL2 F) permGL_mem

lemma piGL_symm_apply (g : GL₂) (P : Option F) :
    ((piGL g : PGL2 F) : Equiv.Perm (Option F)).symm P = lineMap g⁻¹ P := rfl

lemma piGL_apply (g : GL₂) (P : Option F) :
    ((piGL g : PGL2 F) : Equiv.Perm (Option F)) P = lineMap g P := rfl

lemma piGL_surj (σ : PGL2 F) : ∃ g : GL₂, piGL g = σ := by
  obtain ⟨g, hg⟩ := PGL2_le_range σ.2
  exact ⟨g, Subtype.ext hg⟩

/-! ### Some elements of `GL(2,F)` -/

/-- The scalar matrix `μ I`. -/
def scalGL (μ : Fˣ) : GL₂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(μ : F), 0; 0, μ] (by simp [Matrix.det_fin_two_of])

/-- The matrix `diag(x, 1)`. -/
def diagGL (x : Fˣ) : GL₂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(x : F), 0; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- The unipotent matrix `[[1, μ], [0, 1]]`. -/
def uniGL (μ : F) : GL₂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, μ; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- An element of `GL(2,F)` mapping `P` to `∞`. -/
def toInf : Option F → GL₂
  | none => 1
  | some t => Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -t] (by simp [Matrix.det_fin_two_of])

lemma lineMap_none_iff (g : GL₂) : lineMap g none = none ↔ (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
  simp [lineMap, mulVec_two, homVec, normPt]

lemma lineMap_scalGL (μ : Fˣ) (P : Option F) : lineMap (scalGL μ) P = P := by
  cases P with
  | none => simp [lineMap, scalGL, homVec, normPt]
  | some t => simp [lineMap, scalGL, homVec, normPt]

lemma lineMap_diagGL (x : Fˣ) : lineMap (diagGL x) none = none := by
  rw [lineMap_none_iff]; simp [diagGL]

lemma lineMap_uniGL (μ : F) : lineMap (uniGL μ) none = none := by
  rw [lineMap_none_iff]; simp [uniGL]

lemma lineMap_toInf (P : Option F) : lineMap (toInf P) P = none := by
  cases P with
  | none => exact lineMap_one none
  | some t => simp [toInf, lineMap, homVec, normPt]

lemma scalGL_inv (μ : Fˣ) : (scalGL μ)⁻¹ = scalGL μ⁻¹ := by
  refine inv_eq_of_mul_eq_one_right (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [scalGL, Matrix.mul_apply, Fin.sum_univ_two]

lemma diagGL_inv (x : Fˣ) : (diagGL x)⁻¹ = diagGL x⁻¹ := by
  refine inv_eq_of_mul_eq_one_right (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]

lemma diagGL_mul (x y : Fˣ) : diagGL (x * y) = diagGL x * diagGL y := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]

lemma uniGL_mul_self [CharP F 2] (μ : F) : uniGL μ * uniGL μ = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [uniGL, Matrix.mul_apply, Fin.sum_univ_two, CharTwo.add_self_eq_zero]

lemma stab_decomp (b : GL₂) (hb : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    ∃ (μ : F) (c x : Fˣ), b = uniGL μ * (scalGL c * diagGL x) := by
  have hdet : (b : Matrix (Fin 2) (Fin 2) F) 0 0 * (b : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
    have := GL_det_ne_zero b
    rwa [Matrix.det_fin_two, hb, mul_zero, sub_zero] at this
  have h00 := left_ne_zero_of_mul hdet
  have h11 := right_ne_zero_of_mul hdet
  refine ⟨(b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1, Units.mk0 _ h11,
    Units.mk0 _ (div_ne_zero h00 h11), Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [uniGL, scalGL, diagGL, Matrix.mul_apply, Fin.sum_univ_two, hb] <;> field_simp

/-! ### Cocycles -/

/-- A nowhere vanishing cocycle of `GL(2,F)` acting on `PG(1,F)`. -/
def IsCocycle (c : GL₂ → Option F → F) : Prop :=
  (∀ g Q, c g Q ≠ 0) ∧ ∀ g₁ g₂ Q, c (g₁ * g₂) Q = c g₁ Q * c g₂ (lineMap g₁⁻¹ Q)

lemma IsCocycle.one {c : GL₂ → Option F → F} (hc : IsCocycle c) (Q : Option F) : c 1 Q = 1 := by
  have h := hc.2 1 1 Q
  rw [one_mul, inv_one, lineMap_one] at h
  exact mul_left_cancel₀ (hc.1 1 Q) (h.symm.trans (mul_one _).symm)

lemma IsCocycle.mul_stab {c : GL₂ → Option F → F} (hc : IsCocycle c) {b₁ : GL₂}
    (hb₁ : lineMap b₁ none = none) (b₂ : GL₂) : c (b₁ * b₂) none = c b₁ none * c b₂ none := by
  rw [hc.2, lineMap_inv_eq hb₁]

lemma IsCocycle.div {S B : GL₂ → Option F → F} (hS : IsCocycle S) (hB : IsCocycle B) :
    IsCocycle (fun g Q => S g Q * (B g Q)⁻¹) := by
  refine ⟨fun g Q => mul_ne_zero (hS.1 g Q) (inv_ne_zero (hB.1 g Q)), fun g₁ g₂ Q => ?_⟩
  simp only
  rw [hS.2, hB.2, mul_inv]
  ring

/-- A cocycle that is trivial at `∞` on the stabiliser of `∞` is a coboundary. -/
lemma IsCocycle.coboundary {c : GL₂ → Option F → F} (hc : IsCocycle c)
    (htriv : ∀ b : GL₂, lineMap b none = none → c b none = 1) (g : GL₂) (Q : Option F) :
    c g Q * c (toInf Q) none = c (toInf (lineMap g⁻¹ Q)) none := by
  set P := lineMap g⁻¹ Q with hPdef
  have hPinv : lineMap (toInf P)⁻¹ none = P := lineMap_inv_eq (lineMap_toInf P)
  have hQinv : lineMap (toInf Q)⁻¹ none = Q := lineMap_inv_eq (lineMap_toInf Q)
  have hb : lineMap (toInf Q * g * (toInf P)⁻¹) none = none := by
    rw [lineMap_mul, lineMap_mul, hPinv, hPdef, lineMap_self_inv, lineMap_toInf]
  have h1 := htriv _ hb
  rw [mul_assoc, hc.2, hc.2, hQinv, ← hPdef] at h1
  have h2 := hc.2 (toInf P) (toInf P)⁻¹ none
  rw [mul_inv_cancel, hc.one, hPinv] at h2
  calc c g Q * c (toInf Q) none
      = c g Q * c (toInf Q) none * (c (toInf P) none * c (toInf P)⁻¹ P) := by rw [← h2, mul_one]
    _ = c (toInf P) none * (c (toInf Q) none * (c g Q * c (toInf P)⁻¹ P)) := by ring
    _ = c (toInf P) none := by rw [h1, mul_one]

/-! ### The cocycle of `ρ` -/

variable (ρ : PGL2 F →* ((Option F → F) ≃ₗ[F] (Option F → F)))

/-- The coefficients of `ρ`, pulled back to `GL(2,F)`. -/
def cocS (g : GL₂) (Q : Option F) : F := ρ (piGL g) (Pi.single (lineMap g⁻¹ Q) 1) Q

variable {ρ}

lemma cocS_apply (hρ : IsMonomialAction ρ) (g : GL₂) (x : Option F → F) (Q : Option F) :
    ρ (piGL g) x Q = cocS ρ g Q * x (lineMap g⁻¹ Q) := by
  obtain ⟨s, hs⟩ := hρ (piGL g)
  have key : ∀ (y : Option F → F) (P : Option F), ρ (piGL g) y P = s P * y (lineMap g⁻¹ P) := hs
  rw [cocS, key, key]
  simp

lemma isCocycle_cocS (hρ : IsMonomialAction ρ) : IsCocycle (cocS ρ) := by
  refine ⟨fun g Q => ?_, fun g₁ g₂ Q => ?_⟩
  · obtain ⟨s, hs⟩ := hρ (piGL g)
    have key : ∀ (y : Option F → F) (P : Option F), ρ (piGL g) y P = s P * y (lineMap g⁻¹ P) := hs
    rw [cocS, key]
    simp
  · have h := cocS_apply hρ (g₁ * g₂) (Pi.single (lineMap (g₁ * g₂)⁻¹ Q) 1) Q
    rw [map_mul piGL, map_mul ρ, LinearEquiv.mul_apply, cocS_apply hρ g₁, cocS_apply hρ g₂,
      ← lineMap_mul, ← mul_inv_rev] at h
    simpa [mul_assoc] using h.symm

lemma cocS_scal (μ : Fˣ) (Q : Option F) : cocS ρ (scalGL μ) Q = 1 := by
  have h1 : piGL (scalGL μ) = 1 := Subtype.ext (Equiv.ext fun P => lineMap_scalGL μ P)
  have h2 : lineMap (scalGL μ)⁻¹ Q = Q := lineMap_inv_eq (lineMap_scalGL μ Q)
  simp [cocS, h1, h2]

/-- The character `x ↦ cocS(diag(x, 1), ∞)` of `F^×`. -/
def psi (hρ : IsMonomialAction ρ) : Fˣ →* Fˣ :=
  MonoidHom.mk' (fun x => Units.mk0 (cocS ρ (diagGL x) none) ((isCocycle_cocS hρ).1 _ _))
    (fun x y => by
      ext
      simp [diagGL_mul, (isCocycle_cocS hρ).mul_stab (lineMap_diagGL x)])

/-! ### The cocycle of the action on `M_{2m}` -/

/-- The coefficients `det(g)^m λ(g⁻¹ v_Q)^{2m}` of the action `f ↦ det(g)^m (g f)` on `M_{2m}`. -/
def cocB (m : ℕ) (g : GL₂) (Q : Option F) : F :=
  (g : Matrix (Fin 2) (Fin 2) F).det ^ m *
    lam (((g⁻¹ : GL₂) : Matrix (Fin 2) (Fin 2) F) *ᵥ homVec Q) ^ (2 * m)

lemma isCocycle_cocB (m : ℕ) : IsCocycle (cocB (F := F) m) := by
  refine ⟨fun g Q => ?_, fun g₁ g₂ Q => ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (GL_det_ne_zero g))
      (pow_ne_zero _ (lam_ne_zero (GL_mulVec_ne_zero _ (homVec_ne_zero Q))))
  · simp only [cocB]
    rw [mul_inv_rev]
    simp only [Units.val_mul, Matrix.det_mul]
    rw [← Matrix.mulVec_mulVec]
    conv_lhs => rw [← lam_smul_homVec (((g₁⁻¹ : GL₂) : Matrix (Fin 2) (Fin 2) F) *ᵥ homVec Q)]
    rw [Matrix.mulVec_smul, lam_smul]
    simp only [lineMap]
    ring

lemma cocB_scal (m : ℕ) (μ : Fˣ) (Q : Option F) : cocB m (scalGL μ) Q = 1 := by
  have hv : ((scalGL μ⁻¹ : GL₂) : Matrix (Fin 2) (Fin 2) F) *ᵥ homVec Q = (μ⁻¹ : F) • homVec Q := by
    rw [mulVec_two]
    funext i
    cases Q <;> fin_cases i <;> simp [scalGL, homVec]
  rw [cocB, scalGL_inv, hv, lam_smul, lam_homVec]
  have hμ : (μ : F) ≠ 0 := μ.ne_zero
  simp only [scalGL, coe_mkOfDetNeZero, Matrix.det_fin_two_of, mul_zero, sub_zero, mul_one, pow_mul]
  rw [← mul_pow, show (μ : F) * μ * (μ : F)⁻¹ ^ 2 = 1 by field_simp, one_pow]

lemma cocB_diag (m : ℕ) (x : Fˣ) :
    cocB m (diagGL x) none = (x : F) ^ m * ((x : F)⁻¹) ^ (2 * m) := by
  rw [cocB, diagGL_inv]
  simp [diagGL, Matrix.det_fin_two_of, homVec, lam]

/-- The quotient `cocS / cocB m`. -/
def cocD (ρ : PGL2 F →* ((Option F → F) ≃ₗ[F] (Option F → F))) (m : ℕ) (g : GL₂) (Q : Option F) : F :=
  cocS ρ g Q * (cocB m g Q)⁻¹

lemma isCocycle_cocD (hρ : IsMonomialAction ρ) (m : ℕ) : IsCocycle (cocD ρ m) :=
  (isCocycle_cocS hρ).div (isCocycle_cocB m)

lemma char_two_eq_one [CharP F 2] {y : F} (h : y * y = 1) : y = 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have : (y - 1) * (y - 1) = 0 := by linear_combination h - (y - 1) * h2
  exact sub_eq_zero.mp (mul_self_eq_zero.mp this)

lemma exists_m [Fintype F] (k : ℤ) : ∃ m : ℕ, ∀ x : Fˣ, x ^ k * x ^ (m : ℤ) = 1 := by
  set n : ℤ := (Fintype.card Fˣ : ℤ) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
  refine ⟨((-k) % n).toNat, fun x => ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn0), ← zpow_add]
  have : k + (-k) % n = n * (-((-k) / n)) := by rw [Int.emod_def]; ring
  rw [this, zpow_mul, hn, zpow_natCast, pow_card_eq_one, one_zpow]

lemma cocD_stab [CharP F 2] (hρ : IsMonomialAction ρ) {k : ℤ} (hk : ∀ x, psi hρ x = x ^ k) {m : ℕ}
    (hm : ∀ x : Fˣ, x ^ k * x ^ (m : ℤ) = 1) (b : GL₂) (hb : lineMap b none = none) :
    cocD ρ m b none = 1 := by
  have hD := isCocycle_cocD hρ m
  obtain ⟨μ, c, x, rfl⟩ := stab_decomp b ((lineMap_none_iff b).mp hb)
  rw [hD.mul_stab (lineMap_uniGL μ), hD.mul_stab (lineMap_scalGL c none)]
  have h1 : cocD ρ m (uniGL μ) none = 1 := by
    apply char_two_eq_one
    rw [← hD.mul_stab (lineMap_uniGL μ), uniGL_mul_self, hD.one]
  have h2 : cocD ρ m (scalGL c) none = 1 := by
    simp [cocD, cocS_scal, cocB_scal]
  have h3 : cocD ρ m (diagGL x) none = 1 := by
    have hx : (x : F) ≠ 0 := x.ne_zero
    have hS : cocS ρ (diagGL x) none = (x : F) ^ k := by
      have := congrArg Units.val (hk x)
      rw [Units.val_zpow_eq_zpow_val] at this
      exact this
    have hm' : (x : F) ^ k * (x : F) ^ m = 1 := by
      have := congrArg Units.val (hm x)
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_natCast] at this
      exact this
    rw [cocD, hS, cocB_diag, inv_pow, mul_inv, inv_inv, two_mul, pow_add,
      inv_mul_cancel_left₀ (pow_ne_zero _ hx), hm']
  rw [h1, h2, h3, mul_one, mul_one]

/-! ### Evaluation and `M_d` -/

lemma glAct_mem {d : ℕ} {f : (Fin 2 → F) → F} (hf : f ∈ Md d) (g : GL₂) : glAct g f ∈ Md d := by
  refine mem_Md.mpr ⟨?_, fun c v hc => ?_⟩
  · simp [glAct, (mem_Md.mp hf).1]
  · simp only [glAct]
    rw [Matrix.mulVec_smul]
    exact (mem_Md.mp hf).2 _ _ hc

lemma evalAt_glAct {d : ℕ} {f : (Fin 2 → F) → F} (hf : f ∈ Md d) (g : GL₂) (Q : Option F) :
    evalAt (glAct g f) Q =
      lam (((g⁻¹ : GL₂) : Matrix (Fin 2) (Fin 2) F) *ᵥ homVec Q) ^ d * evalAt f (lineMap g⁻¹ Q) :=
  Md_apply hf (GL_mulVec_ne_zero _ (homVec_ne_zero Q))

lemma evalAt_surj (d : ℕ) (x : Option F → F) : ∃ f ∈ Md d, evalAt f = x := by
  classical
  refine ⟨fun w => if w = 0 then 0 else lam w ^ d * x (normPt w), mem_Md.mpr ⟨by simp, fun c v hc => ?_⟩, ?_⟩
  · by_cases hv : v = 0
    · simp [hv]
    · have hcv : c • v ≠ 0 := smul_ne_zero hc hv
      simp only [hcv, hv, if_false, lam_smul, normPt_smul hc, mul_pow]
      ring
  · funext P
    simp [evalAt_apply, homVec_ne_zero, lam_homVec, normPt_homVec]

lemma rescale_apply (r : Option F → Fˣ) (x : Option F → F) (P : Option F) :
    rescale r x P = (r P : F) * x P := rfl

lemma rescale_injective (r : Option F → Fˣ) : Function.Injective (rescale r) := by
  intro x y h
  funext P
  exact mul_left_cancel₀ (r P).ne_zero (congrFun h P)

lemma aux_cancel {a b c B : F} (hB : B ≠ 0) : a * (b * c) = B * (b * B⁻¹ * a * c) := by
  rw [show B * (b * B⁻¹ * a * c) = (B * B⁻¹) * (a * (b * c)) by ring, mul_inv_cancel₀ hB, one_mul]

lemma rescale_rho (hρ : IsMonomialAction ρ) (m : ℕ) (r : Option F → Fˣ)
    (hr : ∀ g Q, cocD ρ m g Q * r Q = r (lineMap g⁻¹ Q)) {f : (Fin 2 → F) → F} (hf : f ∈ Md (2 * m))
    {x : Option F → F} (hfx : evalAt f = rescale r x) (g : GL₂) :
    rescale r (ρ (piGL g) x) = ((g : Matrix (Fin 2) (Fin 2) F).det ^ m) • evalAt (glAct g f) := by
  funext Q
  have h1 := hr g Q
  have hB := (isCocycle_cocB (F := F) m).1 g Q
  have hfxQ := congrFun hfx (lineMap g⁻¹ Q)
  rw [rescale_apply] at hfxQ
  rw [rescale_apply, cocS_apply hρ, Pi.smul_apply, smul_eq_mul, evalAt_glAct hf, hfxQ, ← h1]
  simp only [cocD, cocB] at hB ⊢
  rw [← mul_assoc ((g : Matrix (Fin 2) (Fin 2) F).det ^ m)]
  exact aux_cancel hB

end Induced

open Induced

set_option linter.unusedVariables false in
/-- **Lemma 5.1.** For a monomial action `ρ` of `PGL(2,q)` on `F^{q+1}` there are `d` and a rescaling `r` of
the coordinates such that the `ρ`-invariant subspaces `V` are exactly the subspaces whose rescaling is the
evaluation of a `GL(2,q)`-submodule of `M_d`. (The hypotheses `5 ≤ h` and `|F| = 2^h` are not needed.) -/
theorem lem_5_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (ρ : PGL2 F →* ((Option F → F) ≃ₗ[F] (Option F → F)))
    (hρ : IsMonomialAction ρ) :
    ∃ (d : ℕ) (r : Option F → Fˣ), ∀ V : Submodule F (Option F → F),
      (∀ g : PGL2 F, ∀ x ∈ V, ρ g x ∈ V) ↔
        ∃ W : Submodule F ((Fin 2 → F) → F), IsGLSubmodule d W ∧ V.map (rescale r) = W.map evalAt := by
  obtain ⟨k, hk⟩ := (psi hρ).map_cyclic
  obtain ⟨m, hm⟩ := exists_m (F := F) k
  have hD := isCocycle_cocD hρ m
  let r : Option F → Fˣ := fun P => Units.mk0 (cocD ρ m (toInf P) none) (hD.1 _ _)
  have hr : ∀ g Q, cocD ρ m g Q * r Q = r (lineMap g⁻¹ Q) :=
    fun g Q => hD.coboundary (cocD_stab hρ hk hm) g Q
  refine ⟨2 * m, r, fun V => ⟨fun hV => ?_, ?_⟩⟩
  · refine ⟨(V.map (rescale r)).comap evalAt ⊓ Md (2 * m), ⟨inf_le_right, ?_⟩, ?_⟩
    · rintro g f ⟨hfU, hfM⟩
      refine ⟨?_, glAct_mem hfM g⟩
      obtain ⟨x, hxV, hx⟩ := Submodule.mem_map.mp hfU
      have hkey := rescale_rho hρ m r hr hfM hx.symm g
      refine Submodule.mem_map.mpr ⟨(((g : Matrix (Fin 2) (Fin 2) F).det ^ m)⁻¹) • ρ (piGL g) x,
        V.smul_mem _ (hV _ x hxV), ?_⟩
      rw [map_smul, hkey, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (GL_det_ne_zero g)), one_smul]
    · apply le_antisymm
      · intro y hy
        obtain ⟨f, hfM, rfl⟩ := evalAt_surj (2 * m) y
        exact Submodule.mem_map.mpr ⟨f, ⟨hy, hfM⟩, rfl⟩
      · rw [Submodule.map_le_iff_le_comap]
        exact inf_le_left
  · rintro ⟨W, ⟨hWM, hWg⟩, hVW⟩ σ x hx
    obtain ⟨g, rfl⟩ := piGL_surj σ
    have h1 : rescale r x ∈ W.map evalAt := hVW ▸ Submodule.mem_map_of_mem hx
    obtain ⟨f, hfW, hf⟩ := Submodule.mem_map.mp h1
    have hkey := rescale_rho hρ m r hr (hWM hfW) hf g
    have h2 : rescale r (ρ (piGL g) x) ∈ V.map (rescale r) := by
      rw [hVW, hkey]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hWg g f hfW))
    obtain ⟨v, hv, hveq⟩ := Submodule.mem_map.mp h2
    rwa [rescale_injective r hveq] at hv

end NMDSFourDesigns.Formal
