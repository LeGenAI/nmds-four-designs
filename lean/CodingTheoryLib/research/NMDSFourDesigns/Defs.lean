import CodingTheoryLib.core.theory.DesignEnergyDefs

/-!
# NMDS codes holding 4-designs: definitions

Definitions only, shared by the Comparator challenge and the proofs for the manuscript
`papers/nmds_four_designs/paper.tex`. The dependency DAG is in
`papers/nmds_four_designs/verification/dag.json`.

Points of `PG(1,F)` are `Option F`, with `none` the point `∞`. A form of degree `d` is a polynomial of
degree at most `d`; its value at `∞` is its coefficient of `t^d` and its multiplicity at `∞` is
`d - natDegree`. Designs are `core.BlockDesign` (simple designs given by their block sets).
-/

namespace NMDSFourDesigns

open Finset Polynomial
open scoped Pointwise

section Codes

variable {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- Support of a word. -/
def supp (x : ι → F) : Finset ι := univ.filter fun i => x i ≠ 0

/-- The dual code for the standard dot product. -/
def dualCode (C : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {y | ∀ x ∈ C, ∑ i, x i * y i = 0}
  add_mem' := by
    intro y z hy hz x hx
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hy x hx, hz x hx, add_zero]
  zero_mem' := by
    intro x _
    simp
  smul_mem' := by
    intro a y hy x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ i, x i * (a * y i) = a * ∑ i, x i * y i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hy x hx, mul_zero]

/-- The weight shell `B_w(C)`: the supports of the codewords of weight `w` (Def. 2.2). -/
noncomputable def weightShell (C : Submodule F (ι → F)) (w : ℕ) : Finset (Finset ι) := by
  classical exact univ.filter fun S => S.card = w ∧ ∃ x ∈ C, supp x = S

/-- `d` is the minimum distance of `C`: some nonzero codeword has weight `d` and none has less. -/
def IsMinDist (C : Submodule F (ι → F)) (d : ℕ) : Prop :=
  (∃ x ∈ C, x ≠ 0 ∧ (supp x).card = d) ∧ ∀ x ∈ C, x ≠ 0 → d ≤ (supp x).card

/-- Almost MDS (Def. 2.3(1)): `d = n - k`. -/
def AlmostMDS (C : Submodule F (ι → F)) : Prop :=
  IsMinDist C (Fintype.card ι - Module.finrank F C)

/-- Near-MDS (Def. 2.3(2)): the code and its dual are almost MDS. -/
def NearMDS (C : Submodule F (ι → F)) : Prop :=
  AlmostMDS C ∧ AlmostMDS (dualCode C)

/-- The semilinear map `x ↦ (scal k * φ (x (π⁻¹ k)))_k` (Def. 2.4(1)); it is monomial when `φ = id`. -/
def semilinearMap (π : ι ≃ κ) (scal : κ → Fˣ) (φ : F ≃+* F) (x : ι → F) : κ → F :=
  fun k => (scal k : F) * φ (x (π.symm k))

/-- Semilinear equivalence of codes (Def. 2.4(2)). -/
def SemilinearlyEquivalent [Fintype κ] (C : Submodule F (ι → F)) (C' : Submodule F (κ → F)) : Prop :=
  ∃ (π : ι ≃ κ) (scal : κ → Fˣ) (φ : F ≃+* F), semilinearMap π scal φ '' (C : Set (ι → F)) = C'

/-- Monomial equivalence of codes (Def. 2.4(2)). -/
def MonomiallyEquivalent [Fintype κ] (C : Submodule F (ι → F)) (C' : Submodule F (κ → F)) : Prop :=
  ∃ (π : ι ≃ κ) (scal : κ → Fˣ), semilinearMap π scal (RingEquiv.refl F) '' (C : Set (ι → F)) = C'

end Codes

section Designs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The automorphism group of a block set (Def. 2.1(3)): the stabiliser of the set of blocks under the
induced action of `Sym(α)`. -/
def autGroup (blocks : Finset (Finset α)) : Subgroup (Equiv.Perm α) :=
  MulAction.stabilizer (Equiv.Perm α) blocks

/-- A block set with blocks of size `k` is complete if it consists of all `k`-subsets (Def. 2.1(2)). -/
def IsComplete (blocks : Finset (Finset α)) (k : ℕ) : Prop :=
  blocks = univ.powersetCard k

end Designs

section Groups

variable (F : Type*) [Field F] [DecidableEq F]

/-- The map `t ↦ (a φ(t) + b) / (c φ(t) + d)` of `PG(1,F)`, with the usual conventions at `∞`. -/
def moebius (a b c d : F) (φ : F ≃+* F) : Option F → Option F
  | some t => if c * φ t + d = 0 then none else some ((a * φ t + b) / (c * φ t + d))
  | none => if c = 0 then none else some (a / c)

/-- `PGL(2,F)` as a permutation group of `PG(1,F)`. -/
def PGL2 : Subgroup (Equiv.Perm (Option F)) :=
  Subgroup.closure
    {π | ∃ a b c d : F, a * d - b * c ≠ 0 ∧ ⇑π = moebius F a b c d (RingEquiv.refl F)}

/-- `PΓL(2,F)` as a permutation group of `PG(1,F)`. -/
def PGammaL : Subgroup (Equiv.Perm (Option F)) :=
  Subgroup.closure
    {π | ∃ (a b c d : F) (φ : F ≃+* F), a * d - b * c ≠ 0 ∧ ⇑π = moebius F a b c d φ}

/-- The cited group theory behind Lemma 4.2, as one hypothesis: every overgroup of `PGL(2,F)` in the
symmetric group of `PG(1,F)` lies in `PΓL(2,F)` or contains the alternating group. For `|F| = 2^h` with
`h ≥ 5` odd it follows from Burnside's theorem, Mihăilescu's theorem, the list of 2-transitive groups
(which rests on the classification of finite simple groups) and `Aut(PSL(2,q)) = PΓL(2,q)`. -/
def OvergroupProperty [Fintype F] : Prop :=
  ∀ G : Subgroup (Equiv.Perm (Option F)),
    PGL2 F ≤ G → G ≤ PGammaL F ∨ alternatingGroup (Option F) ≤ G

end Groups

section Forms

variable {F : Type*} [Field F] [DecidableEq F]

/-- Value of a form of degree `d` at a point of `PG(1,F)`; at `∞` it is the coefficient of `t^d`
(Def. 2.6(1)). -/
def formEval (d : ℕ) (f : F[X]) : Option F → F
  | some t => f.eval t
  | none => f.coeff d

/-- Multiplicity of a point as a zero of a form of degree `d`; at `∞` it is `d - deg f` (Def. 2.6(2)). -/
noncomputable def mult (d : ℕ) (f : F[X]) : Option F → ℕ
  | some t => f.rootMultiplicity t
  | none => d - f.natDegree

variable [Fintype F]

/-- The zeros of a form counted with multiplicities capped at two: `∑_t min(m_t, 2)`. -/
noncomputable def cappedZeros (d : ℕ) (f : F[X]) : ℕ :=
  ∑ x : Option F, min (mult d f x) 2

/-- The zero set of a form of degree `d` in `PG(1,F)`. -/
def zeroSet (d : ℕ) (f : F[X]) : Finset (Option F) :=
  univ.filter fun x => formEval d f x = 0

end Forms

section W

variable {F : Type*} [Field F] [DecidableEq F]

/-- Exponents of `W_τ = span{1, t, t², t^τ, t^(τ+1), t^(τ+2)}`; coefficients are
`(a₀, a₁, a₂, b₀, b₁, b₂)`. -/
def wExp (τ : ℕ) : Fin 6 → ℕ := ![0, 1, 2, τ, τ + 1, τ + 2]

/-- The member `A + t^τ B` of `W_τ` with coefficient vector `c` (Def. 2.7(1)); a form of degree `τ + 2`. -/
noncomputable def wForm (τ : ℕ) (c : Fin 6 → F) : F[X] :=
  ∑ i, C (c i) * X ^ wExp τ i

/-- `A = a₀ + a₁ t + a₂ t²`. -/
noncomputable def partA (c : Fin 6 → F) : F[X] := C (c 0) + C (c 1) * X + C (c 2) * X ^ 2

/-- `B = b₀ + b₁ t + b₂ t²`. -/
noncomputable def partB (c : Fin 6 → F) : F[X] := C (c 3) + C (c 4) * X + C (c 5) * X ^ 2

/-- `A` and `B` are coprime as binary quadratic forms: coprime polynomials that do not both vanish
at `∞`. -/
def FormsCoprime (c : Fin 6 → F) : Prop :=
  IsCoprime (partA c) (partB c) ∧ (c 2 ≠ 0 ∨ c 5 ≠ 0)

/-- Exponents of `Ŵ_τ = span{1, t, t^τ, t^(τ+1)}` (Def. 2.7(3)). -/
def hatExp (τ : ℕ) : Fin 4 → ℕ := ![0, 1, τ, τ + 1]

/-- The member `α + t^τ β` of `Ŵ_τ`; a form of degree `τ + 1`. -/
noncomputable def hatForm (τ : ℕ) (c : Fin 4 → F) : F[X] :=
  ∑ i, C (c i) * X ^ hatExp τ i

/-- The column of the evaluation code of `W_τ` at a point: the monomials at a finite point, and the
coefficient `b₂` at `∞`. -/
def column (τ : ℕ) : Option F → Fin 6 → F
  | some t => fun i => t ^ wExp τ i
  | none => Pi.single 5 1

variable [Fintype F]

/-- The evaluation code `C_τ ⊆ F^{PG(1,F)}` of `W_τ` (Def. 2.7(2)): the row space of the columns. -/
def evalCode (τ : ℕ) : Submodule F (Option F → F) :=
  Submodule.span F (Set.range fun i : Fin 6 => fun x : Option F => column τ x i)

/-- The members of `W_τ` vanishing on a set of points, as coefficient vectors. -/
def vanishing (τ : ℕ) (T : Finset (Option F)) : Submodule F (Fin 6 → F) where
  carrier := {c | ∀ x ∈ T, ∑ i, c i * column τ x i = 0}
  add_mem' := by
    intro c c' hc hc' x hx
    simp only [Pi.add_apply, add_mul, sum_add_distrib, hc x hx, hc' x hx, add_zero]
  zero_mem' := by
    intro x _
    simp
  smul_mem' := by
    intro a c hc x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ i, a * c i * column τ x i = a * ∑ i, c i * column τ x i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hc x hx, mul_zero]

/-- A set of points is dependent for `W_τ` if its columns are linearly dependent. -/
def Dependent (τ : ℕ) (S : Finset (Option F)) : Prop :=
  ¬ LinearIndependent F fun x : S => column τ (x : Option F)

/-- `D_τ`: the dependent `6`-sets of the evaluation code of `W_τ` (Section 4). -/
noncomputable def dependentSixSets (τ : ℕ) : Finset (Finset (Option F)) := by
  classical exact univ.filter fun S => S.card = 6 ∧ Dependent τ S

end W

section Curves

variable {F : Type*} [Field F] [DecidableEq F]

/-- The sextic of `P = A + t^σ B` (Lemma 3.1). The curve `C₁ : zB(w) + A(w) = 0` is the graph of
`R = A/B`, so the points of `C₁ ∩ C₂`, where `C₂ : w² B^σ(z) + A^σ(z) = 0`, are the points `(w, R(w))`
with `w` a zero of `w² B^σ(A,B) + A^σ(A,B)`, a form of degree `6` in `w`. Here
`Q^σ(Y₁,Y₂) = q₀^σ Y₂² + q₁^σ Y₁Y₂ + q₂^σ Y₁²` for `Q = q₀ + q₁ z + q₂ z²`. -/
noncomputable def sextic (σ : ℕ) (c : Fin 6 → F) : F[X] :=
  X ^ 2 * (C (c 3 ^ σ) * partB c ^ 2 + C (c 4 ^ σ) * partA c * partB c + C (c 5 ^ σ) * partA c ^ 2) +
    (C (c 0 ^ σ) * partB c ^ 2 + C (c 1 ^ σ) * partA c * partB c + C (c 2 ^ σ) * partA c ^ 2)

/-- `R(x) = A(x)/B(x)` as a point of `PG(1,F)`, with value `∞` where `B` vanishes. -/
noncomputable def ratR (c : Fin 6 → F) (x : Option F) : Option F :=
  if formEval 2 (partB c) x = 0 then none else some (formEval 2 (partA c) x / formEval 2 (partB c) x)

/-- The involution `Φ(w, z) = (z^s, w^σ)` of Lemma 3.1(3), read on the first coordinate of a point
`(w, R(w))` of `C₁`: `w ↦ R(w)^s`. -/
noncomputable def partner (s : ℕ) (c : Fin 6 → F) (x : Option F) : Option F :=
  (ratR c x).map (· ^ s)

end Curves

section Cyclic

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The cyclic code of length `n` over `F` with zeros `β^j`, `j ∈ J`. -/
def cyclicCode (n : ℕ) (β : K) (J : Finset ℕ) : Submodule F (Fin n → F) where
  carrier := {c | ∀ j ∈ J, ∑ i : Fin n, algebraMap F K (c i) * β ^ ((i : ℕ) * j) = 0}
  add_mem' := by
    intro c c' hc hc' j hj
    simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib, hc j hj, hc' j hj,
      add_zero]
  zero_mem' := by
    intro j _
    simp
  smul_mem' := by
    intro a c hc j hj
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    calc ∑ i : Fin n, algebraMap F K a * algebraMap F K (c i) * β ^ ((i : ℕ) * j) =
        algebraMap F K a * ∑ i : Fin n, algebraMap F K (c i) * β ^ ((i : ℕ) * j) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hc j hj, mul_zero]

end Cyclic

section Schur

/-- The complete homogeneous symmetric polynomial `h_m` in `n` variables, for `m ∈ ℤ`, with
`h_m = 0` for `m < 0` (Mathlib's `MvPolynomial.hsymm`). -/
noncomputable def hInt (n : ℕ) (R : Type*) [CommRing R] (m : ℤ) : MvPolynomial (Fin n) R :=
  if m < 0 then 0 else MvPolynomial.hsymm (Fin n) R m.toNat

/-- The Schur polynomial `s_λ` in `n` variables, `λ = (λ₀ ≥ … ≥ λ_{n-1})`, by the Jacobi–Trudi
formula `s_λ = det[h_{λ_i - i + j}]` [Mac95, I (3.4)]. -/
noncomputable def schur (n : ℕ) (R : Type*) [CommRing R] (lam : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  Matrix.det (Matrix.of fun i j : Fin n => hInt n R ((lam i : ℤ) - (i : ℕ) + (j : ℕ)))

end Schur

section Substitution

variable {F : Type*} [Field F]

/-- Linear substitution in a form of degree `d`: `f ↦ ∑ᵢ fᵢ (aX + b)^i (cX + d')^(d-i)`, that is
`(ct + d')^d · f((at + b)/(ct + d'))` (Lemma 2.8(2)). -/
noncomputable def substForm (d : ℕ) (a b c d' : F) (f : F[X]) : F[X] :=
  ∑ i ∈ range (d + 1), C (f.coeff i) * (C a * X + C b) ^ i * (C c * X + C d') ^ (d - i)

end Substitution

end NMDSFourDesigns
