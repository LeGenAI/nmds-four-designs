import Mathlib

/-!
# Incidence residuals of simple block families

Definitions only. Blocks are a finite set of finite subsets, so repeated
supports are discarded. These definitions impose no code or design hypothesis.
The independent comparator challenge imports this module, not its proofs.
-/

namespace core

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of distinct blocks containing `T`. For code applications the block
family must be the entire weight shell, rather than a selected subfamily. -/
def blockIncidence (blocks : Finset (Finset α)) (T : Finset α) : ℕ :=
  (blocks.filter fun B => T ⊆ B).card

/-- Every block has size `w`. Empty families are allowed in the general
identities; the research existence goal separately requires nontriviality. -/
def BlocksUniform (blocks : Finset (Finset α)) (w : ℕ) : Prop :=
  ∀ B ∈ blocks, B.card = w

/-- Literal simple `t-(|α|,w,λ)` incidence, including the parameter bounds.
No design conclusion is stored in any code certificate. -/
def BlockDesign (blocks : Finset (Finset α)) (t w lam : ℕ) : Prop :=
  t ≤ w ∧ w ≤ Fintype.card α ∧ BlocksUniform blocks w ∧
    ∀ T : Finset α, T.card = t → blockIncidence blocks T = lam

/-- Average number of blocks through a `t`-subset, defined by actual
incidences. If `t ≤ |α|`, the denominator is positive. Uniformity identifies
this with `|blocks| * choose(w,t) / choose(|α|,t)`. -/
noncomputable def blockIncidenceMean (blocks : Finset (Finset α)) (t : ℕ) : ℝ :=
  (∑ T ∈ (univ : Finset α).powersetCard t, (blockIncidence blocks T : ℝ)) /
    ((univ : Finset α).powersetCard t).card

/-- Centered incidence on level `t`, extended by zero off that level. For a
`(t-1)`-design this is the degree-`t` harmonic obstruction. -/
noncomputable def blockIncidenceResidual (blocks : Finset (Finset α))
    (t : ℕ) (T : Finset α) : ℝ :=
  if T.card = t then (blockIncidence blocks T : ℝ) - blockIncidenceMean blocks t
  else 0

/-- Squared norm of the centered incidences. This is a diagnostic for one
whole block family, not an assumption that its incidences are uniform. -/
noncomputable def blockDesignEnergy (blocks : Finset (Finset α)) (t : ℕ) : ℝ :=
  ∑ T ∈ (univ : Finset α).powersetCard t,
    ((blockIncidence blocks T : ℝ) - blockIncidenceMean blocks t) ^ 2

/-- Standard extension of a function on `t`-subsets to arbitrary blocks. -/
noncomputable def blockHarmonicExtension (t : ℕ)
    (f : Finset α → ℝ) (B : Finset α) : ℝ :=
  ∑ T ∈ B.powersetCard t, f T

end core
