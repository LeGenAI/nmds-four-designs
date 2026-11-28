import CodingTheoryLib.research.NMDSFourDesigns.Defs

/-!
# Definitions for Section 5 (uniqueness)

Definitions only, shared by the Comparator challenge and the proofs of Section 5 of
`papers/nmds_four_designs/paper.tex`.

* `homVec P` is the vector `v_P`: `v_∞ = (1, 0)` and `v_t = (t, 1)`.
* `Md d` is the space `M_d` of maps `f` on `F² ∖ {0}` with `f(cv) = c^d f(v)` for `c ≠ 0`, written as maps on
  `F²` that vanish at `0`.
* `glAct g f` is the action `(g f)(v) = f(g⁻¹ v)` of `GL(2,F)`; `IsGLSubmodule d W` says that `W` is a
  `GL(2,F)`-submodule of `M_d`.
* `evalAt` is evaluation at the vectors `v_P`, which identifies `M_d` with `F^{q+1}`.
* `monoMd d a` is the element `m_a` of `M_d`: `m_a(v_t) = t^a` (with `0^0 = 1`) and `m_a(v_∞) = 1` if `a = d`,
  `0` otherwise.
* `DigitLE b a` is `b ⪯ a`: every binary digit of `b` is at most the corresponding digit of `a`.
* `expSet j` is `T_j = {0, 1, 2, 2^j, 2^j + 1, 2^j + 2}`.
* `IsMonomialAction ρ` says that `ρ(g)` is a monomial map that permutes the coordinates as `g` permutes
  `PG(1,F)`; `rescale r` multiplies the coordinate at `P` by `r P`.
-/

namespace NMDSFourDesigns

open Finset

section Unique

variable {F : Type*} [Field F] [DecidableEq F]

/-- The vector `v_P`: `v_∞ = (1, 0)` and `v_t = (t, 1)`. -/
def homVec : Option F → Fin 2 → F
  | none => ![1, 0]
  | some t => ![t, 1]

/-- `M_d`: the maps `f` on `F² ∖ {0}` with `f(cv) = c^d f(v)` for `c ∈ F^×`, as maps on `F²` vanishing at `0`. -/
def Md (d : ℕ) : Submodule F ((Fin 2 → F) → F) where
  carrier := {f | f 0 = 0 ∧ ∀ (c : F) (v : Fin 2 → F), c ≠ 0 → f (c • v) = c ^ d * f v}
  add_mem' := by
    rintro f g ⟨hf0, hf⟩ ⟨hg0, hg⟩
    refine ⟨by simp [hf0, hg0], fun c v hc => ?_⟩
    simp only [Pi.add_apply, hf c v hc, hg c v hc]
    ring
  zero_mem' := ⟨rfl, fun _ _ _ => by simp⟩
  smul_mem' := by
    rintro a f ⟨hf0, hf⟩
    refine ⟨by simp [hf0], fun c v hc => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf c v hc]
    ring

/-- The action `(g f)(v) = f(g⁻¹ v)` of `GL(2,F)` on maps `F² → F`. -/
def glAct (g : Matrix.GeneralLinearGroup (Fin 2) F) (f : (Fin 2 → F) → F) : (Fin 2 → F) → F :=
  fun v => f (Matrix.mulVec ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) v)

/-- `W` is a `GL(2,F)`-submodule of `M_d`. -/
def IsGLSubmodule (d : ℕ) (W : Submodule F ((Fin 2 → F) → F)) : Prop :=
  W ≤ Md d ∧ ∀ g : Matrix.GeneralLinearGroup (Fin 2) F, ∀ f ∈ W, glAct g f ∈ W

/-- Evaluation at the vectors `v_P`. -/
def evalAt : ((Fin 2 → F) → F) →ₗ[F] (Option F → F) where
  toFun f := fun P => f (homVec P)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The element `m_a` of `M_d`: `m_a(u, v) = v^d (u/v)^a` for `v ≠ 0`, `m_a(u, 0) = u^d` if `a = d` and `0`
otherwise. So `m_a(v_t) = t^a` and `m_a(v_∞) = 1` if `a = d`, `0` otherwise. -/
def monoMd (d a : ℕ) : (Fin 2 → F) → F := fun v =>
  if v 1 ≠ 0 then v 1 ^ d * (v 0 / v 1) ^ a else if a = d then v 0 ^ d else 0

/-- `b ⪯ a`: every binary digit of `b` is at most the corresponding digit of `a`. -/
def DigitLE (b a : ℕ) : Prop := ∀ i, b.testBit i → a.testBit i

/-- `T_j = {0, 1, 2, 2^j, 2^j + 1, 2^j + 2}`, the exponent set of `W_{2^j}`. -/
def expSet (j : ℕ) : Finset ℕ := {0, 1, 2, 2 ^ j, 2 ^ j + 1, 2 ^ j + 2}

/-- `ρ(g)` is a monomial map that permutes the coordinates as `g` permutes `PG(1,F)`:
`(ρ(g) x)_P = s_P x_{g⁻¹ P}` with `s_P ≠ 0`. -/
def IsMonomialAction (ρ : PGL2 F →* ((Option F → F) ≃ₗ[F] (Option F → F))) : Prop :=
  ∀ g : PGL2 F, ∃ s : Option F → Fˣ, ∀ (x : Option F → F) (P : Option F),
    ρ g x P = (s P : F) * x ((g : Equiv.Perm (Option F)).symm P)

/-- Rescaling of the coordinates: the coordinate at `P` is multiplied by `r P`. -/
def rescale (r : Option F → Fˣ) : (Option F → F) →ₗ[F] (Option F → F) where
  toFun x := fun P => (r P : F) * x P
  map_add' x y := by funext P; simp [mul_add]
  map_smul' a x := by funext P; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

end Unique

end NMDSFourDesigns
