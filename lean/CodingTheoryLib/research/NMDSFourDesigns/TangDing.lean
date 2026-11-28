import CodingTheoryLib.research.NMDSFourDesigns.Cyclic
import CodingTheoryLib.research.NMDSFourDesigns.ZeroSets

/-!
# Proposition 3.9(2): `D_4` is the design of Tang and Ding

By Proposition 3.9(1) with `s = 2`, `C_4^⊥` is monomially equivalent to the cyclic code of length `q + 1`
with defining set `±{1, 2, 3}`, the BCH code `C_(q,q+1,4,1)` of Tang and Ding. A monomial map carries supports
to supports, so the weight-6 shell of their code is the image of the weight-6 shell of `C_4^⊥`, which is
`D_4` by Proposition 3.4(3), under the bijection of the coordinates.
-/

namespace NMDSFourDesigns.Formal

open Finset

section Transport

variable {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

omit [Fintype F] [DecidableEq ι] [DecidableEq κ] in
/-- A monomial or semilinear map with coordinate bijection `π` carries the support `S` to `π(S)`. -/
theorem supp_semilinearMap_equiv (π : ι ≃ κ) (scal : κ → Fˣ) (φ : F ≃+* F) (x : ι → F) :
    supp (semilinearMap π scal φ x) = (supp x).map π.toEmbedding := by
  ext k
  simp only [supp, mem_filter, mem_univ, true_and, mem_map_equiv, semilinearMap, ne_eq, mul_eq_zero,
    Units.ne_zero, false_or, map_eq_zero_iff _ φ.injective]

/-- A monomial map carrying `C` onto `C'` carries every weight shell of `C` onto that of `C'`. -/
theorem weightShell_of_monomial (C : Submodule F (ι → F)) (C' : Submodule F (κ → F)) (π : ι ≃ κ)
    (scal : κ → Fˣ) (h : semilinearMap π scal (RingEquiv.refl F) '' (C : Set (ι → F)) = C') (w : ℕ) :
    weightShell C' w = (weightShell C w).image (fun S => S.map π.toEmbedding) := by
  ext T
  simp only [mem_image, mem_weightShell]
  constructor
  · rintro ⟨hT, z, hz, rfl⟩
    have hz' : z ∈ semilinearMap π scal (RingEquiv.refl F) '' (C : Set (ι → F)) := by
      rw [h]; exact hz
    obtain ⟨x, hx, rfl⟩ := hz'
    refine ⟨supp x, ⟨?_, x, hx, rfl⟩, (supp_semilinearMap_equiv π scal _ x).symm⟩
    rw [supp_semilinearMap_equiv, card_map] at hT
    exact hT
  · rintro ⟨S, ⟨hS, x, hx, rfl⟩, rfl⟩
    refine ⟨by rw [card_map, hS], semilinearMap π scal (RingEquiv.refl F) x, ?_,
      supp_semilinearMap_equiv π scal _ x⟩
    rw [← SetLike.mem_coe, ← h]
    exact ⟨x, hx, rfl⟩

end Transport

/-- Proposition 3.9(2): under a bijection between `PG(1,q)` and the coordinates of the cyclic code with
defining set `±{1, 2, 3}` (the BCH code of Tang and Ding), the blocks of `D_4` are exactly the supports of
its codewords of weight `6`. -/
theorem prop_3_9_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) {K : Type*} [Field K] [Algebra F K] (β : K)
    (hβ : IsPrimitiveRoot β (Fintype.card F + 1)) :
    ∃ π : Option F ≃ Fin (Fintype.card F + 1),
      weightShell (cyclicCode (F := F) (Fintype.card F + 1) β
          {1, 2, 3, Fintype.card F, Fintype.card F - 1, Fintype.card F - 2}) 6 =
        (dependentSixSets (F := F) 4).image (fun B => B.map π.toEmbedding) := by
  have hq32 : 32 ≤ Fintype.card F := by
    rw [hq]
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 * e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨π, scal, h⟩ := prop_3_9_1 e he hq 1 le_rfl (by omega) β hβ
  have hJ : ({2 ^ 1 - 1, 2 ^ 1, 2 ^ 1 + 1, Fintype.card F + 2 - 2 ^ 1, Fintype.card F + 1 - 2 ^ 1,
      Fintype.card F - 2 ^ 1} : Finset ℕ) =
      {1, 2, 3, Fintype.card F, Fintype.card F - 1, Fintype.card F - 2} := by
    ext j
    simp only [mem_insert, mem_singleton]
    omega
  rw [hJ, show (2 : ℕ) ^ (1 + 1) = 4 by norm_num] at h
  refine ⟨π, ?_⟩
  rw [weightShell_of_monomial _ _ π scal h 6, (prop_3_4 e he hq).2.2.1]

end NMDSFourDesigns.Formal
