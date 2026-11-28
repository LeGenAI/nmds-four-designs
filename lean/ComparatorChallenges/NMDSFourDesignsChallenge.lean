import CodingTheoryLib.research.NMDSFourDesigns.Cited
import CodingTheoryLib.research.NMDSFourDesigns.CitedUnique
import CodingTheoryLib.research.NMDSFourDesigns.Computed
import CodingTheoryLib.research.NMDSFourDesigns.DefsUnique

/-!
# NMDS codes holding 4-designs: Comparator challenge

Theorems 1.1–1.3, equations (1) and (3), and every numbered lemma, proposition, theorem and corollary of
Sections 2–6 of `papers/nmds_four_designs/paper.tex`, stated over a finite field `F` with `|F| = q = 2^h`; in Sections 2–4 and 6
`h = 2e + 1 ≥ 5`, `s = 2^e`, `σ = 2^(e+1)`, in Section 5 `h ≥ 5`. This file imports only definitions
(`Defs.lean`, `DefsUnique.lean`) and the named axioms of `Cited.lean`, `CitedUnique.lean` and `Computed.lean` (no
proofs); no statement mentions the axioms. The node names follow `papers/nmds_four_designs/verification/dag.json`.

Lemma 4.2, Theorem 1.2 and Corollary 4.4 are stated twice: as in the paper, and with the cited
`OvergroupProperty F` as a hypothesis (`*_of_overgroup`). The statements as in the paper, and
Proposition 4.1 with Schur functions, are proved from the two cited theorems in `Cited.lean` (bialternant formula;
overgroups of `PGL(2,q)`). Proposition 5.4 and Theorem 1.3(1) use the cited theorem of Ding, Tang and Tonchev,
Lemma 5.8 the cited theorem of Gow and Quinlan, and Theorems 5.9 and 1.3(2) the cited theorem of Bartoli and Zhou
and the computed certificate of Section 5.3 (`CitedUnique.lean`, `Computed.lean`). Each Comparator suite permits
exactly the axioms its statements use. Everything else uses the standard axioms only.
-/

namespace NMDSFourDesigns

open Finset Polynomial
open scoped Pointwise

/-! ## Section 2 -/

/-- Lemma 2.5, arithmetic part. -/
theorem lem_2_5_arith (e : ℕ) (he : 2 ≤ e) :
    (2 ^ (e + 1)) ^ 2 = 2 * 2 ^ (2 * e + 1) ∧
      (2 ^ (e + 1)) ^ 2 % (2 ^ (2 * e + 1) - 1) = 2 ∧
      2 ^ e * 2 ^ (e + 1) % (2 ^ (2 * e + 1) - 1) = 1 := by
  sorry

/-- Lemma 2.5, field part: `t ↦ t^σ` and `t ↦ t^s` are mutually inverse automorphisms and
`(t^σ)^σ = t²`. -/
theorem lem_2_5_field {F : Type*} [Field F] [Fintype F] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    (∀ t : F, (t ^ 2 ^ (e + 1)) ^ 2 ^ e = t ∧ (t ^ 2 ^ e) ^ 2 ^ (e + 1) = t ∧
      (t ^ 2 ^ (e + 1)) ^ 2 ^ (e + 1) = t ^ 2) ∧
      ∃ φ : F ≃+* F, ∀ t, φ t = t ^ 2 ^ (e + 1) ∧ φ.symm t = t ^ 2 ^ e := by
  sorry

/-- Lemma 2.8(1): `P' = a₁ + t^σ b₁` and `P'' = 0`. -/
theorem lem_2_8_1 {F : Type*} [Field F] [DecidableEq F] [CharP F 2] (e : ℕ) (c : Fin 6 → F) :
    derivative (wForm (2 ^ (e + 1)) c) = C (c 1) + C (c 4) * X ^ 2 ^ (e + 1) ∧
      derivative (derivative (wForm (2 ^ (e + 1)) c)) = 0 := by
  sorry

/-- Lemma 2.8(2): `PΓL(2,q)` acts on `C_τ` by semilinear maps, monomial for `PGL(2,q)`, and linear
substitutions preserve the zeros of a nonzero form and their multiplicities. Stated for every
`τ = 2^j`, `j ≥ 2`. -/
theorem lem_2_8_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (τ j : ℕ)
    (hj : 2 ≤ j) (hτ : τ = 2 ^ j) :
    (∀ π ∈ PGammaL F, ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
        semilinearMap π scal φ '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) ∧
      (∀ π ∈ PGL2 F, ∃ scal : Option F → Fˣ,
        semilinearMap π scal (RingEquiv.refl F) '' (evalCode (F := F) τ : Set (Option F → F)) =
          (evalCode (F := F) τ : Set (Option F → F))) ∧
      ∀ π ∈ PGL2 F, ∀ c : Fin 6 → F, c ≠ 0 → ∃ c' : Fin 6 → F, c' ≠ 0 ∧
        ∀ x : Option F, mult (τ + 2) (wForm τ c') (π x) = mult (τ + 2) (wForm τ c) x ∧
          (formEval (τ + 2) (wForm τ c') (π x) = 0 ↔ formEval (τ + 2) (wForm τ c) x = 0) := by
  sorry

/-! ## Section 3 -/

/-- Lemma 3.1, for the sextic `G` of `P = A + t^σ B` with `A`, `B` coprime: (1) `G ≠ 0`; (2) at a zero
of `P`, `G` has multiplicity `min(m, 2)`; (3) `Φ(w) = R(w)^s` maps the zeros of `G` to zeros of `G`, is an
involution on them, and fixes exactly the zeros of `P`. -/
theorem lem_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : Fin 6 → F) (hc : FormsCoprime c) :
    sextic (2 ^ (e + 1)) c ≠ 0 ∧
      (∀ x : Option F, formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x = 0 →
        mult 6 (sextic (2 ^ (e + 1)) c) x = min (mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x) 2) ∧
      ∀ x : Option F, formEval 6 (sextic (2 ^ (e + 1)) c) x = 0 →
        formEval 6 (sextic (2 ^ (e + 1)) c) (partner (2 ^ e) c x) = 0 ∧
          partner (2 ^ e) c (partner (2 ^ e) c x) = x ∧
          (partner (2 ^ e) c x = x ↔ formEval (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x = 0) := by
  sorry

/-- Corollary 3.2. -/
theorem cor_3_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : Fin 6 → F) (hc : FormsCoprime c) :
    cappedZeros (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ≠ 5 := by
  sorry

/-- Lemma 3.3(1), for `τ = σ` and also for `τ = 4`. -/
theorem lem_3_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (τ : ℕ) (hτ : τ = 4 ∨ τ = 2 ^ (e + 1))
    (c : Fin 4 → F) (hc : c ≠ 0) :
    cappedZeros (τ + 1) (hatForm τ c) ≤ 3 := by
  sorry

/-- Lemma 3.3(2). -/
theorem lem_3_3_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : Fin 6 → F) (hc : c ≠ 0) :
    cappedZeros (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ≤ 6 ∧
      (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card ≤ 6 ∧
      (¬ FormsCoprime c → cappedZeros (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ≤ 4) := by
  sorry

/-- Proposition 3.4(1), for `τ = σ` and also for `τ = 4`: any five points are independent. -/
theorem prop_3_4_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (τ : ℕ) (hτ : τ = 4 ∨ τ = 2 ^ (e + 1))
    (S : Finset (Option F)) (hS : S.card = 5) :
    ¬ Dependent τ S := by
  sorry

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
  sorry

/-- Equation (3): `q - 3 = 2 N₆ + N₅`, with `N₆` the number of blocks through `T` and `N₅` the number
of unpaired points. -/
theorem eq_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (T : Finset (Option F)) (hT : T.card = 4) :
    Fintype.card F - 3 =
      2 * ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card +
        (univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card := by
  sorry

open scoped Classical in
/-- Proposition 3.5. -/
theorem prop_3_5 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (T : Finset (Option F)) (hT : T.card = 4) :
    (∀ c ∈ vanishing (2 ^ (e + 1)) T, c ≠ 0 →
        (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 5 →
        ((zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).filter fun x =>
          2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x).card = 1) ∧
      (∀ c ∈ vanishing (2 ^ (e + 1)) T, c ≠ 0 → ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x →
        mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) y < 2) ∧
      (univ.filter fun u => u ∉ T ∧ ∃ c ∈ vanishing (2 ^ (e + 1)) (insert u T), c ≠ 0 ∧
          ∃ x ∈ T, 2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) x).card = 4 ∧
      (univ.filter fun u => u ∉ T ∧ ∃ c ∈ vanishing (2 ^ (e + 1)) (insert u T), c ≠ 0 ∧
          2 ≤ mult (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) u).card = 1 ∧
      (univ.filter fun u => u ∉ T ∧
          ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → u ∉ B).card = 5 := by
  sorry

/-- Theorem 1.1(1): `C_σ` is `[q+1, 6, q-5]`, `C_σ^⊥` is `[q+1, q-5, 6]`, and both are near-MDS. -/
theorem thm_1_1_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    Module.finrank F (evalCode (F := F) (2 ^ (e + 1))) = 6 ∧
      IsMinDist (evalCode (F := F) (2 ^ (e + 1))) (Fintype.card F - 5) ∧
      Module.finrank F (dualCode (evalCode (F := F) (2 ^ (e + 1)))) = Fintype.card F - 5 ∧
      IsMinDist (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 ∧
      NearMDS (evalCode (F := F) (2 ^ (e + 1))) := by
  sorry

/-- Theorem 1.1(2): the weight-6 shell of `C_σ^⊥` is a `PΓL(2,q)`-invariant `4-(q+1, 6, (q-8)/2)`
design. -/
theorem thm_1_1_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    core.BlockDesign (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6) 4 6
        ((Fintype.card F - 8) / 2) ∧
      ∀ π ∈ PGammaL F, π • weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 =
        weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6 := by
  sorry

/-- Theorem 1.1(3): `C_σ^⊥` is monomially equivalent to the cyclic code of length `q+1` with defining
set `±{1, σ-1, σ+1}`, for any primitive `(q+1)`-th root of unity `β` in an extension of `F`. -/
theorem thm_1_1_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) {K : Type*} [Field K] [Algebra F K] (β : K)
    (hβ : IsPrimitiveRoot β (Fintype.card F + 1)) :
    MonomiallyEquivalent (dualCode (evalCode (F := F) (2 ^ (e + 1))))
      (cyclicCode (Fintype.card F + 1) β
        {1, 2 ^ (e + 1) - 1, 2 ^ (e + 1) + 1, Fintype.card F, Fintype.card F + 2 - 2 ^ (e + 1),
          Fintype.card F - 2 ^ (e + 1)}) := by
  sorry

/-- Theorem 3.7: all weight shells of `C_σ` and `C_σ^⊥`, with both forms of `λ₇` in part (1). -/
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
        weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) w = univ.powersetCard w := by
  sorry

open scoped Classical in
/-- Corollary 3.8(1): the weight distribution of `C_σ`. With `n = q + 1` and `b = (q-8) C(q+1,4) / 30`
blocks, `b` is the number of blocks of `D_σ`, and `C_σ` has `A_{n-j} = ∑_{z=j}^{6} (-1)^{z-j} C(z,j) M_z`
codewords of weight `n - j` for `0 ≤ j ≤ 6`, where `M_z = C(n,z) (q^{6-z} - 1)` for `z ≤ 5` and
`M_6 = (q-1) b`, and none of weight `1, …, n-7`. -/
theorem cor_3_8_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    (weightShell (dualCode (evalCode (F := F) (2 ^ (e + 1)))) 6).card =
      (Fintype.card F - 8) * (Fintype.card F + 1).choose 4 / 30 ∧
    (∀ j ≤ 6,
      (((univ.filter fun x : Option F → F =>
          x ∈ evalCode (F := F) (2 ^ (e + 1)) ∧ (supp x).card = Fintype.card F + 1 - j).card : ℕ) : ℤ) =
        ∑ z ∈ Icc j 6, (-1 : ℤ) ^ (z - j) * (z.choose j : ℤ) *
          (if z ≤ 5 then ((Fintype.card F + 1).choose z : ℤ) * ((Fintype.card F : ℤ) ^ (6 - z) - 1)
           else ((Fintype.card F : ℤ) - 1) *
             (((Fintype.card F - 8) * (Fintype.card F + 1).choose 4 / 30 : ℕ) : ℤ))) ∧
      ∀ w, 1 ≤ w → w + 7 ≤ Fintype.card F + 1 →
        (univ.filter fun x : Option F → F =>
          x ∈ evalCode (F := F) (2 ^ (e + 1)) ∧ (supp x).card = w).card = 0 := by
  sorry

open scoped Classical in
/-- Corollary 3.8(2): the weight distribution of `C_σ^⊥`. For every `w`, `C_σ^⊥` has
`C(n,w) ∑_{r=0}^{w} (-1)^{w-r} C(w,r) q^{max(r-6,0)} + (-1)^w (q-1) b C(n-6, w-6)` codewords of weight
`w`, the last term being `0` for `w < 6`. -/
theorem cor_3_8_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (w : ℕ) :
    (((univ.filter fun x : Option F → F =>
        x ∈ dualCode (evalCode (F := F) (2 ^ (e + 1))) ∧ (supp x).card = w).card : ℕ) : ℤ) =
      ((Fintype.card F + 1).choose w : ℤ) *
          ∑ r ∈ range (w + 1), (-1 : ℤ) ^ (w - r) * (w.choose r : ℤ) * (Fintype.card F : ℤ) ^ (r - 6) +
        (if 6 ≤ w then (-1 : ℤ) ^ w * ((Fintype.card F : ℤ) - 1) *
            (((Fintype.card F - 8) * (Fintype.card F + 1).choose 4 / 30 : ℕ) : ℤ) *
            ((Fintype.card F + 1 - 6).choose (w - 6) : ℤ)
          else 0) := by
  sorry

/-! ## Section 4 -/

/-- Proposition 4.1(1), in determinant form: six distinct points of `F` form a block of `D_τ` iff
`det[t_i^a]_{a ∈ {0,1,2,τ,τ+1,τ+2}} = 0` (by the bialternant formula this determinant is the Vandermonde
determinant times `s_{(k,k,k)}`, `k = τ - 3`). -/
theorem prop_4_1_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (τ : ℕ) (hτ : 4 ≤ τ)
    (t : Fin 6 → F) (ht : Function.Injective t) :
    Dependent τ (univ.image fun i => some (t i)) ↔ (Matrix.of fun i j => t i ^ wExp τ j).det = 0 := by
  sorry

/-- Proposition 4.1(2), in determinant form: for distinct nonzero `x₁, …, x₄`, the set
`{0, ∞, x₁, …, x₄}` is a block of `D_τ` iff `det[x_i^μ]_{μ ∈ {0,1,τ-1,τ}} = 0` (the Vandermonde
determinant times `s_{(k,k)}`). -/
theorem prop_4_1_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (τ : ℕ) (hτ : 4 ≤ τ)
    (x : Fin 4 → F) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) :
    Dependent τ (insert none (insert (some 0) (univ.image fun i => some (x i)))) ↔
      (Matrix.of fun i j => x i ^ (![0, 1, τ - 1, τ] j)).det = 0 := by
  sorry

/-- Proposition 4.1, the case `τ = 4`: the two conditions are `e₃ = 0` and `e₂ = 0`. -/
theorem prop_4_1_tau4 {F : Type*} [Field F] [CharP F 2] (t : Fin 6 → F) (x : Fin 4 → F) :
    (Matrix.of fun i j => t i ^ wExp 4 j).det =
        (Matrix.vandermonde t).det * (univ.val.map t).esymm 3 ∧
      (Matrix.of fun i j => x i ^ (![0, 1, 3, 4] j)).det =
        (Matrix.vandermonde x).det * (univ.val.map x).esymm 2 := by
  sorry

/-- Proposition 4.1(3), in determinant form: in the cyclic model, with columns `(u^j)_j` over the
defining set `±{s-1, s, s+1}` (for `τ = σ`) or `±{1, 2, 3}` (for `τ = 4`), six points of `U_{q+1}` are
dependent iff the determinant of part (1) vanishes. -/
theorem prop_4_1_3 {F K : Type*} [Field F] [Fintype F] [Field K] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (u : Fin 6 → K)
    (hu : ∀ i, u i ^ (Fintype.card F + 1) = 1) :
    ((Matrix.of fun i j => u i ^ (![2 ^ e - 1, 2 ^ e, 2 ^ e + 1, Fintype.card F + 2 - 2 ^ e,
        Fintype.card F + 1 - 2 ^ e, Fintype.card F - 2 ^ e] j)).det = 0 ↔
      (Matrix.of fun i j => u i ^ wExp (2 ^ (e + 1)) j).det = 0) ∧
    ((Matrix.of fun i j => u i ^ (![1, 2, 3, Fintype.card F, Fintype.card F - 1,
        Fintype.card F - 2] j)).det = 0 ↔
      (Matrix.of fun i j => u i ^ wExp 4 j).det = 0) := by
  sorry

/-- Lemma 4.2, with the cited overgroup property as a hypothesis. -/
theorem lem_4_2_of_overgroup {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (hover : OvergroupProperty F)
    (D : Finset (Finset (Option F))) (k : ℕ) (hk2 : 2 ≤ k) (hkq : k ≤ Fintype.card F - 1)
    (hD : ∀ B ∈ D, B.card = k) (hne : D.Nonempty) (hinv : ∀ π ∈ PGammaL F, π • D = D)
    (hnc : ¬ IsComplete D k) :
    autGroup D = PGammaL F ∧
      Subgroup.normalizer (PGammaL F : Set (Equiv.Perm (Option F))) = PGammaL F := by
  sorry

/-- Proposition 4.3. -/
theorem prop_4_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    dependentSixSets (F := F) (2 ^ (e + 1)) ≠ dependentSixSets 4 := by
  sorry

/-- Proposition 4.3(1): `D_σ` and `D_4` have no common block. -/
theorem prop_4_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    Disjoint (dependentSixSets (F := F) (2 ^ (e + 1))) (dependentSixSets 4) := by
  sorry

/-- Proposition 4.3(2): `D_σ ∪ D_4` is a `4-(q+1, 6, q-8)` design, and a `5`-set lies in no block of it or in
exactly two, one of `D_σ` and one of `D_4`. -/
theorem prop_4_3_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    core.BlockDesign (dependentSixSets (F := F) (2 ^ (e + 1)) ∪ dependentSixSets 4) 4 6
        (Fintype.card F - 8) ∧
      ∀ S : Finset (Option F), S.card = 5 →
        ((dependentSixSets (F := F) (2 ^ (e + 1)) ∪ dependentSixSets 4).filter (S ⊆ ·)).card = 0 ∨
          (((dependentSixSets (F := F) (2 ^ (e + 1)) ∪ dependentSixSets 4).filter (S ⊆ ·)).card = 2 ∧
            ((dependentSixSets (F := F) (2 ^ (e + 1))).filter (S ⊆ ·)).card = 1 ∧
            ((dependentSixSets (F := F) 4).filter (S ⊆ ·)).card = 1) := by
  sorry

/-- Theorem 1.2, with the cited overgroup property as a hypothesis. -/
theorem thm_1_2_of_overgroup {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (hover : OvergroupProperty F) :
    autGroup (dependentSixSets (F := F) (2 ^ (e + 1))) = PGammaL F ∧
      autGroup (dependentSixSets (F := F) 4) = PGammaL F ∧
      ∀ π : Equiv.Perm (Option F), π • dependentSixSets (F := F) (2 ^ (e + 1)) ≠ dependentSixSets 4 := by
  sorry

/-- Corollary 4.4, with the cited overgroup property as a hypothesis. -/
theorem cor_4_4_of_overgroup {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (hover : OvergroupProperty F) :
    ¬ SemilinearlyEquivalent (dualCode (evalCode (F := F) (2 ^ (e + 1)))) (dualCode (evalCode (F := F) 4)) ∧
      ¬ SemilinearlyEquivalent (evalCode (F := F) (2 ^ (e + 1))) (evalCode (F := F) 4) ∧
      ∀ τ ∈ ({4, 2 ^ (e + 1)} : Finset ℕ),
        {π : Equiv.Perm (Option F) | ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
          semilinearMap π scal φ '' (dualCode (evalCode (F := F) τ) : Set (Option F → F)) =
            dualCode (evalCode (F := F) τ)} = (PGammaL F : Set (Equiv.Perm (Option F))) := by
  sorry

/-! ## Statements as in the paper (the cited theorems of `Cited.lean` may be used) -/

/-- Lemma 2.8(2), first sentence: `W_τ` is stable under linear substitution and under applying a field
automorphism to the coefficients. -/
theorem lem_2_8_2_stable {F : Type*} [Field F] [CharP F 2] (τ j : ℕ) (hj : 2 ≤ j) (hτ : τ = 2 ^ j)
    (cv : Fin 6 → F) :
    (∀ a b c d : F, ∃ c' : Fin 6 → F, substForm (τ + 2) a b c d (wForm τ cv) = wForm τ c') ∧
      ∀ φ : F ≃+* F, (wForm τ cv).map φ.toRingHom = wForm τ fun i => φ (cv i) := by
  sorry

/-- Proposition 3.4(4), second sentence: the blocks through a 4-set `T` correspond one-to-one to the
members of `Λ_T` (up to scalars) with six zeros. -/
theorem prop_3_4_4_blocks {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ)
    (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (T : Finset (Option F)) (hT : T.card = 4) :
    (∀ c ∈ vanishing (2 ^ (e + 1)) T, c ≠ 0 → (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 6 →
        zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) ∈ dependentSixSets (2 ^ (e + 1)) ∧
          T ⊆ zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)) ∧
      ∀ B ∈ dependentSixSets (F := F) (2 ^ (e + 1)), T ⊆ B →
        ∃ c ∈ vanishing (2 ^ (e + 1)) T, c ≠ 0 ∧ zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c) = B ∧
          ∀ c' ∈ vanishing (2 ^ (e + 1)) T, c' ≠ 0 → zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c') = B →
            ∃ a : F, c' = a • c := by
  sorry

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
        (Fintype.card F - 1) * ((dependentSixSets (2 ^ (e + 1))).filter fun B => T ⊆ B).card := by
  sorry

open scoped Classical in
/-- Proposition 3.5, last claim as in the paper: `N₅ = 5`. -/
theorem prop_3_5_N5 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ)
    (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (T : Finset (Option F)) (hT : T.card = 4) :
    (univ.filter fun c : Fin 6 → F => c ∈ vanishing (2 ^ (e + 1)) T ∧ c ≠ 0 ∧
        (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card = 5).card = 5 * (Fintype.card F - 1) := by
  sorry

/-- Proposition 4.1(1)(2) as in the paper, with Schur polynomials (`k = τ - 3`), and the degrees of the
two conditions. -/
theorem prop_4_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (τ : ℕ) (hτ : τ = 4 ∨ τ = 2 ^ (e + 1)) :
    (∀ t : Fin 6 → F, Function.Injective t →
        (Dependent τ (univ.image fun i => some (t i)) ↔
          MvPolynomial.eval t (schur 6 F ![τ - 3, τ - 3, τ - 3, 0, 0, 0]) = 0)) ∧
      (∀ x : Fin 4 → F, Function.Injective x → (∀ i, x i ≠ 0) →
        (Dependent τ (insert none (insert (some 0) (univ.image fun i => some (x i)))) ↔
          MvPolynomial.eval x (schur 4 F ![τ - 3, τ - 3, 0, 0]) = 0)) ∧
      (schur 6 F ![τ - 3, τ - 3, τ - 3, 0, 0, 0]).IsHomogeneous (3 * (τ - 3)) ∧
      (schur 4 F ![τ - 3, τ - 3, 0, 0]).IsHomogeneous (2 * (τ - 3)) := by
  sorry

/-- Proposition 4.1, `τ = 4`: on distinct points the two conditions are `e₃ = 0` and `e₂ = 0`. -/
theorem prop_4_1_tau4_schur {F : Type*} [Field F] [CharP F 2] (t : Fin 6 → F)
    (ht : Function.Injective t) (x : Fin 4 → F) (hx : Function.Injective x) :
    (MvPolynomial.eval t (schur 6 F ![1, 1, 1, 0, 0, 0]) = 0 ↔ (univ.val.map t).esymm 3 = 0) ∧
      (MvPolynomial.eval x (schur 4 F ![1, 1, 0, 0]) = 0 ↔ (univ.val.map x).esymm 2 = 0) := by
  sorry

/-- Proposition 4.1(3) as in the paper: in the cyclic model, six distinct points of `U_{q+1}` are
dependent iff the Schur polynomial of part (1) vanishes at them. -/
theorem prop_4_1_3_schur {F K : Type*} [Field F] [Fintype F] [Field K] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (u : Fin 6 → K) (hinj : Function.Injective u)
    (hu : ∀ i, u i ^ (Fintype.card F + 1) = 1) :
    ((Matrix.of fun i j => u i ^ (![2 ^ e - 1, 2 ^ e, 2 ^ e + 1, Fintype.card F + 2 - 2 ^ e,
        Fintype.card F + 1 - 2 ^ e, Fintype.card F - 2 ^ e] j)).det = 0 ↔
      MvPolynomial.eval u (schur 6 K ![2 ^ (e + 1) - 3, 2 ^ (e + 1) - 3, 2 ^ (e + 1) - 3, 0, 0, 0]) = 0) ∧
    ((Matrix.of fun i j => u i ^ (![1, 2, 3, Fintype.card F, Fintype.card F - 1,
        Fintype.card F - 2] j)).det = 0 ↔
      MvPolynomial.eval u (schur 6 K ![1, 1, 1, 0, 0, 0]) = 0) := by
  sorry

/-- Lemma 4.2 as in the paper. -/
theorem lem_4_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1))
    (D : Finset (Finset (Option F))) (k : ℕ) (hk2 : 2 ≤ k) (hkq : k ≤ Fintype.card F - 1)
    (hD : ∀ B ∈ D, B.card = k) (hne : D.Nonempty) (hinv : ∀ π ∈ PGammaL F, π • D = D)
    (hnc : ¬ IsComplete D k) :
    autGroup D = PGammaL F ∧
      Subgroup.normalizer (PGammaL F : Set (Equiv.Perm (Option F))) = PGammaL F := by
  sorry

/-- Theorem 1.2 as in the paper. -/
theorem thm_1_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    autGroup (dependentSixSets (F := F) (2 ^ (e + 1))) = PGammaL F ∧
      autGroup (dependentSixSets (F := F) 4) = PGammaL F ∧
      ∀ π : Equiv.Perm (Option F), π • dependentSixSets (F := F) (2 ^ (e + 1)) ≠ dependentSixSets 4 := by
  sorry

/-- Corollary 4.4 as in the paper. -/
theorem cor_4_4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    ¬ SemilinearlyEquivalent (dualCode (evalCode (F := F) (2 ^ (e + 1)))) (dualCode (evalCode (F := F) 4)) ∧
      ¬ SemilinearlyEquivalent (evalCode (F := F) (2 ^ (e + 1))) (evalCode (F := F) 4) ∧
      ∀ τ ∈ ({4, 2 ^ (e + 1)} : Finset ℕ),
        {π : Equiv.Perm (Option F) | ∃ (scal : Option F → Fˣ) (φ : F ≃+* F),
          semilinearMap π scal φ '' (dualCode (evalCode (F := F) τ) : Set (Option F → F)) =
            dualCode (evalCode (F := F) τ)} = (PGammaL F : Set (Equiv.Perm (Option F))) := by
  sorry


/-! ## Section 4.4: the covered 5-sets -/

/-- Theorem 4.5(1): for `T = {∞, 0, 1, c}`, the points `u ∉ T` such that `T ∪ {u}` lies in no block of
`D_τ` are `1 + c`, `c/(1 + c)`, `1/c`, `c²` and `√c = c^(q/2)`, for `τ = 4` and for `τ = σ`. -/
theorem thm_4_5_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (τ : ℕ) (hτ : τ = 4 ∨ τ = 2 ^ (e + 1)) (c : F) (hc0 : c ≠ 0)
    (hc1 : c ≠ 1) :
    (univ.filter fun u => u ∉ ({none, some 0, some 1, some c} : Finset (Option F)) ∧
        ∀ B ∈ dependentSixSets τ, ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B → u ∉ B) =
      {some (1 + c), some (c / (1 + c)), some c⁻¹, some (c ^ 2), some (c ^ (Fintype.card F / 2))} := by
  sorry

/-- Theorem 4.5(2): `D_σ` and `D_4` cover the same `5`-sets. -/
theorem thm_4_5_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (S : Finset (Option F)) (hS : S.card = 5) :
    (∃ B ∈ dependentSixSets (2 ^ (e + 1)), S ⊆ B) ↔ ∃ B ∈ dependentSixSets 4, S ⊆ B := by
  sorry

/-- Proposition 3.9(1): for a power `s = 2^k` of two with `2 ≤ s ≤ q/4`, `C_{2s}^⊥` is monomially equivalent
to the cyclic code of length `q + 1` with defining set `±{s-1, s, s+1}` (the code `K_s`), for any primitive
`(q+1)`-th root of unity `β`. -/
theorem prop_3_9_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (k : ℕ) (hk : 1 ≤ k) (hkq : 4 * 2 ^ k ≤ Fintype.card F)
    {K : Type*} [Field K] [Algebra F K] (β : K) (hβ : IsPrimitiveRoot β (Fintype.card F + 1)) :
    MonomiallyEquivalent (dualCode (evalCode (F := F) (2 ^ (k + 1))))
      (cyclicCode (Fintype.card F + 1) β {2 ^ k - 1, 2 ^ k, 2 ^ k + 1, Fintype.card F + 2 - 2 ^ k,
        Fintype.card F + 1 - 2 ^ k, Fintype.card F - 2 ^ k}) := by
  sorry

/-- Proposition 3.9(2): under a bijection between `PG(1,q)` and the coordinates of the cyclic code with
defining set `±{1, 2, 3}` (the BCH code of Tang and Ding), the blocks of `D_4` are exactly the supports of its
codewords of weight `6`. -/
theorem prop_3_9_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) {K : Type*} [Field K] [Algebra F K] (β : K)
    (hβ : IsPrimitiveRoot β (Fintype.card F + 1)) :
    ∃ π : Option F ≃ Fin (Fintype.card F + 1),
      weightShell (cyclicCode (F := F) (Fintype.card F + 1) β
          {1, 2, 3, Fintype.card F, Fintype.card F - 1, Fintype.card F - 2}) 6 =
        (dependentSixSets (F := F) 4).image (fun B => B.map π.toEmbedding) := by
  sorry

/-- Equation (1) and the sentences after it: for `s = 2^k` with `2 ≤ s ≤ q/4` and a primitive `(q+1)`-th root of
unity `β`, `G_s` is the product of `(x - β^j)(x - β^{-j})` over `j ∈ {s-1, s, s+1}`, its coefficients lie in `F`
(because `γ = β + β⁻¹` does), and it divides `x^{q+1} - 1` (its six roots are distinct `(q+1)`-th roots of unity). -/
theorem eq_1 {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [CharP F 2]
    (k : ℕ) (hk : 1 ≤ k) (hkq : 4 * 2 ^ k ≤ Fintype.card F) (β : K)
    (hβ : IsPrimitiveRoot β (Fintype.card F + 1)) :
    (X ^ 2 + C ((β + β⁻¹) ^ 2 ^ k) * X + 1) *
        (X ^ 4 + C ((β + β⁻¹) ^ (2 ^ k + 1)) * X ^ 3 +
          C ((β + β⁻¹) ^ (2 * 2 ^ k) + (β + β⁻¹) ^ 2) * X ^ 2 +
          C ((β + β⁻¹) ^ (2 ^ k + 1)) * X + 1) =
      (X - C (β ^ (2 ^ k - 1))) * (X - C (β ^ (2 ^ k - 1))⁻¹) * ((X - C (β ^ 2 ^ k)) *
        (X - C (β ^ 2 ^ k)⁻¹)) * ((X - C (β ^ (2 ^ k + 1))) * (X - C (β ^ (2 ^ k + 1))⁻¹)) ∧
      (∃ g : F, algebraMap F K g = β + β⁻¹) ∧
      (X ^ 2 + C ((β + β⁻¹) ^ 2 ^ k) * X + 1) *
        (X ^ 4 + C ((β + β⁻¹) ^ (2 ^ k + 1)) * X ^ 3 +
          C ((β + β⁻¹) ^ (2 * 2 ^ k) + (β + β⁻¹) ^ 2) * X ^ 2 +
          C ((β + β⁻¹) ^ (2 ^ k + 1)) * X + 1) ∣ X ^ (Fintype.card F + 1) - 1 := by
  sorry

/-- Proposition 6.1: `μ_c` is an involution in `PGL(2,q)`, it maps `∞, 0, 1, c` to the unpaired points `1 + c`,
`c/(1+c)`, `1/c`, `c²` and fixes the fifth unpaired point `√c = c^(q/2)`, and the blocks of `D_4` through
`T = {∞, 0, 1, c}` are the sets `T ∪ {u, μ_c(u)}`, where `u` runs over the points outside `T` that are not
unpaired. -/
theorem prop_6_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : F) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (∃ π ∈ PGL2 F, ⇑π = moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F)) ∧
      (∀ x, moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F)
        (moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) x) = x) ∧
      moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) none = some (1 + c) ∧
      moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) (some 0) = some (c / (1 + c)) ∧
      moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) (some 1) = some c⁻¹ ∧
      moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) (some c) = some (c ^ 2) ∧
      moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) (some (c ^ (Fintype.card F / 2))) =
        some (c ^ (Fintype.card F / 2)) ∧
      (dependentSixSets (F := F) 4).filter
          (fun B => ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B) =
        (univ.filter fun u => u ∉ ({none, some 0, some 1, some c} : Finset (Option F)) ∧
            u ∉ ({some (1 + c), some (c / (1 + c)), some c⁻¹, some (c ^ 2),
              some (c ^ (Fintype.card F / 2))} : Finset (Option F))).image
          (fun u => insert u (insert (moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) u)
            ({none, some 0, some 1, some c} : Finset (Option F)))) := by
  sorry

/-! ## Section 5 -/

/-- Lemma 5.1: for a homomorphism `ρ` from `PGL(2,q)` to the monomial maps of `F^{q+1}` that permute the
coordinates as `PGL(2,q)` permutes `PG(1,q)`, there are `d` and a rescaling of the coordinates after which the
`ρ`-invariant subspaces are exactly the evaluations of the `GL(2,q)`-submodules of `M_d`. -/
theorem lem_5_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (ρ : PGL2 F →* ((Option F → F) ≃ₗ[F] (Option F → F)))
    (hρ : IsMonomialAction ρ) :
    ∃ (d : ℕ) (r : Option F → Fˣ), ∀ V : Submodule F (Option F → F),
      (∀ g : PGL2 F, ∀ x ∈ V, ρ g x ∈ V) ↔
        ∃ W : Submodule F ((Fin 2 → F) → F), IsGLSubmodule d W ∧ V.map (rescale r) = W.map evalAt := by
  sorry

open scoped Classical in
/-- Lemma 5.2: for `1 ≤ d ≤ q - 2`, a `GL(2,q)`-submodule `W ≠ M_d` that contains some `m_a` with
`a ∉ {0, d}` is spanned by the `m_a` it contains, and `S = {a ≤ q - 2 : m_a ∈ W}` contains `0` and `d` and is
closed under `a ↦ b` for `b ⪯ a` and under `a ↦ (d - a) mod (q - 1)`. -/
theorem lem_5_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 2 ^ h - 2)
    (W : Submodule F ((Fin 2 → F) → F)) (hW : IsGLSubmodule d W) (hWne : W ≠ Md d) (a₀ : ℕ)
    (ha₀ : a₀ ≤ 2 ^ h - 2) (ha₀0 : a₀ ≠ 0) (ha₀d : a₀ ≠ d) (hm : monoMd (F := F) d a₀ ∈ W) :
    W = Submodule.span F ((fun a => monoMd (F := F) d a) ''
        ↑((range (2 ^ h - 1)).filter fun a => monoMd (F := F) d a ∈ W)) ∧
      monoMd (F := F) d 0 ∈ W ∧ monoMd (F := F) d d ∈ W ∧
      (∀ a ≤ 2 ^ h - 2, monoMd (F := F) d a ∈ W → ∀ b, DigitLE b a → monoMd (F := F) d b ∈ W) ∧
      ∀ a ≤ 2 ^ h - 2, monoMd (F := F) d a ∈ W →
        monoMd (F := F) d ((d + (2 ^ h - 1) - a) % (2 ^ h - 1)) ∈ W := by
  sorry

/-- Lemma 5.3: a `6`-set `S ⊆ {0, …, q - 2}` that contains `0` and `d` and is closed under `a ↦ b` for `b ⪯ a`
and under `a ↦ (d - a) mod (q - 1)` is `{2^k a mod (q - 1) : a ∈ T_j}` for some `k` and `2 ≤ j ≤ h - 1`, and
`d ≡ 2^k (2^j + 2) (mod q - 1)`. -/
theorem lem_5_3 (h : ℕ) (hh : 5 ≤ h) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 2 ^ h - 2) (S : Finset ℕ)
    (hS : S ⊆ range (2 ^ h - 1)) (hcard : S.card = 6) (h0 : 0 ∈ S) (hdS : d ∈ S)
    (hdown : ∀ a ∈ S, ∀ b, DigitLE b a → b ∈ S)
    (hrefl : ∀ a ∈ S, (d + (2 ^ h - 1) - a) % (2 ^ h - 1) ∈ S) :
    ∃ k j : ℕ, 2 ≤ j ∧ j ≤ h - 1 ∧ S = (expSet j).image (fun a => 2 ^ k * a % (2 ^ h - 1)) ∧
      d = 2 ^ k * (2 ^ j + 2) % (2 ^ h - 1) := by
  sorry

/-- Proposition 5.4: a field automorphism, applied to every coordinate, carries the evaluation code of a
`6`-dimensional `GL(2,q)`-submodule of `M_d` onto `C_{2^j}` for some `2 ≤ j ≤ h - 1`. -/
theorem prop_5_4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (d : ℕ) (W : Submodule F ((Fin 2 → F) → F)) (hW : IsGLSubmodule d W)
    (hdim : Module.finrank F W = 6) :
    ∃ (φ : F ≃+* F) (j : ℕ), 2 ≤ j ∧ j ≤ h - 1 ∧
      (fun x : Option F → F => fun P => φ (x P)) '' (W.map evalAt : Set (Option F → F)) =
        (evalCode (F := F) (2 ^ j) : Set (Option F → F)) := by
  sorry

/-- Lemma 5.5(1): `C_2` has dimension `5`. -/
theorem lem_5_5_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) :
    Module.finrank F (evalCode (F := F) 2) = 5 := by
  sorry

/-- Lemma 5.5(2): `C_{q/2}` is MDS (a `[q+1, 6, q-4]` code), so it is not near-MDS. -/
theorem lem_5_5_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) :
    Module.finrank F (evalCode (F := F) (2 ^ (h - 1))) = 6 ∧
      IsMinDist (evalCode (F := F) (2 ^ (h - 1))) (Fintype.card F - 4) ∧
      ¬ NearMDS (evalCode (F := F) (2 ^ (h - 1))) := by
  sorry

/-- Lemma 5.5(3): if `g = gcd(j, h) ≥ 2`, any `5` points of the subline `PG(1, 2^g)` are dependent for
`C_{2^j}`, so `C_{2^j}` is not near-MDS. -/
theorem lem_5_5_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj2 : 2 ≤ j) (hjh : j ≤ h - 1) (hg : 2 ≤ Nat.gcd j h) :
    (∀ S : Finset (Option F), S.card = 5 → (∀ t : F, some t ∈ S → t ^ 2 ^ Nat.gcd j h = t) →
        Dependent (2 ^ j) S) ∧
      ¬ NearMDS (evalCode (F := F) (2 ^ j)) := by
  sorry

/-- Lemma 5.6: if a nonzero `c x^τ + a x² + b x` (`τ = 2^j`) has at least `8` roots in `F`, then some nonzero
member of `W_τ` has at least `9` zeros, and `C_τ` is not near-MDS. -/
theorem lem_5_6 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj2 : 2 ≤ j) (hjh : j ≤ h - 1) (a b c : F)
    (hL : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (h8 : 8 ≤ (univ.filter fun x : F => c * x ^ 2 ^ j + a * x ^ 2 + b * x = 0).card) :
    (∃ c' : Fin 6 → F, c' ≠ 0 ∧ 9 ≤ (zeroSet (2 ^ j + 2) (wForm (2 ^ j) c')).card) ∧
      ¬ NearMDS (evalCode (F := F) (2 ^ j)) := by
  sorry

/-- Lemma 5.7(1): the kernels of `x^(2^j) + x` and `x^(2^j) + x² = (x^(2^(j-1)) + x)²` are the subfields of
orders `2^gcd(j,h)` and `2^gcd(j-1,h)`. -/
theorem lem_5_7_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 1 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj : 1 ≤ j) :
    (∀ x : F, x ^ 2 ^ j + x ^ 2 = (x ^ 2 ^ (j - 1) + x) ^ 2) ∧
      (univ.filter fun x : F => x ^ 2 ^ j + x = 0) = (univ.filter fun x : F => x ^ 2 ^ Nat.gcd j h = x) ∧
      (univ.filter fun x : F => x ^ 2 ^ Nat.gcd j h = x).card = 2 ^ Nat.gcd j h ∧
      (univ.filter fun x : F => x ^ 2 ^ j + x ^ 2 = 0) =
        (univ.filter fun x : F => x ^ 2 ^ Nat.gcd (j - 1) h = x) ∧
      (univ.filter fun x : F => x ^ 2 ^ Nat.gcd (j - 1) h = x).card = 2 ^ Nat.gcd (j - 1) h := by
  sorry

/-- Lemma 5.7(2): let `h' ∣ h` and `j' ≡ j (mod h')`. If `x^(2^j') + a x² + b x` with `a, b ∈ F_{2^h'}` has at
least `8` roots in `F_{2^h'}`, then `x^(2^j) + a x² + b x` has at least `8` roots in `F_q`; here `F_{2^h'}` is a
field `K` of order `2^h'` embedded in `F` by `ι`. -/
theorem lem_5_7_2 {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] (h h' j j' : ℕ) (hq : Fintype.card F = 2 ^ h)
    (hK : Fintype.card K = 2 ^ h') (hdvd : h' ∣ h) (hjj : j % h' = j' % h') (ι : K →+* F) (a b : K)
    (h8 : 8 ≤ (univ.filter fun x : K => x ^ 2 ^ j' + a * x ^ 2 + b * x = 0).card) :
    8 ≤ (univ.filter fun x : F => x ^ 2 ^ j + ι a * x ^ 2 + ι b * x = 0).card := by
  sorry

/-- Lemma 5.8, arithmetic part: for `2 ≤ j ≤ h - 1`, `{0, 1, j}` is an arithmetic progression in `ℤ/h` exactly
when `j = 2`, `j = h - 1`, or `h` is odd and `j = (h + 1)/2`. -/
theorem lem_5_8_1 (h : ℕ) (hh : 5 ≤ h) (j : ℕ) (hj2 : 2 ≤ j) (hjh : j ≤ h - 1) :
    (∃ b δ : ZMod h, ({b, b + δ, b + 2 * δ} : Finset (ZMod h)) = {0, 1, (j : ZMod h)}) ↔
      j = 2 ∨ j = h - 1 ∨ (Odd h ∧ j = (h + 1) / 2) := by
  sorry

/-- Lemma 5.8, roots: if `{0, 1, j}` is an arithmetic progression in `ℤ/h`, every nonzero
`c x^(2^j) + a x² + b x` has at most `4` roots in `F`. -/
theorem lem_5_8_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj2 : 2 ≤ j) (hjh : j ≤ h - 1)
    (hap : ∃ b δ : ZMod h, ({b, b + δ, b + 2 * δ} : Finset (ZMod h)) = {0, 1, (j : ZMod h)})
    (a b c : F) (hL : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    (univ.filter fun x : F => c * x ^ 2 ^ j + a * x ^ 2 + b * x = 0).card ≤ 4 := by
  sorry

/-- Theorem 5.9: for `2 ≤ j ≤ h - 2`, under any one of the four conditions, `C_{2^j}` is near-MDS if and only
if `h` is odd and `j ∈ {2, (h + 1)/2}`. -/
theorem thm_5_9 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj2 : 2 ≤ j) (hjh : j ≤ h - 2)
    (hcase : h ≤ 100 ∨ (4 * j + 2 < h ∨ 4 * (h - j + 1) + 2 < h) ∨
      (2 ≤ Nat.gcd j h ∨ 3 ≤ Nat.gcd (j - 1) h) ∨
      ∃ h', h' ∣ h ∧ 5 ≤ h' ∧ h' ≤ 100 ∧ 2 ≤ j % h' ∧ j % h' ≤ h' - 2 ∧
        ¬ ∃ b δ : ZMod h', ({b, b + δ, b + 2 * δ} : Finset (ZMod h')) = {0, 1, ((j % h' : ℕ) : ZMod h')}) :
    NearMDS (evalCode (F := F) (2 ^ j)) ↔ Odd h ∧ (j = 2 ∨ j = (h + 1) / 2) := by
  sorry

/-- Theorem 1.3(1): every `[q+1, 6]` code over `F` that is invariant under a monomial action of `PGL(2,q)`
permuting the coordinates as `PGL(2,q)` permutes `PG(1,q)` is semilinearly equivalent to `C_{2^j}` for some
`2 ≤ j ≤ h - 1`. -/
theorem thm_1_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (ρ : PGL2 F →* ((Option F → F) ≃ₗ[F] (Option F → F)))
    (hρ : IsMonomialAction ρ) (C : Submodule F (Option F → F)) (hC : Module.finrank F C = 6)
    (hinv : ∀ g : PGL2 F, ∀ x ∈ C, ρ g x ∈ C) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ h - 1 ∧ SemilinearlyEquivalent C (evalCode (F := F) (2 ^ j)) := by
  sorry

/-- Theorem 1.3(2): for `h ≤ 100` and `2 ≤ j ≤ h - 1`, `C_{2^j}` is near-MDS if and only if `h` is odd and
`j ∈ {2, (h + 1)/2}`, that is, `2^j ∈ {4, σ}`. -/
theorem thm_1_3_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hh100 : h ≤ 100) (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj2 : 2 ≤ j) (hjh : j ≤ h - 1) :
    NearMDS (evalCode (F := F) (2 ^ j)) ↔ Odd h ∧ (j = 2 ∨ j = (h + 1) / 2) := by
  sorry

end NMDSFourDesigns
