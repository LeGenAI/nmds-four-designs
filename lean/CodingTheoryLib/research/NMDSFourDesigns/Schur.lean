import CodingTheoryLib.research.NMDSFourDesigns.Cited

/-!
# Schur polynomials: homogeneity and the two block determinants

`schur n R λ` (Jacobi–Trudi) is homogeneous of degree `|λ|`. With the cited bialternant formula, the
determinants of Proposition 4.1 are the Vandermonde determinant times `s_{(k,k,k)}` and `s_{(k,k)}`.
-/

namespace NMDSFourDesigns.Formal

open Finset MvPolynomial

variable {R : Type*} [CommRing R]

theorem multiset_prod_X_isHomogeneous (n : ℕ) (s : Multiset (Fin n)) :
    ((s.map X).prod : MvPolynomial (Fin n) R).IsHomogeneous (Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one (σ := Fin n) (R := R)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (isHomogeneous_X R a).mul ih

theorem hsymm_isHomogeneous (n m : ℕ) : (hsymm (Fin n) R m).IsHomogeneous m := by
  unfold hsymm
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  simpa [s.2] using multiset_prod_X_isHomogeneous (R := R) n s.1

theorem hInt_isHomogeneous (n : ℕ) (m : ℤ) : (hInt n R m).IsHomogeneous m.toNat := by
  unfold hInt
  split_ifs
  · exact isHomogeneous_zero _ _ _
  · exact hsymm_isHomogeneous n _

/-- `s_λ` is homogeneous of degree `|λ|`. -/
theorem schur_isHomogeneous (n : ℕ) (lam : Fin n → ℕ) :
    (schur n R lam).IsHomogeneous (∑ i, lam i) := by
  unfold schur
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  suffices h : (∏ j, (Matrix.of fun a b : Fin n => hInt n R ((lam a : ℤ) - (a : ℕ) + (b : ℕ))) (σ j) j).IsHomogeneous
      (∑ i, lam i) by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
    · simpa using h
    · simpa using h.neg
  by_cases hneg : ∃ i, (lam (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ) < 0
  · obtain ⟨i, hi⟩ := hneg
    have : ∏ j, (Matrix.of fun a b : Fin n => hInt n R ((lam a : ℤ) - (a : ℕ) + (b : ℕ))) (σ j) j = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [hInt, hi]
    rw [this]
    exact isHomogeneous_zero _ _ _
  · push_neg at hneg
    have hdeg := IsHomogeneous.prod univ
      (fun j => (Matrix.of fun a b : Fin n => hInt n R ((lam a : ℤ) - (a : ℕ) + (b : ℕ))) (σ j) j)
      (fun j => ((lam (σ j) : ℤ) - (σ j : ℕ) + (j : ℕ)).toNat)
      (fun j _ => hInt_isHomogeneous n _)
    convert hdeg using 1
    have hsum : (∑ j, (((lam (σ j) : ℤ) - (σ j : ℕ) + (j : ℕ)).toNat : ℤ)) = ∑ i, (lam i : ℤ) := by
      simp_rw [Int.toNat_of_nonneg (hneg _)]
      rw [sum_add_distrib, sum_sub_distrib]
      rw [Equiv.sum_comp σ (fun i => (lam i : ℤ)),
        Equiv.sum_comp σ (fun i : Fin n => ((i : ℕ) : ℤ))]
      ring
    have : ((∑ j, ((lam (σ j) : ℤ) - (σ j : ℕ) + (j : ℕ)).toNat : ℕ) : ℤ) = ((∑ i, lam i : ℕ) : ℤ) := by
      push_cast
      exact hsum
    exact_mod_cast this.symm

theorem antitone_kkk (k : ℕ) : Antitone (![k, k, k, 0, 0, 0] : Fin 6 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]

theorem antitone_kk (k : ℕ) : Antitone (![k, k, 0, 0] : Fin 4 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]

/-- The six-point block determinant of Proposition 4.1(1) is `V(t) · s_{(k,k,k)}(t)`. -/
theorem det_six_eq (τ : ℕ) (hτ : 3 ≤ τ) (t : Fin 6 → R) :
    (Matrix.of fun i j => t i ^ wExp τ j).det =
      (Matrix.vandermonde t).det * eval t (schur 6 R ![τ - 3, τ - 3, τ - 3, 0, 0, 0]) := by
  rw [← Cited.bialternant 6 _ (antitone_kkk (τ - 3)) t]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  congr 1
  fin_cases j <;> simp [wExp, Fin.rev] <;> omega

/-- The block determinant of Proposition 4.1(2) is `V(x) · s_{(k,k)}(x)`. -/
theorem det_four_eq (τ : ℕ) (hτ : 3 ≤ τ) (x : Fin 4 → R) :
    (Matrix.of fun i j => x i ^ (![0, 1, τ - 1, τ] j)).det =
      (Matrix.vandermonde x).det * eval x (schur 4 R ![τ - 3, τ - 3, 0, 0]) := by
  rw [← Cited.bialternant 4 _ (antitone_kk (τ - 3)) x]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  congr 1
  fin_cases j <;> simp [Fin.rev] <;> omega

end NMDSFourDesigns.Formal
