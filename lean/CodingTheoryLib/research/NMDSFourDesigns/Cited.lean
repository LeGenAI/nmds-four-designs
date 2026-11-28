import CodingTheoryLib.research.NMDSFourDesigns.Defs

/-!
# Cited theorems taken as axioms

Two results that the manuscript cites and Mathlib does not contain. Each is a published theorem; the
exact Lean form below was checked numerically where that is possible. The Comparator suite that allows
them lists them by name, and `#print axioms` shows which results use them: only Proposition 4.1 in its
Schur-function form, and Lemma 4.2, Theorem 1.2 and Corollary 4.4. Every other result of the manuscript
is certified with the standard axioms only.
-/

namespace NMDSFourDesigns.Cited

open Polynomial

/-- The bialternant formula [Mac95, Ch. I, (3.1) and (3.4)]: for a partition `λ` with `n` parts
(zeros allowed), `a_{λ+δ} = a_δ · s_λ`. Written with columns in increasing order of exponent, so the
alternant `a_δ` is Mathlib's Vandermonde determinant `∏_{i<j} (x_j - x_i)`; `s_λ` is the Jacobi–Trudi
determinant `schur`. Checked over ℤ for `n ≤ 5` on random partitions and points, and for
`λ = (k,k,0,0)`, `(k,k,k,0,0,0)`, `k ≤ 6`. -/
axiom bialternant {R : Type*} [CommRing R] (n : ℕ) (lam : Fin n → ℕ) (hlam : Antitone lam)
    (x : Fin n → R) :
    (Matrix.of fun i j : Fin n => x i ^ (lam (Fin.rev j) + (j : ℕ))).det =
      (Matrix.vandermonde x).det * MvPolynomial.eval x (schur n R lam)

/-- Overgroups of `PGL(2,q)` in `Sym(PG(1,q))`, `q = 2^h`, `h ≥ 5` odd: such a group lies in
`PΓL(2,q)` or contains the alternating group. Proof in the literature: a group containing the sharply
3-transitive `PGL(2,q)` is 3-transitive; by Burnside's theorem [DM96, Thm 4.1B] it is affine or almost
simple; it is not affine, since `q + 1` would be a power of 3 and `2^h + 1 = 3^m` forces `h = 3`
(Mihăilescu [Mih04]); by the list of 2-transitive almost simple groups [Cam81], which rests on the
classification of finite simple groups, its socle is `A_{q+1}` or `PSL(2,q)` in degree `q + 1 ≥ 33`;
in the second case it normalises `PSL(2,q)`, whose normaliser is `PΓL(2,q)` because
`Aut(PSL(2,q)) = PΓL(2,q)` and the centraliser of a 2-transitive group is trivial. -/
axiom overgroupProperty {F : Type*} [Field F] [Fintype F] [DecidableEq F] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) : OvergroupProperty F

end NMDSFourDesigns.Cited
