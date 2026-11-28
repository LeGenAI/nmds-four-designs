import CodingTheoryLib.research.NMDSFourDesigns.Blocks
import CodingTheoryLib.research.NMDSFourDesigns.Sigma

/-!
# Proposition 4.3: `D_σ ≠ D_4`

An elementary argument in place of the Jacobi–Trudi/Lucas computation of the paper. Suppose
`D_σ = D_4` and fix `c ∉ {0, 1}`. For `u` outside a set of at most `9` points put
`v = (c + u + cu)/(1 + c + u)`; then `1, c, u, v` are distinct and nonzero and `e₂(1, c, u, v) = 0`,
so `{∞, 0, 1, c, u, v}` is a block of `D_4` (`prop_4_1_tau4`, `prop_4_1_2`), hence of `D_σ`, hence
`det[x_i^μ]_{μ ∈ {0,1,σ-1,σ}} = 0` at `x = (1, c, u, v)`. Scaling the rows and using the Frobenius
map `t ↦ t^σ`, this determinant becomes the twelve-term polynomial `fp c u c^σ u^σ` (characteristic
`2`). So every such `u` is a root of `g = fp(c, X, c^σ, X^σ)`, of degree at most `2σ + 4`, whose
coefficient of `X^σ` is `c⁴ + c² c^{2σ} ≠ 0`; but `q - 9 > 2σ + 4`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial Matrix

private theorem det_fin_four' {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = A 0 0 * A 1 1 * A 2 2 * A 3 3
      - A 0 0 * A 1 1 * A 2 3 * A 3 2
      - A 0 0 * A 1 2 * A 2 1 * A 3 3
      + A 0 0 * A 1 2 * A 2 3 * A 3 1
      + A 0 0 * A 1 3 * A 2 1 * A 3 2
      - A 0 0 * A 1 3 * A 2 2 * A 3 1
      - A 0 1 * A 1 0 * A 2 2 * A 3 3
      + A 0 1 * A 1 0 * A 2 3 * A 3 2
      + A 0 1 * A 1 2 * A 2 0 * A 3 3
      - A 0 1 * A 1 2 * A 2 3 * A 3 0
      - A 0 1 * A 1 3 * A 2 0 * A 3 2
      + A 0 1 * A 1 3 * A 2 2 * A 3 0
      + A 0 2 * A 1 0 * A 2 1 * A 3 3
      - A 0 2 * A 1 0 * A 2 3 * A 3 1
      - A 0 2 * A 1 1 * A 2 0 * A 3 3
      + A 0 2 * A 1 1 * A 2 3 * A 3 0
      + A 0 2 * A 1 3 * A 2 0 * A 3 1
      - A 0 2 * A 1 3 * A 2 1 * A 3 0
      - A 0 3 * A 1 0 * A 2 1 * A 3 2
      + A 0 3 * A 1 0 * A 2 2 * A 3 1
      + A 0 3 * A 1 1 * A 2 0 * A 3 2
      - A 0 3 * A 1 1 * A 2 2 * A 3 0
      - A 0 3 * A 1 2 * A 2 0 * A 3 1
      + A 0 3 * A 1 2 * A 2 1 * A 3 0 := by
  have e12 : (Fin.succAbove (1 : Fin 4) (2 : Fin 3)) = 3 := by decide
  have e21 : (Fin.succAbove (2 : Fin 4) (1 : Fin 3)) = 1 := by decide
  have e22 : (Fin.succAbove (2 : Fin 4) (2 : Fin 3)) = 3 := by decide
  have e31 : (Fin.succAbove (3 : Fin 4) (1 : Fin 3)) = 1 := by decide
  have e32 : (Fin.succAbove (3 : Fin 4) (2 : Fin 3)) = 2 := by decide
  rw [det_succ_row_zero]
  simp only [det_fin_three, submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.univ_succ]
  simp [e12, e21, e22, e31, e32]
  ring

/-- The polynomial `F_p(c, u, C, U)` of the proof of Proposition 4.3. -/
private def fp {R : Type*} [CommRing R] (c u C U : R) : R :=
  c ^ 4 * u ^ 2 * C + c ^ 4 * u ^ 2 * U ^ 2 + c ^ 4 * C * U ^ 2 + c ^ 4 * U +
    c ^ 2 * u ^ 4 * C ^ 2 + c ^ 2 * u ^ 4 * U + c ^ 2 * C ^ 2 * U + c ^ 2 * U ^ 2 +
    u ^ 4 * C ^ 2 * U + u ^ 4 * C + u ^ 2 * C ^ 2 + u ^ 2 * C * U ^ 2

private theorem det_scaled_eq_fp {F : Type*} [Field F] [CharP F 2] (c u C U : F) :
    (!![1, 1, 1, 1; c, c ^ 2, C, c * C; u, u ^ 2, U, u * U;
      (c + u + c * u) * (1 + c + u) * (1 + C + U), (c + u + c * u) ^ 2 * (1 + C + U),
      (C + U + C * U) * (1 + c + u) ^ 2, (C + U + C * U) * (c + u + c * u) * (1 + c + u)] :
        Matrix (Fin 4) (Fin 4) F).det = fp c u C U := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [det_fin_four']
  simp
  unfold fp
  linear_combination (-C^2*U*c^3*u + C^2*U*c^2*u^3 - C^2*U*u^4 + C^2*c^3*u^2 - C^2*c^2*u^4
    - C^2*c^2*u - C*U^2*c^3*u^2 + C*U^2*c*u^3 - C*U^2*u^2 - C*c^4*u^2 + C*c^3*u - C*c*u^2
    - U^2*c^2*u^3 - U^2*c^2 + U^2*c*u^2 - U*c^4 + U*c^2*u - U*c*u^3) * h2


private theorem esymm_two_fin_four {R : Type*} [CommRing R] (a b c d : R) :
    (univ.val.map ![a, b, c, d]).esymm 2 = a * b + a * c + a * d + b * c + b * d + c * d := by
  simp [Multiset.esymm, Fin.univ_val_map, List.ofFn_succ, Multiset.powersetCard_coe,
    List.sublistsLen, List.sublistsLenAux]
  ring

/-- From `det_σ(1, c, u, v) = 0` with `v (1 + c + u) = c + u + c u` to `F_p(c, u, c^σ, u^σ) = 0`,
for an additive power `σ = m + 1`. -/
private theorem fp_eq_zero_of_det {F : Type*} [Field F] [CharP F 2] (m : ℕ)
    (hfrob : ∀ a b : F, (a + b) ^ (m + 1) = a ^ (m + 1) + b ^ (m + 1))
    (c u v D N : F) (hDdef : D = 1 + c + u) (hNdef : N = c + u + c * u) (hvD : v * D = N)
    (hdet : (Matrix.of fun i j => (![1, c, u, v] : Fin 4 → F) i ^
      ((![0, 1, m + 1 - 1, m + 1] : Fin 4 → ℕ) j)).det = 0) :
    fp c u (c ^ (m + 1)) (u ^ (m + 1)) = 0 := by
  have hDσ : D ^ (m + 1) = 1 + c ^ (m + 1) + u ^ (m + 1) := by
    rw [hDdef, hfrob, hfrob, one_pow]
  have hvσ : (v * D) ^ (m + 1) = c ^ (m + 1) + u ^ (m + 1) + c ^ (m + 1) * u ^ (m + 1) := by
    rw [hvD, hNdef, hfrob, hfrob, mul_pow]
  have hscaled := det_mul_column ![1, c, u, v * D ^ (m + 1 + 2)]
    (Matrix.of fun i j => (![1, c, u, v] : Fin 4 → F) i ^
      ((![0, 1, m + 1 - 1, m + 1] : Fin 4 → ℕ) j))
  rw [hdet, mul_zero] at hscaled
  have hM : (Matrix.of fun i j => (![1, c, u, v * D ^ (m + 1 + 2)] : Fin 4 → F) i *
      (Matrix.of fun i j => (![1, c, u, v] : Fin 4 → F) i ^
        ((![0, 1, m + 1 - 1, m + 1] : Fin 4 → ℕ) j)) i j) =
      !![1, 1, 1, 1; c, c ^ 2, c ^ (m + 1), c * c ^ (m + 1); u, u ^ 2, u ^ (m + 1), u * u ^ (m + 1);
        N * D * (1 + c ^ (m + 1) + u ^ (m + 1)), N ^ 2 * (1 + c ^ (m + 1) + u ^ (m + 1)),
        (c ^ (m + 1) + u ^ (m + 1) + c ^ (m + 1) * u ^ (m + 1)) * D ^ 2,
        (c ^ (m + 1) + u ^ (m + 1) + c ^ (m + 1) * u ^ (m + 1)) * N * D] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;>
      first
      | ring1
      | linear_combination (exp := 1) D ^ (m + 2) * hvD + N * D * hDσ
      | linear_combination (exp := 1) D ^ (m + 1) * (v * D + N) * hvD + N ^ 2 * hDσ
      | linear_combination (exp := 1) D ^ 2 * hvσ
      | linear_combination (exp := 1) v * D ^ 2 * hvσ +
          (c ^ (m + 1) + u ^ (m + 1) + c ^ (m + 1) * u ^ (m + 1)) * D * hvD
  rw [hM] at hscaled
  subst hDdef hNdef
  rw [det_scaled_eq_fp] at hscaled
  exact hscaled

/-- `F_p(c, X, C, X^σ)` as a polynomial in `X`. -/
private noncomputable def fpPoly {F : Type*} [Field F] (c C : F) (σ : ℕ) : F[X] :=
  Polynomial.C (c ^ 4 * C) * X ^ 2 + Polynomial.C (c ^ 4) * X ^ (2 * σ + 2) +
    Polynomial.C (c ^ 4 * C) * X ^ (2 * σ) + Polynomial.C (c ^ 4) * X ^ σ +
    Polynomial.C (c ^ 2 * C ^ 2) * X ^ 4 + Polynomial.C (c ^ 2) * X ^ (σ + 4) +
    Polynomial.C (c ^ 2 * C ^ 2) * X ^ σ + Polynomial.C (c ^ 2) * X ^ (2 * σ) +
    Polynomial.C (C ^ 2) * X ^ (σ + 4) + Polynomial.C C * X ^ 4 +
    Polynomial.C (C ^ 2) * X ^ 2 + Polynomial.C C * X ^ (2 * σ + 2)

private theorem fpPoly_eval {F : Type*} [Field F] (c C u : F) (σ : ℕ) :
    (fpPoly c C σ).eval u = fp c u C (u ^ σ) := by
  simp only [fpPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  unfold fp
  ring

private theorem fpPoly_natDegree_le {F : Type*} [Field F] (c C : F) (σ : ℕ) :
    (fpPoly c C σ).natDegree ≤ 2 * σ + 4 := by
  have hle : ∀ (a : F) (k : ℕ), k ≤ 2 * σ + 4 → (Polynomial.C a * X ^ k).natDegree ≤ 2 * σ + 4 :=
    fun a k hk => (natDegree_C_mul_X_pow_le a k).trans hk
  unfold fpPoly
  iterate 11 refine natDegree_add_le_of_degree_le ?_ (hle _ _ (by omega))
  exact hle _ _ (by omega)

private theorem fpPoly_coeff {F : Type*} [Field F] (c C : F) (σ : ℕ) (hσ : 8 ≤ σ) :
    (fpPoly c C σ).coeff σ = c ^ 4 + c ^ 2 * C ^ 2 := by
  have h1 : σ ≠ 2 := by omega
  have h2 : σ ≠ 2 * σ + 2 := by omega
  have h3 : σ ≠ 2 * σ := by omega
  have h4 : σ ≠ 4 := by omega
  have h5 : σ ≠ σ + 4 := by omega
  simp only [fpPoly, coeff_add, coeff_C_mul_X_pow, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
    if_neg h5, if_true]
  ring


private theorem injective_fin_four {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; revert h; simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
        hbc.symm, hbd.symm, hcd.symm])

/-- Proposition 4.3. -/
theorem prop_4_3 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    dependentSixSets (F := F) (2 ^ (e + 1)) ≠ dependentSixSets 4 := by
  intro hEq
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hσ8 : 8 ≤ 2 ^ (e + 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (e + 1) = m + 1 := ⟨2 ^ (e + 1) - 1, by omega⟩
  have hfrob : ∀ a b : F, (a + b) ^ (m + 1) = a ^ (m + 1) + b ^ (m + 1) := by
    intro a b
    rw [← hm]
    exact add_pow_char_pow a b 2 (e + 1)
  have hσσ : ∀ t : F, (t ^ (m + 1)) ^ (m + 1) = t ^ 2 := by
    intro t
    rw [← hm]
    exact ((lem_2_5_field e he hq).1 t).2.2
  have hcardbig : 2 * (m + 1) + 4 + 9 < Fintype.card F := by
    rw [← hm, hq]
    have hs : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    rw [pow_succ, show 2 * e + 1 = e + e + 1 by ring, pow_succ, pow_add]
    nlinarith
  have hmem : ∀ (τ : ℕ) (S : Finset (Option F)),
      S ∈ dependentSixSets τ ↔ S.card = 6 ∧ Dependent τ S := by
    intro τ S
    simp [dependentSixSets]
  -- a block of `D_4` through `0` and `∞` is a block of `D_σ`
  have htransfer : ∀ x : Fin 4 → F, Function.Injective x → (∀ i, x i ≠ 0) →
      (Matrix.of fun i j => x i ^ ((![0, 1, 3, 4] : Fin 4 → ℕ) j)).det = 0 →
      (Matrix.of fun i j => x i ^ ((![0, 1, m + 1 - 1, m + 1] : Fin 4 → ℕ) j)).det = 0 := by
    intro x hx hx0 h4
    have hcard : (insert none (insert (some 0) (univ.image fun i => some (x i)))).card = 6 := by
      rw [card_insert_of_notMem, card_insert_of_notMem,
        card_image_of_injective univ
          (show Function.Injective (fun i => some (x i)) from (Option.some_injective F).comp hx)]
      · simp
      · simp [hx0]
      · simp
    have hdep4 : Dependent 4 (insert none (insert (some 0) (univ.image fun i => some (x i)))) :=
      (prop_4_1_2 4 le_rfl x hx hx0).2 h4
    have hin : insert none (insert (some 0) (univ.image fun i => some (x i))) ∈
        dependentSixSets (F := F) (2 ^ (e + 1)) := by
      rw [hEq, hmem]
      exact ⟨hcard, hdep4⟩
    rw [hmem] at hin
    have := (prop_4_1_2 (2 ^ (e + 1)) (by omega) x hx hx0).1 hin.2
    rwa [hm] at this
  -- a point `c ∉ {0, 1}`
  obtain ⟨c, hc0, hc1⟩ : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    have hsub : (univ : Finset F) ⊆ {0, 1} := fun x _ => by
      by_cases hx : x = 0
      · simp [hx]
      · simp [hcon x hx]
    have := (card_le_card hsub).trans card_le_two
    rw [card_univ] at this
    omega
  have hc1' : 1 + c ≠ 0 := fun h => hc1 (by linear_combination h - h2)
  -- the polynomial `g = F_p(c, X, c^σ, X^σ)` is nonzero
  have hG0 : fpPoly c (c ^ (m + 1)) (m + 1) ≠ 0 := by
    intro hG
    have hco := fpPoly_coeff c (c ^ (m + 1)) (m + 1) (by omega)
    rw [hG, coeff_zero] at hco
    have hsum : c ^ 2 + (c ^ (m + 1)) ^ 2 = 0 := by
      have : c ^ 2 * (c ^ 2 + (c ^ (m + 1)) ^ 2) = 0 := by linear_combination -hco
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hc0)
    have hsq : (c ^ (m + 1) + c) ^ 2 = 0 := by
      linear_combination hsum + c * c ^ (m + 1) * h2
    have hCc : c ^ (m + 1) = c := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
      linear_combination this - c * h2
    have hcc := hσσ c
    rw [hCc, hCc] at hcc
    have : c * (c - 1) = 0 := by linear_combination (-1 : F) * hcc
    rcases mul_eq_zero.mp this with h | h
    · exact hc0 h
    · exact hc1 (sub_eq_zero.mp h)
  -- every `u` outside a set of at most `9` points is a root of `g`
  have hq2 : (X ^ 2 - Polynomial.C c : F[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) c
  have hroot : ∀ u, u ∉ ([0, 1, c, 1 + c, c / (1 + c), 1 / c, c ^ 2] : List F).toFinset ∪
      (X ^ 2 - Polynomial.C c).roots.toFinset → (fpPoly c (c ^ (m + 1)) (m + 1)).IsRoot u := by
    intro u hu
    simp only [mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil, Multiset.mem_toFinset,
      mem_roots hq2, IsRoot, eval_sub, eval_pow, eval_X, eval_C, not_or, or_false] at hu
    obtain ⟨⟨hu0, hu1, huc, hu1c, hu2, hu3, hu4⟩, hu5⟩ := hu
    have hD : 1 + c + u ≠ 0 := fun h => hu1c (by linear_combination h - (1 + c) * h2)
    obtain ⟨v, hv⟩ : ∃ v, v = (c + u + c * u) / (1 + c + u) := ⟨_, rfl⟩
    have hvD : v * (1 + c + u) = c + u + c * u := by rw [hv]; exact div_mul_cancel₀ _ hD
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hvD
      apply hu2
      rw [eq_div_iff hc1']
      linear_combination -hvD - c * h2
    have hv1 : v ≠ 1 := by
      intro h1
      rw [h1, one_mul] at hvD
      apply hu3
      rw [eq_div_iff hc0]
      linear_combination -hvD
    have hvc : v ≠ c := by
      intro h1
      rw [h1] at hvD
      apply hu4
      linear_combination -hvD
    have hvu : v ≠ u := by
      intro h1
      rw [h1] at hvD
      apply hu5
      linear_combination hvD
    have hx : Function.Injective (![1, c, u, v] : Fin 4 → F) :=
      injective_fin_four (Ne.symm hc1) (Ne.symm hu1) (Ne.symm hv1) (Ne.symm huc) (Ne.symm hvc)
        (Ne.symm hvu)
    have hx0 : ∀ i, (![1, c, u, v] : Fin 4 → F) i ≠ 0 := by
      intro i
      fin_cases i
      · exact one_ne_zero
      · exact hc0
      · exact hu0
      · exact hv0
    have he2 : (univ.val.map (![1, c, u, v] : Fin 4 → F)).esymm 2 = 0 := by
      rw [esymm_two_fin_four]
      linear_combination hvD + (c + u + c * u) * h2
    have h4 : (Matrix.of fun i j => (![1, c, u, v] : Fin 4 → F) i ^
        ((![0, 1, 3, 4] : Fin 4 → ℕ) j)).det = 0 := by
      rw [(prop_4_1_tau4 (0 : Fin 6 → F) _).2, he2, mul_zero]
    have hfp := fp_eq_zero_of_det m hfrob c u v (1 + c + u) (c + u + c * u) rfl rfl hvD
      (htransfer _ hx hx0 h4)
    rw [IsRoot, fpPoly_eval]
    exact hfp
  -- counting
  have hsub : (univ : Finset F) ⊆
      (([0, 1, c, 1 + c, c / (1 + c), 1 / c, c ^ 2] : List F).toFinset ∪
        (X ^ 2 - Polynomial.C c).roots.toFinset) ∪
        (fpPoly c (c ^ (m + 1)) (m + 1)).roots.toFinset := by
    intro u _
    by_cases hu : u ∈ ([0, 1, c, 1 + c, c / (1 + c), 1 / c, c ^ 2] : List F).toFinset ∪
        (X ^ 2 - Polynomial.C c).roots.toFinset
    · exact mem_union_left _ hu
    · exact mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hG0).mpr (hroot u hu)))
  have hB1 : ([0, 1, c, 1 + c, c / (1 + c), 1 / c, c ^ 2] : List F).toFinset.card ≤ 7 :=
    (List.toFinset_card_le _).trans (by simp)
  have hB2 : (X ^ 2 - Polynomial.C c : F[X]).roots.toFinset.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_X_pow_sub_C.le)
  have hG : (fpPoly c (c ^ (m + 1)) (m + 1)).roots.toFinset.card ≤ 2 * (m + 1) + 4 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (fpPoly_natDegree_le _ _ _))
  have hle := card_le_card hsub
  rw [card_univ] at hle
  have hu1 := card_union_le (([0, 1, c, 1 + c, c / (1 + c), 1 / c, c ^ 2] : List F).toFinset)
    ((X ^ 2 - Polynomial.C c).roots.toFinset)
  have hu2 := card_union_le (([0, 1, c, 1 + c, c / (1 + c), 1 / c, c ^ 2] : List F).toFinset ∪
    (X ^ 2 - Polynomial.C c).roots.toFinset) (fpPoly c (c ^ (m + 1)) (m + 1)).roots.toFinset
  omega

end NMDSFourDesigns.Formal
