import CodingTheoryLib.research.NMDSFourDesigns.FiveSets

/-!
# Proposition 4.3(1)(2): `D_σ` and `D_4` share no block, and their union is a `4`-design

(1) Suppose `B` is a block of both. Moving three of its points to `∞, 0, 1` (`PGL(2,q)` is
`3`-transitive and preserves both `D_τ`), `B = {∞, 0, 1, c, u, v}`. The `D_4` condition is
`e₂(1, c, u, v) = N + vD = 0` with `N = c + u + cu`, `D = 1 + c + u` (`prop_4_1_2`, `prop_4_1_tau4`),
and the `D_σ` condition is `F(c, u, C, U) = 0` with `C = c^σ`, `U = u^σ` (the twelve-term `F`, as in
`Differ.lean`). Applying `t ↦ t^σ` gives `F(C, U, c², u²) = 0` (`σ² ≡ 2`). As polynomials in `U`
these are `a₂U² + a₁U + a₀` and `(r₂U² + r₁U + r₀)²`; eliminating `U` from the two quadratics gives
`u(1+u)(c+u) D N ε α δ² · C(C+1)(C+c)²(C+c²)(C²+C+1) = 0` with `ε = 1 + cu`, `α = c² + u`,
`δ = c + u²` (`dj_core`; the identities hold over `F_2`, the integer discrepancies are multiples of
`2 = 0`). Every factor is nonzero: `ε, α, δ` are `(v + 1)D, (v + c)D, (v + u)D`, `c ∉ F_2`, and
`X² + X + 1` has no root since `[F : F_2]` is odd.

(2) Through a `4`-set `T`, a `5`-set lies in at most one block of each design (Proposition 3.4(1)),
so the blocks through `T` pair up the points outside `T` that are not unpaired: `q - 3 = 2N₆ + N₅`
(equation (3), also for `τ = 4`). Proposition 3.5 gives `N₅ = 5` for `D_σ`, and Theorem 4.5(2) shows
that `D_4` has the same unpaired points. Hence `(q - 8)/2` blocks through `T` in each design and, by
(1), `q - 8` in the union; a `5`-set lies in no block of either design or in one block of each.
-/

namespace NMDSFourDesigns.Formal

open Finset Matrix

section Disjoint

set_option linter.unusedSectionVars false

/-! ## Copies of the determinant computations of `Differ.lean` -/

private theorem dj_det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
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

/-- The twelve-term polynomial `F(c, u, C, U)` (the same as `fp` in `Differ.lean`). -/
private def djF {R : Type*} [CommRing R] (c u C U : R) : R :=
  c ^ 4 * u ^ 2 * C + c ^ 4 * u ^ 2 * U ^ 2 + c ^ 4 * C * U ^ 2 + c ^ 4 * U +
    c ^ 2 * u ^ 4 * C ^ 2 + c ^ 2 * u ^ 4 * U + c ^ 2 * C ^ 2 * U + c ^ 2 * U ^ 2 +
    u ^ 4 * C ^ 2 * U + u ^ 4 * C + u ^ 2 * C ^ 2 + u ^ 2 * C * U ^ 2

private theorem dj_det_scaled {F : Type*} [Field F] [CharP F 2] (c u C U : F) :
    (!![1, 1, 1, 1; c, c ^ 2, C, c * C; u, u ^ 2, U, u * U;
      (c + u + c * u) * (1 + c + u) * (1 + C + U), (c + u + c * u) ^ 2 * (1 + C + U),
      (C + U + C * U) * (1 + c + u) ^ 2, (C + U + C * U) * (c + u + c * u) * (1 + c + u)] :
        Matrix (Fin 4) (Fin 4) F).det = djF c u C U := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [dj_det_fin_four]
  simp
  unfold djF
  linear_combination (-C^2*U*c^3*u + C^2*U*c^2*u^3 - C^2*U*u^4 + C^2*c^3*u^2 - C^2*c^2*u^4
    - C^2*c^2*u - C*U^2*c^3*u^2 + C*U^2*c*u^3 - C*U^2*u^2 - C*c^4*u^2 + C*c^3*u - C*c*u^2
    - U^2*c^2*u^3 - U^2*c^2 + U^2*c*u^2 - U*c^4 + U*c^2*u - U*c*u^3) * h2

/-- From `det_σ(1, c, u, v) = 0` with `v (1 + c + u) = c + u + c u` to `F(c, u, c^σ, u^σ) = 0`,
for an additive power `σ = m + 1`. -/
private theorem dj_fp_eq_zero_of_det {F : Type*} [Field F] [CharP F 2] (m : ℕ)
    (hfrob : ∀ a b : F, (a + b) ^ (m + 1) = a ^ (m + 1) + b ^ (m + 1))
    (c u v D N : F) (hDdef : D = 1 + c + u) (hNdef : N = c + u + c * u) (hvD : v * D = N)
    (hdet : (Matrix.of fun i j => (![1, c, u, v] : Fin 4 → F) i ^
      ((![0, 1, m + 1 - 1, m + 1] : Fin 4 → ℕ) j)).det = 0) :
    djF c u (c ^ (m + 1)) (u ^ (m + 1)) = 0 := by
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
  rw [dj_det_scaled] at hscaled
  exact hscaled

/-! ## Elementary facts -/

private theorem dj_esymm_two {R : Type*} [CommRing R] (a b c d : R) :
    (univ.val.map (![a, b, c, d] : Fin 4 → R)).esymm 2 =
      a * b + a * c + a * d + b * c + b * d + c * d := by
  simp [Multiset.esymm, Fin.univ_val_map, List.ofFn_succ, Multiset.powersetCard_coe,
    List.sublistsLen, List.sublistsLenAux]
  ring

private theorem dj_injective_four {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a, b, c, d] : Fin 4 → α) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; revert h; simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
        hbc.symm, hbd.symm, hcd.symm])

private theorem dj_sixSet_eq {F : Type*} [Field F] [DecidableEq F] (a b c d : F) :
    insert none (insert (some 0) (univ.image fun i => some ((![a, b, c, d] : Fin 4 → F) i))) =
      ({none, some 0, some a, some b, some c, some d} : Finset (Option F)) := by
  ext y
  simp [Fin.exists_fin_succ, eq_comm (a := y)]

/-- `c² + c + 1 ≠ 0` when `|F| = 2^(2e+1)`: otherwise `c³ = 1 ≠ c`, but `3 ∤ |F| - 1`. -/
private theorem dj_sq_add_add_one_ne {F : Type*} [Field F] [Fintype F] (e : ℕ)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c : F} (hc1 : c ≠ 1) : c ^ 2 + c + 1 ≠ 0 := by
  intro h
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h
  have h3 : c ^ 3 = 1 := by linear_combination (c - 1) * h
  have hq1 : c ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc0
  have hm : (4 : ℕ) ^ e % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2e : (2 : ℕ) ^ (2 * e + 1) = 2 * 4 ^ e := by
    rw [pow_succ, pow_mul]
    norm_num [mul_comm]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F - 1 = 3 * k + 1 := by
    rw [hq, h2e]
    generalize (4 : ℕ) ^ e = m at hm
    exact ⟨(2 * m - 2) / 3, by omega⟩
  rw [hk, pow_succ, pow_mul, h3, one_pow, one_mul] at hq1
  exact hc1 hq1

/-- In characteristic `2`, `x + y = 0` iff `x = y`. -/
private theorem dj_add_ne_zero {F : Type*} [Field F] [CharP F 2] {x y : F} (h : x ≠ y) :
    x + y ≠ 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  intro h'
  exact h (by linear_combination h' - y * h2)

/-- Applying `t ↦ t^σ` to `F(c, u, c^σ, u^σ) = 0`, with `(t^σ)^σ = t²`. -/
private theorem dj_frob {F : Type*} [Field F] [CharP F 2] (e : ℕ) (c u : F)
    (hc : (c ^ 2 ^ (e + 1)) ^ 2 ^ (e + 1) = c ^ 2) (hu : (u ^ 2 ^ (e + 1)) ^ 2 ^ (e + 1) = u ^ 2)
    (h : djF c u (c ^ 2 ^ (e + 1)) (u ^ 2 ^ (e + 1)) = 0) :
    djF (c ^ 2 ^ (e + 1)) (u ^ 2 ^ (e + 1)) (c ^ 2) (u ^ 2) = 0 := by
  have h' := congrArg (iterateFrobenius F 2 (e + 1)) h
  simp only [djF, map_add, map_mul, map_pow, map_zero, iterateFrobenius_def] at h'
  rw [hc, hu] at h'
  unfold djF
  linear_combination h'

/-- A `6`-set through `∞`, `0`, `1` is `{∞, 0, 1, c, u, v}` with `c, u, v ∉ {0, 1}` distinct. -/
private theorem dj_six_normal {F : Type*} [Field F] [DecidableEq F] (B : Finset (Option F))
    (hB : B.card = 6) (hN : none ∈ B) (h0 : some 0 ∈ B) (h1 : some 1 ∈ B) :
    ∃ c u v : F, c ≠ 0 ∧ c ≠ 1 ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c ∧ v ≠ 0 ∧ v ≠ 1 ∧ v ≠ c ∧ v ≠ u ∧
      B = {none, some 0, some 1, some c, some u, some v} := by
  have hsub3 : ({none, some 0, some 1} : Finset (Option F)) ⊆ B := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hN
    · exact h0
    · exact h1
  have h3 : ({none, some 0, some 1} : Finset (Option F)).card = 3 := by simp
  have hR : (B \ {none, some 0, some 1}).card = 3 := by
    rw [card_sdiff_of_subset hsub3, hB, h3]
  obtain ⟨a, b, d, hab, had, hbd, hReq⟩ := card_eq_three.1 hR
  have ha : a ∈ B \ {none, some 0, some 1} := by rw [hReq]; simp
  have hb : b ∈ B \ {none, some 0, some 1} := by rw [hReq]; simp
  have hd : d ∈ B \ {none, some 0, some 1} := by rw [hReq]; simp
  rw [mem_sdiff] at ha hb hd
  obtain ⟨haB, haT⟩ := ha
  obtain ⟨hbB, hbT⟩ := hb
  obtain ⟨hdB, hdT⟩ := hd
  rcases a with _ | c
  · simp at haT
  rcases b with _ | u
  · simp at hbT
  rcases d with _ | v
  · simp at hdT
  simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or,
    not_or] at haT hbT hdT
  have hcu : u ≠ c := fun h => hab (by rw [h])
  have hcv : v ≠ c := fun h => had (by rw [h])
  have huv : v ≠ u := fun h => hbd (by rw [h])
  refine ⟨c, u, v, haT.1, haT.2, hbT.1, hbT.2, hcu, hdT.1, hdT.2, hcv, huv, ?_⟩
  ext w
  constructor
  · intro hw
    by_cases hw3 : w ∈ ({none, some 0, some 1} : Finset (Option F))
    · simp only [mem_insert, mem_singleton] at hw3 ⊢
      tauto
    · have : w ∈ B \ {none, some 0, some 1} := mem_sdiff.2 ⟨hw, hw3⟩
      rw [hReq] at this
      simp only [mem_insert, mem_singleton] at this ⊢
      tauto
  · intro hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hN
    · exact h0
    · exact h1
    · exact haB
    · exact hbB
    · exact hdB

set_option maxHeartbeats 800000 in
/-- The elimination of Proposition 4.3(1): from `F(c,u,C,U) = 0` and `F(C,U,c²,u²) = 0`. -/
private theorem dj_core {F : Type*} [Field F] [CharP F 2] (c u C U : F)
    (hE1 : djF c u C U = 0) (hE2 : djF C U (c ^ 2) (u ^ 2) = 0)
    (hu : u ≠ 0) (hC : C ≠ 0) (hU : U ≠ 0) (hδ : c + u ^ 2 ≠ 0) :
    (1 + u) * (c + u) * (1 + c + u) * (c + u + c * u) * (1 + c * u) * (c ^ 2 + u) *
      (C + 1) * (C + c) ^ 2 * (C + c ^ 2) * (C ^ 2 + C + 1) = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  unfold djF at hE1 hE2
  have hf : (C*(c^2+u)^2 + c^2*(1+c*u)^2)*U^2 + ((c+u^2)^2*(C+c)^2)*U + (u^2*C*(C*(1+c*u)^2 + (c^2+u)^2)) = 0 := by
    linear_combination hE1 + (c^3*u^2*U + c^3*u*U^2 + c^3*C*U + c^2*u^3*C + 2*c^2*u^2*C*U + c^2*u*C*U^2 + c*u^4*C*U +
      c*u^3*C^2 + c*u^2*C^2*U) * h2
  have hg2 : ((C*(c^2+u) + c*(1+c*u))*U^2 + ((c+u^2)*(C^2+c))*U + (u*C*(C*(1+c*u) + (c^2+u)))) ^ 2 = 0 := by
    linear_combination hE2 + (c^4*u^2*C*U^2 + c^4*u*C^2*U^2 + c^4*u*C*U^4 + c^4*u*C*U + c^4*u*U^3 + c^4*C*U^3 +
      c^3*u^3*C^3 + c^3*u^3*C^2*U^2 + c^3*u^3*C*U + c^3*u^3*U^3 + c^3*u^2*C^3*U^2 +
      c^3*u^2*C^2*U + c^3*u^2*C*U^3 + c^3*u^2*U^2 + c^3*u*C^3*U + c^3*u*C^2*U^3 + c^3*u*C*U^2 +
      c^3*u*U^4 + c^3*C^3*U^3 + c^3*C^2*U^2 + c^3*C*U^4 + c^3*U^3 + c^2*u^4*C^2*U +
      c^2*u^3*C^3*U + c^2*u^3*C^2*U^3 + c^2*u^3*C^2 + c^2*u^3*C*U^2 + c^2*u^2*C^4*U +
      c^2*u^2*C^3*U^3 + c^2*u^2*C^3 + 6*c^2*u^2*C^2*U^2 + c^2*u^2*C*U^4 + c^2*u^2*C*U +
      c^2*u^2*U^3 + c^2*u*C^3*U^2 + c^2*u*C^2*U^4 + c^2*u*C^2*U + c^2*u*C*U^3 + c^2*C^2*U^3 +
      c*u^4*C^4*U + c*u^4*C^3 + c*u^4*C^2*U^2 + c*u^4*C*U + c*u^3*C^4 + c*u^3*C^3*U^2 +
      c*u^3*C^2*U + c*u^3*C*U^3 + c*u^2*C^4*U^2 + c*u^2*C^3*U + c*u^2*C^2*U^3 + c*u^2*C*U^2 +
      c*u*C^4*U + c*u*C^3*U^3 + c*u*C^2*U^2 + c*u*C*U^4 + u^4*C^3*U + u^3*C^4*U + u^3*C^3*U^3 +
      u^3*C^3 + u^3*C^2*U^2 + u^2*C^3*U^2) * h2
  have hg : (C*(c^2+u) + c*(1+c*u))*U^2 + ((c+u^2)*(C^2+c))*U + (u*C*(C*(1+c*u) + (c^2+u))) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hg2
  have h1 : (c + u^2) * ((c^5*u^2 + c^5*u + c^4*u^3 + c^4*u^2*C^2 + c^4*u^2*C + c^4*C^3 + c^4 + c^3*u^2 + c^3*u*C^2
      + c^3*u*C + c^3*C^3 + c^3 + c^2*u^3*C^2 + c^2*u^3*C + c^2*u^2*C^3 + c*u^2*C^2 + c*u^2*C +
      c*u*C^3 + u^3*C^3 + u^2*C^3) * U + C * u * (c^5*u*C + c^5*C + c^4*u^2*C + c^4*u*C^2 + c^4*u + c^3*u*C + c^3*C^2 + c^3 + c^2*u^2*C^2 +
      c^2*u^2 + c^2*u*C + c*u*C^2 + c*u + c*C + u^2*C + u*C)) = 0 := by
    linear_combination (C*(c^2+u) + c*(1+c*u)) * hf + (C*(c^2+u)^2 + c^2*(1+c*u)^2) * hg - (c^6*u^3*C + c^6*u^3*U^2 + c^6*u^2*C*U^2 + c^6*u*C*U^2 + c^6*C^2*U^2 + c^6*C*U -
      c^5*u^3*C^2 + c^5*u^2*C*U + c^5*u^2*C + 3*c^5*u^2*U^2 + 2*c^5*u*C*U^2 + c^5*u*C*U +
      c^5*u*U + c^5*C^2*U + c^5*C*U^2 + c^4*u^4*C + 3*c^4*u^3*C^2 + c^4*u^3*C*U^2 +
      2*c^4*u^3*C*U + c^4*u^3*U + 2*c^4*u^2*C^2*U + c^4*u^2*C^2 + 2*c^4*u^2*C*U^2 +
      3*c^4*u*C^2*U^2 + c^4*u*C^2*U + c^4*u*C*U + 3*c^4*u*U^2 + c^4*C*U^2 + c^4*C*U +
      c^3*u^5*C*U + c^3*u^4*C^2*U + c^3*u^4*C^2 + c^3*u^3*C^3 + c^3*u^3*C^2*U + c^3*u^3*C*U +
      c^3*u^3*C + c^3*u^2*C^2 + 2*c^3*u^2*C*U^2 + 2*c^3*u^2*C*U + c^3*u*C^3*U + c^3*u*C^2*U +
      2*c^3*u*C*U^2 + c^3*C^2*U + c^3*U^2 + c^2*u^4*C^2 + c^2*u^4*C*U + c^2*u^3*C^3*U +
      2*c^2*u^3*C^2*U + 3*c^2*u^3*C^2 + c^2*u^3*C*U^2 + c^2*u^2*C^3 + 3*c^2*u^2*C^2*U^2 +
      c^2*u^2*C^2*U + c^2*u*C*U^2 + c*u^5*C^2*U + c*u^4*C^3 - c*u^3*C^2 + c*u^2*C*U^2 + u^3*C^3
      + u^3*C^2*U^2) * h2
  have h1' : (c^5*u^2 + c^5*u + c^4*u^3 + c^4*u^2*C^2 + c^4*u^2*C + c^4*C^3 + c^4 + c^3*u^2 + c^3*u*C^2
      + c^3*u*C + c^3*C^3 + c^3 + c^2*u^3*C^2 + c^2*u^3*C + c^2*u^2*C^3 + c*u^2*C^2 + c*u^2*C +
      c*u*C^3 + u^3*C^3 + u^2*C^3) * U + C * u * (c^5*u*C + c^5*C + c^4*u^2*C + c^4*u*C^2 + c^4*u + c^3*u*C + c^3*C^2 + c^3 + c^2*u^2*C^2 +
      c^2*u^2 + c^2*u*C + c*u*C^2 + c*u + c*C + u^2*C + u*C) = 0 :=
    (mul_eq_zero.1 h1).resolve_left hδ
  have h3 : C * u * (c + u^2) * U * ((c^5*u*C + c^5*C + c^4*u^2*C + c^4*u*C^2 + c^4*u + c^3*u*C + c^3*C^2 + c^3 + c^2*u^2*C^2 +
      c^2*u^2 + c^2*u*C + c*u*C^2 + c*u + c*C + u^2*C + u*C) * U + (c^5*u + c^5 + c^4*u^2 + c^4*u*C^2 + c^4*u*C + c^3*u + c^3*C^2 + c^3*C + c^2*u^3*C^3 +
      c^2*u^3 + c^2*u^2*C^2 + c^2*u^2*C + c^2*u*C^3 + c*u^3*C^3 + c*u^3 + c*u*C^2 + c*u*C +
      c*C^3 + u^2*C^3 + u*C^3)) = 0 := by
    linear_combination (u*C*(C*(1+c*u) + (c^2+u))) * hf + (u^2*C*(C*(1+c*u)^2 + (c^2+u)^2)) * hg - (c^6*u^3*C^2 + c^6*u^3*C*U^2 + c^5*u^4*C^3 - c^5*u^3*C^2*U^2 + c^5*u^2*C*U^2 + c^5*u*C^2*U
      + c^4*u^5*C^3 + c^4*u^4*C^2*U + 3*c^4*u^4*C^2 + c^4*u^4*C*U^2 + c^4*u^3*C^3 +
      3*c^4*u^3*C^2*U^2 + 2*c^4*u^3*C^2*U + c^4*u^3*C*U + c^4*u^2*C^3*U + c^4*u^2*C^2*U^2 +
      c^3*u^6*C^4 + c^3*u^6*C^2*U + 2*c^3*u^5*C^3 + c^3*u^5*C^2*U + c^3*u^5*C*U +
      2*c^3*u^4*C^3*U + 2*c^3*u^4*C^3 + c^3*u^4*C^2*U^2 + c^3*u^3*C^3*U^2 + c^3*u^3*C^3*U +
      c^3*u^3*C^2*U + c^3*u^3*C*U^2 + c^3*u^2*C^2*U^2 + c^3*u^2*C^2*U + c^3*u*C^3*U +
      c^2*u^6*C^3*U + c^2*u^6*C^3 + 3*c^2*u^5*C^4 + c^2*u^5*C^3*U + c^2*u^5*C^2*U +
      3*c^2*u^5*C^2 + 2*c^2*u^4*C^3 + c^2*u^4*C^2*U^2 + 2*c^2*u^4*C^2*U + c^2*u^3*C^4*U +
      2*c^2*u^3*C^3*U + c^2*u^3*C^3 + 3*c^2*u^3*C^2*U^2 + c^2*u^2*C^3*U^2 + c*u^6*C^3 +
      c*u^6*C^2*U + c*u^5*C^4*U + c*u^5*C^3*U + 2*c*u^5*C^3 + 3*c*u^4*C^4 + c*u^4*C^3*U^2 +
      c*u^4*C^3*U - c*u^3*C^2*U^2 + u^6*C^3*U + u^6*C^2 + u^5*C^3 + u^4*C^3 + u^3*C^4 +
      u^3*C^3*U^2) * h2
  have h3' : (c^5*u*C + c^5*C + c^4*u^2*C + c^4*u*C^2 + c^4*u + c^3*u*C + c^3*C^2 + c^3 + c^2*u^2*C^2 +
      c^2*u^2 + c^2*u*C + c*u*C^2 + c*u + c*C + u^2*C + u*C) * U + (c^5*u + c^5 + c^4*u^2 + c^4*u*C^2 + c^4*u*C + c^3*u + c^3*C^2 + c^3*C + c^2*u^3*C^3 +
      c^2*u^3 + c^2*u^2*C^2 + c^2*u^2*C + c^2*u*C^3 + c*u^3*C^3 + c*u^3 + c*u*C^2 + c*u*C +
      c*C^3 + u^2*C^3 + u*C^3) = 0 :=
    (mul_eq_zero.1 h3).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hC hu) hδ) hU)
  linear_combination (c^5*u*C + c^5*C + c^4*u^2*C + c^4*u*C^2 + c^4*u + c^3*u*C + c^3*C^2 + c^3 + c^2*u^2*C^2 +
    c^2*u^2 + c^2*u*C + c*u*C^2 + c*u + c*C + u^2*C + u*C) * h1' + (c^5*u^2 + c^5*u + c^4*u^3 + c^4*u^2*C^2 + c^4*u^2*C + c^4*C^3 + c^4 + c^3*u^2 + c^3*u*C^2 +
    c^3*u*C + c^3*C^3 + c^3 + c^2*u^3*C^2 + c^2*u^3*C + c^2*u^2*C^3 + c*u^2*C^2 + c*u^2*C +
    c*u*C^3 + u^3*C^3 + u^2*C^3) * h3' - (-(c^10*u^3*C^2) + c^10*u^3*C*U - c^10*u^3*C - 2*c^10*u^2*C^2 + 2*c^10*u^2*C*U - 2*c^10*u^2*C
    - c^10*u*C^2 + c^10*u*C*U - c^10*u*C - 2*c^9*u^4*C^2 + 2*c^9*u^4*C*U - 2*c^9*u^4*C +
    c^9*u^3*C^3*U - 4*c^9*u^3*C^3 + 2*c^9*u^3*C^2*U - 6*c^9*u^3*C^2 + 2*c^9*u^3*C*U -
    6*c^9*u^3*C + c^9*u^3*U - 2*c^9*u^3 - c^9*u^2*C^4 + c^9*u^2*C^3*U - 7*c^9*u^2*C^3 +
    2*c^9*u^2*C^2*U - 8*c^9*u^2*C^2 - 7*c^9*u^2*C + c^9*u^2*U - 3*c^9*u^2 + c^9*u*C^4*U -
    c^9*u*C^4 - 3*c^9*u*C^3 - 5*c^9*u*C^2 + c^9*u*C*U - 4*c^9*u*C - c^9*u + c^9*C^4*U - c^9*C^2
    + c^9*C*U - c^9*C - c^8*u^5*C^2 + c^8*u^5*C*U - c^8*u^5*C - c^8*u^4*C^4 + c^8*u^4*C^3*U -
    7*c^8*u^4*C^3 + 2*c^8*u^4*C^2*U - 8*c^8*u^4*C^2 - 7*c^8*u^4*C + c^8*u^4*U - 3*c^8*u^4 +
    c^8*u^3*C^4*U - 7*c^8*u^3*C^4 + c^8*u^3*C^3*U - 16*c^8*u^3*C^3 + c^8*u^3*C^2*U -
    23*c^8*u^3*C^2 + 3*c^8*u^3*C*U - 16*c^8*u^3*C - 4*c^8*u^3 - c^8*u^2*C^5 + c^8*u^2*C^4*U -
    8*c^8*u^2*C^4 + c^8*u^2*C^3*U - 19*c^8*u^2*C^3 + 2*c^8*u^2*C^2*U - 22*c^8*u^2*C^2 +
    3*c^8*u^2*C*U - 15*c^8*u^2*C + c^8*u^2*U - 3*c^8*u^2 + c^8*u*C^5*U + c^8*u*C^4*U -
    3*c^8*u*C^4 + 2*c^8*u*C^3*U - 10*c^8*u*C^3 + 3*c^8*u*C^2*U - 10*c^8*u*C^2 + c^8*u*C*U -
    7*c^8*u*C + 2*c^8*u*U - 2*c^8*u + c^8*C^4*U - c^8*C^4 - 2*c^8*C^3 - 3*c^8*C^2 + c^8*C*U -
    2*c^8*C - c^7*u^5*C^4 - 3*c^7*u^5*C^3 - 5*c^7*u^5*C^2 - 4*c^7*u^5*C - c^7*u^5 - c^7*u^4*C^5
    - 8*c^7*u^4*C^4 + c^7*u^4*C^3*U - 19*c^7*u^4*C^3 + 2*c^7*u^4*C^2*U - 22*c^7*u^4*C^2 +
    2*c^7*u^4*C*U - 15*c^7*u^4*C + c^7*u^4*U - 3*c^7*u^4 - 4*c^7*u^3*C^5 + c^7*u^3*C^4*U -
    18*c^7*u^3*C^4 + 3*c^7*u^3*C^3*U - 38*c^7*u^3*C^3 + 6*c^7*u^3*C^2*U - 36*c^7*u^3*C^2 +
    c^7*u^3*C*U - 22*c^7*u^3*C + 3*c^7*u^3*U - 6*c^7*u^3 - 4*c^7*u^2*C^5 + 4*c^7*u^2*C^4*U -
    21*c^7*u^2*C^4 + 2*c^7*u^2*C^3*U - 32*c^7*u^2*C^3 + 2*c^7*u^2*C^2*U - 37*c^7*u^2*C^2 +
    4*c^7*u^2*C*U - 20*c^7*u^2*C - 4*c^7*u^2 + c^7*u*C^5*U - 2*c^7*u*C^5 + c^7*u*C^4*U -
    11*c^7*u*C^4 + c^7*u*C^3*U - 19*c^7*u*C^3 + c^7*u*C^2*U - 18*c^7*u*C^2 + c^7*u*C*U -
    9*c^7*u*C + c^7*u*U - c^7*u + c^7*C^5*U - 2*c^7*C^4 + c^7*C^3*U - 4*c^7*C^3 + c^7*C^2*U -
    3*c^7*C^2 - c^7*C + c^7*U - c^6*u^6*C^2 - c^6*u^6*C - 3*c^6*u^5*C^4 + c^6*u^5*C^3*U -
    10*c^6*u^5*C^3 + 2*c^6*u^5*C^2*U - 10*c^6*u^5*C^2 - 7*c^6*u^5*C + c^6*u^5*U - 2*c^6*u^5 -
    4*c^6*u^4*C^5 + 3*c^6*u^4*C^4*U - 21*c^6*u^4*C^4 + 2*c^6*u^4*C^3*U - 32*c^6*u^4*C^3 +
    2*c^6*u^4*C^2*U - 37*c^6*u^4*C^2 + 3*c^6*u^4*C*U - 20*c^6*u^4*C - 4*c^6*u^4 + c^6*u^3*C^5*U
    - 11*c^6*u^3*C^5 - 37*c^6*u^3*C^4 + 3*c^6*u^3*C^3*U - 60*c^6*u^3*C^3 + 3*c^6*u^3*C^2*U -
    52*c^6*u^3*C^2 + c^6*u^3*C*U - 26*c^6*u^3*C + c^6*u^3*U - 4*c^6*u^3 - c^6*u^2*C^6 +
    c^6*u^2*C^5*U - 12*c^6*u^2*C^5 + c^6*u^2*C^4*U - 34*c^6*u^2*C^4 + 3*c^6*u^2*C^3*U -
    50*c^6*u^2*C^3 + 5*c^6*u^2*C^2*U - 39*c^6*u^2*C^2 + c^6*u^2*C*U - 17*c^6*u^2*C + 3*c^6*u^2*U
    - 3*c^6*u^2 - 6*c^6*u*C^5 + 4*c^6*u*C^4*U - 17*c^6*u*C^4 + c^6*u*C^3*U - 18*c^6*u*C^3 +
    c^6*u*C^2*U - 17*c^6*u*C^2 + 4*c^6*u*C*U - 6*c^6*u*C + c^6*C^5*U - c^6*C^5 - 3*c^6*C^4 +
    c^6*C^3*U - 4*c^6*C^3 + c^6*C^2*U - 2*c^6*C^2 + c^6*U - c^5*u^6*C^4 - 2*c^5*u^6*C^3 -
    3*c^5*u^6*C^2 - 2*c^5*u^6*C - 2*c^5*u^5*C^5 - 11*c^5*u^5*C^4 - 19*c^5*u^5*C^3 -
    18*c^5*u^5*C^2 - 9*c^5*u^5*C - c^5*u^5 - c^5*u^4*C^6 - 12*c^5*u^4*C^5 + c^5*u^4*C^4*U -
    34*c^5*u^4*C^4 + 2*c^5*u^4*C^3*U - 50*c^5*u^4*C^3 + 4*c^5*u^4*C^2*U - 39*c^5*u^4*C^2 +
    c^5*u^4*C*U - 17*c^5*u^4*C + 2*c^5*u^4*U - 3*c^5*u^4 - 2*c^5*u^3*C^6 - 20*c^5*u^3*C^5 +
    8*c^5*u^3*C^4*U - 52*c^5*u^3*C^4 + 4*c^5*u^3*C^3*U - 52*c^5*u^3*C^3 + 4*c^5*u^3*C^2*U -
    52*c^5*u^3*C^2 + 8*c^5*u^3*C*U - 20*c^5*u^3*C - 2*c^5*u^3 - 3*c^5*u^2*C^6 + 3*c^5*u^2*C^5*U
    - 17*c^5*u^2*C^5 + c^5*u^2*C^4*U - 39*c^5*u^2*C^4 + 5*c^5*u^2*C^3*U - 50*c^5*u^2*C^3 +
    3*c^5*u^2*C^2*U - 34*c^5*u^2*C^2 + c^5*u^2*C*U - 12*c^5*u^2*C + c^5*u^2*U - c^5*u^2 -
    c^5*u*C^6 + c^5*u*C^5*U - 9*c^5*u*C^5 + c^5*u*C^4*U - 18*c^5*u*C^4 + c^5*u*C^3*U -
    19*c^5*u*C^3 + c^5*u*C^2*U - 11*c^5*u*C^2 + c^5*u*C*U - 2*c^5*u*C + c^5*u*U - 2*c^5*C^5 +
    c^5*C^4*U - 3*c^5*C^4 - 2*c^5*C^3 - c^5*C^2 + c^5*C*U - 2*c^4*u^6*C^4 - 4*c^4*u^6*C^3 -
    3*c^4*u^6*C^2 - c^4*u^6*C - 6*c^4*u^5*C^5 + 2*c^4*u^5*C^4*U - 17*c^4*u^5*C^4 + c^4*u^5*C^3*U
    - 18*c^4*u^5*C^3 + c^4*u^5*C^2*U - 17*c^4*u^5*C^2 + 2*c^4*u^5*C*U - 6*c^4*u^5*C -
    3*c^4*u^4*C^6 + 2*c^4*u^4*C^5*U - 17*c^4*u^4*C^5 + c^4*u^4*C^4*U - 39*c^4*u^4*C^4 +
    4*c^4*u^4*C^3*U - 50*c^4*u^4*C^3 + 2*c^4*u^4*C^2*U - 34*c^4*u^4*C^2 + c^4*u^4*C*U -
    12*c^4*u^4*C - c^4*u^4 - 4*c^4*u^3*C^6 + c^4*u^3*C^5*U - 26*c^4*u^3*C^5 + c^4*u^3*C^4*U -
    52*c^4*u^3*C^4 + 3*c^4*u^3*C^3*U - 60*c^4*u^3*C^3 + 3*c^4*u^3*C^2*U - 37*c^4*u^3*C^2 -
    11*c^4*u^3*C + c^4*u^3*U - 4*c^4*u^2*C^6 - 20*c^4*u^2*C^5 + 4*c^4*u^2*C^4*U - 37*c^4*u^2*C^4
    + 2*c^4*u^2*C^3*U - 32*c^4*u^2*C^3 + 2*c^4*u^2*C^2*U - 21*c^4*u^2*C^2 + 4*c^4*u^2*C*U -
    4*c^4*u^2*C - 2*c^4*u*C^6 + 2*c^4*u*C^5*U - 7*c^4*u*C^5 + c^4*u*C^4*U - 10*c^4*u*C^4 +
    3*c^4*u*C^3*U - 10*c^4*u*C^3 + 2*c^4*u*C^2*U - 3*c^4*u*C^2 + c^4*u*C*U + c^4*u*U - c^4*C^5 +
    c^4*C^4*U - c^4*C^4 + c^4*C*U - c^3*u^6*C^5 - 3*c^3*u^6*C^4 - 4*c^3*u^6*C^3 - 2*c^3*u^6*C^2
    - c^3*u^5*C^6 - 9*c^3*u^5*C^5 - 18*c^3*u^5*C^4 - 19*c^3*u^5*C^3 - 11*c^3*u^5*C^2 -
    2*c^3*u^5*C - 4*c^3*u^4*C^6 - 20*c^3*u^4*C^5 + 3*c^3*u^4*C^4*U - 37*c^3*u^4*C^4 +
    2*c^3*u^4*C^3*U - 32*c^3*u^4*C^3 + 2*c^3*u^4*C^2*U - 21*c^3*u^4*C^2 + 3*c^3*u^4*C*U -
    4*c^3*u^4*C - 6*c^3*u^3*C^6 + 3*c^3*u^3*C^5*U - 22*c^3*u^3*C^5 + c^3*u^3*C^4*U -
    36*c^3*u^3*C^4 + 6*c^3*u^3*C^3*U - 38*c^3*u^3*C^3 + 3*c^3*u^3*C^2*U - 18*c^3*u^3*C^2 +
    c^3*u^3*C*U - 4*c^3*u^3*C - 3*c^3*u^2*C^6 + c^3*u^2*C^5*U - 15*c^3*u^2*C^5 + 3*c^3*u^2*C^4*U
    - 22*c^3*u^2*C^4 + 2*c^3*u^2*C^3*U - 19*c^3*u^2*C^3 + c^3*u^2*C^2*U - 8*c^3*u^2*C^2 +
    c^3*u^2*C*U - c^3*u^2*C - c^3*u*C^6 - 4*c^3*u*C^5 + c^3*u*C^4*U - 5*c^3*u*C^4 - 3*c^3*u*C^3
    - c^3*u*C^2 + c^3*u*C*U - 2*c^2*u^6*C^5 - 3*c^2*u^6*C^4 - 2*c^2*u^6*C^3 - c^2*u^6*C^2 -
    2*c^2*u^5*C^6 + c^2*u^5*C^5*U - 7*c^2*u^5*C^5 - 10*c^2*u^5*C^4 + 2*c^2*u^5*C^3*U -
    10*c^2*u^5*C^3 + c^2*u^5*C^2*U - 3*c^2*u^5*C^2 - 3*c^2*u^4*C^6 + c^2*u^4*C^5*U -
    15*c^2*u^4*C^5 + 2*c^2*u^4*C^4*U - 22*c^2*u^4*C^4 + 2*c^2*u^4*C^3*U - 19*c^2*u^4*C^3 +
    c^2*u^4*C^2*U - 8*c^2*u^4*C^2 - c^2*u^4*C - 4*c^2*u^3*C^6 - 16*c^2*u^3*C^5 + 3*c^2*u^3*C^4*U
    - 23*c^2*u^3*C^4 + c^2*u^3*C^3*U - 16*c^2*u^3*C^3 + c^2*u^3*C^2*U - 7*c^2*u^3*C^2 +
    c^2*u^3*C*U - 3*c^2*u^2*C^6 + c^2*u^2*C^5*U - 7*c^2*u^2*C^5 - 8*c^2*u^2*C^4 +
    2*c^2*u^2*C^3*U - 7*c^2*u^2*C^3 + c^2*u^2*C^2*U - c^2*u^2*C^2 - c^2*u*C^5 + c^2*u*C^4*U -
    c^2*u*C^4 - c*u^6*C^5 - c*u^6*C^4 - c*u^5*C^6 - 4*c*u^5*C^5 - 5*c*u^5*C^4 - 3*c*u^5*C^3 -
    c*u^5*C^2 - 3*c*u^4*C^6 + c*u^4*C^5*U - 7*c*u^4*C^5 - 8*c*u^4*C^4 + 2*c*u^4*C^3*U -
    7*c*u^4*C^3 + c*u^4*C^2*U - c*u^4*C^2 - 2*c*u^3*C^6 + c*u^3*C^5*U - 6*c*u^3*C^5 +
    2*c*u^3*C^4*U - 6*c*u^3*C^4 + 2*c*u^3*C^3*U - 4*c*u^3*C^3 + c*u^3*C^2*U - 2*c*u^2*C^5 +
    2*c*u^2*C^4*U - 2*c*u^2*C^4 - u^5*C^5 + u^5*C^4*U - u^5*C^4 - 2*u^4*C^5 + 2*u^4*C^4*U -
    2*u^4*C^4 - u^3*C^5 + u^3*C^4*U - u^3*C^4) * h2

/-! ## A normalized common block -/

/-- `{∞, 0, 1, c, u, v}` is not a block of both `D_σ` and `D_4`. -/
private theorem dj_normal {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ)
    (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c u v : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (huc : u ≠ c) (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hvc : v ≠ c)
    (hvu : v ≠ u)
    (hσ : ({none, some 0, some 1, some c, some u, some v} : Finset (Option F)) ∈
      dependentSixSets (2 ^ (e + 1)))
    (h4 : ({none, some 0, some 1, some c, some u, some v} : Finset (Option F)) ∈
      dependentSixSets 4) : False := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hx : Function.Injective (![1, c, u, v] : Fin 4 → F) :=
    dj_injective_four (Ne.symm hc1) (Ne.symm hu1) (Ne.symm hv1) (Ne.symm huc) (Ne.symm hvc)
      (Ne.symm hvu)
  have hx0 : ∀ i, (![1, c, u, v] : Fin 4 → F) i ≠ 0 := by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact hc0
    · exact hu0
    · exact hv0
  rw [← dj_sixSet_eq (1 : F) c u v] at hσ h4
  -- the `D_4` condition: `v (1 + c + u) = c + u + c u`
  have hdet4 := (prop_4_1_2 (F := F) 4 le_rfl _ hx hx0).1 ((mem_dependentSixSets 4 _).1 h4).2
  simp only [Nat.reduceSub] at hdet4
  rw [(prop_4_1_tau4 (0 : Fin 6 → F) _).2, mul_eq_zero,
    or_iff_right ((Matrix.det_vandermonde_ne_zero_iff).2 hx), dj_esymm_two] at hdet4
  have hvD : v * (1 + c + u) = c + u + c * u := by
    linear_combination hdet4 - (c + u + c * u) * h2
  -- the `D_σ` condition: `F(c, u, c^σ, u^σ) = 0`
  have hσ4 : 4 ≤ 2 ^ (e + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (e + 1) = m + 1 := ⟨2 ^ (e + 1) - 1, by omega⟩
  have hfrob : ∀ a b : F, (a + b) ^ (m + 1) = a ^ (m + 1) + b ^ (m + 1) := by
    intro a b
    rw [← hm]
    exact add_pow_char_pow a b 2 (e + 1)
  have hdetσ := (prop_4_1_2 (F := F) (2 ^ (e + 1)) hσ4 _ hx hx0).1
    ((mem_dependentSixSets _ _).1 hσ).2
  rw [hm] at hdetσ
  have hE1 := dj_fp_eq_zero_of_det m hfrob c u v (1 + c + u) (c + u + c * u) rfl rfl hvD hdetσ
  rw [← hm] at hE1
  have hσσ : ∀ t : F, (t ^ 2 ^ (e + 1)) ^ 2 ^ (e + 1) = t ^ 2 := fun t =>
    ((lem_2_5_field e he hq).1 t).2.2
  have hE2 := dj_frob e c u (hσσ c) (hσσ u) hE1
  obtain ⟨C, hC⟩ : ∃ C, C = c ^ 2 ^ (e + 1) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = u ^ 2 ^ (e + 1) := ⟨_, rfl⟩
  have hCC : C ^ 2 ^ (e + 1) = c ^ 2 := by rw [hC]; exact hσσ c
  rw [← hC, ← hU] at hE1 hE2
  -- nonvanishing of the factors
  have hD : 1 + c + u ≠ 0 := by
    intro hD0
    have hN0 : c + u + c * u = 0 := by rw [← hvD, hD0, mul_zero]
    exact dj_sq_add_add_one_ne e hq hc1 (by linear_combination (1 + c) * hD0 - hN0)
  have hN : c + u + c * u ≠ 0 := by
    rw [← hvD]
    exact mul_ne_zero hv0 hD
  have hε : 1 + c * u ≠ 0 := by
    have : (v + 1) * (1 + c + u) = 1 + c * u := by linear_combination hvD + (c + u) * h2
    rw [← this]
    exact mul_ne_zero (dj_add_ne_zero hv1) hD
  have hα : c ^ 2 + u ≠ 0 := by
    have : (v + c) * (1 + c + u) = c ^ 2 + u := by linear_combination hvD + (c + c * u) * h2
    rw [← this]
    exact mul_ne_zero (dj_add_ne_zero hvc) hD
  have hδ : c + u ^ 2 ≠ 0 := by
    have : (v + u) * (1 + c + u) = c + u ^ 2 := by linear_combination hvD + (u + c * u) * h2
    rw [← this]
    exact mul_ne_zero (dj_add_ne_zero hvu) hD
  have hC0 : C ≠ 0 := by rw [hC]; exact pow_ne_zero _ hc0
  have hU0 : U ≠ 0 := by rw [hU]; exact pow_ne_zero _ hu0
  have hC1 : C + 1 ≠ 0 := by
    intro h
    have hC1' : C = 1 := by linear_combination h - h2
    rw [hC1', one_pow] at hCC
    have hsq : (c + 1) ^ 2 = 0 := by linear_combination -hCC + (c + 1) * h2
    exact dj_add_ne_zero hc1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq)
  have hCc : C + c ≠ 0 := by
    intro h
    have hCc' : C = c := by linear_combination h - c * h2
    have h1' : c ^ 2 ^ (e + 1) = c := by rw [← hC, hCc']
    rw [hCc', h1'] at hCC
    have : c * (c - 1) = 0 := by linear_combination -hCC
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hc0 h0
    · exact hc1 (sub_eq_zero.1 h0)
  have hCc2 : C + c ^ 2 ≠ 0 := by
    intro h
    have hCc' : C = c ^ 2 := by linear_combination h - c ^ 2 * h2
    have h1' : c ^ 2 ^ (e + 1) = c ^ 2 := by rw [← hC, hCc']
    rw [hCc', ← pow_mul, mul_comm, pow_mul, h1'] at hCC
    have : c ^ 2 * (c + 1) ^ 2 = 0 := by linear_combination hCC + (c ^ 2 + c ^ 3) * h2
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hc0 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)
    · exact dj_add_ne_zero hc1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)
  have hCCC : C ^ 2 + C + 1 ≠ 0 := by
    refine dj_sq_add_add_one_ne e hq ?_
    intro h
    exact hC1 (by rw [h]; linear_combination h2)
  have hcore := dj_core c u C U hE1 hE2 hu0 hC0 hU0 hδ
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (dj_add_ne_zero (Ne.symm hu1)) (dj_add_ne_zero
    (Ne.symm huc))) hD) hN) hε) hα) hC1) (pow_ne_zero 2 hCc)) hCc2) hCCC hcore

/-- In a `5`-set through `T`, a point outside `T`: `T ∪ {w}` lies in a block iff `w` is not unpaired. -/
private theorem dj_unpaired_iff {F : Type*} [DecidableEq F] (D : Finset (Finset (Option F)))
    (T : Finset (Option F)) (w : Option F) :
    (∀ B ∈ D, T ⊆ B → w ∉ B) ↔ ¬ ∃ B ∈ D, insert w T ⊆ B := by
  constructor
  · rintro h ⟨B, hB, hsub⟩
    exact h B hB ((subset_insert w T).trans hsub) (hsub (mem_insert_self w T))
  · intro h B hB hTB hwB
    exact h ⟨B, hB, insert_subset hwB hTB⟩

end Disjoint

/-- Proposition 4.3(1): `D_σ` and `D_4` have no common block. -/
theorem prop_4_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    Disjoint (dependentSixSets (F := F) (2 ^ (e + 1))) (dependentSixSets 4) := by
  rw [Finset.disjoint_left]
  intro B hBσ hB4
  have hB6 : B.card = 6 := ((mem_dependentSixSets _ B).1 hBσ).1
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
    two_lt_card.1 (by rw [hB6]; norm_num : 2 < B.card)
  obtain ⟨π, hπ, hπx, hπy, hπz⟩ := exists_PGL2_to_none_zero_one hxy hxz hyz
  have hπ' := PGL2_le_PGammaL hπ
  have himg : ∀ τ j : ℕ, 2 ≤ j → τ = 2 ^ j → B ∈ dependentSixSets (F := F) τ →
      B.image π ∈ dependentSixSets (F := F) τ := by
    intro τ j hj hτ hB
    rw [mem_dependentSixSets] at hB ⊢
    exact ⟨by rw [card_image_of_injective _ π.injective, hB.1],
      dependent_image τ j hj hτ π hπ' B hB.2⟩
  have hσ := himg _ (e + 1) (by omega) rfl hBσ
  have h4 := himg 4 2 le_rfl (by norm_num) hB4
  have hcard : (B.image π).card = 6 := by rw [card_image_of_injective _ π.injective, hB6]
  obtain ⟨c, u, v, hc0, hc1, hu0, hu1, huc, hv0, hv1, hvc, hvu, hEq⟩ :=
    dj_six_normal (B.image π) hcard (hπx ▸ mem_image_of_mem π hx)
      (hπy ▸ mem_image_of_mem π hy) (hπz ▸ mem_image_of_mem π hz)
  rw [hEq] at hσ h4
  exact dj_normal e he hq hc0 hc1 hu0 hu1 huc hv0 hv1 hvc hvu hσ h4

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
  have hdisj := prop_4_3_1 e he hq
  have hq32 : 32 ≤ Fintype.card F := by
    rw [hq]
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 * e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Proposition 3.4(1) and the zero bound, for `τ = σ` and `τ = 4`
  have H5σ : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent (2 ^ (e + 1)) S :=
    prop_3_4_1 e he hq _ (Or.inr rfl)
  have H54 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent 4 S :=
    prop_3_4_1 e he hq 4 (Or.inl rfl)
  have H6σ : ∀ c : Fin 6 → F, c ≠ 0 →
      (zeroSet (2 ^ (e + 1) + 2) (wForm (2 ^ (e + 1)) c)).card ≤ 6 :=
    fun c hc => (lem_3_3_2 e he hq c hc).2.1
  have H64 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (4 + 2) (wForm 4 c)).card ≤ 6 := fun c hc =>
    card_le_of_vanish ((wForm_eq_zero_iff (by norm_num)).not.2 hc) (natDegree_wForm_le 4 c) _
      (fun x hx => mem_zeroSet_iff.1 hx)
  -- Theorem 4.5(2): `D_4` and `D_σ` have the same unpaired points
  have hU : ∀ T : Finset (Option F), T.card = 4 →
      (univ.filter fun w => w ∉ T ∧ ∀ B ∈ dependentSixSets 4, T ⊆ B → w ∉ B) =
        univ.filter fun w => w ∉ T ∧ ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → w ∉ B := by
    intro T hT
    ext w
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun hwT => ?_
    rw [dj_unpaired_iff, dj_unpaired_iff,
      thm_4_5_2 e he hq (insert w T) (by rw [card_insert_of_notMem hwT, hT])]
  -- blocks through a `4`-set: `q - 3 = 2 N₆ + 5` for both designs
  have hcount : ∀ T : Finset (Option F), T.card = 4 →
      ((dependentSixSets (F := F) (2 ^ (e + 1))).filter fun B => T ⊆ B).card +
        ((dependentSixSets (F := F) 4).filter fun B => T ⊆ B).card = Fintype.card F - 8 := by
    intro T hT
    have hσ := eq_3_1 e he hq T hT
    have h4 := eq_3_1_of (τ := 4) (by norm_num) H54 H64 T hT
    have h5 : (univ.filter fun w => w ∉ T ∧
        ∀ B ∈ dependentSixSets (2 ^ (e + 1)), T ⊆ B → w ∉ B).card = 5 := by
      have := (prop_3_5 e he hq T hT).2.2.2.2
      convert this using 2
    rw [hU T hT] at h4
    omega
  refine ⟨⟨by norm_num, by rw [Fintype.card_option]; omega, fun B hB => ?_, fun T hT => ?_⟩,
    fun S hS => ?_⟩
  · rcases mem_union.1 hB with hB | hB <;> exact ((mem_dependentSixSets _ B).1 hB).1
  · rw [core.blockIncidence, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
    exact hcount T hT
  · rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
    obtain ⟨w, hw⟩ : S.Nonempty := card_pos.1 (by omega)
    have hT : (S.erase w).card = 4 := by rw [card_erase_of_mem hw, hS]
    have hwT : w ∉ S.erase w := notMem_erase w S
    have hins : insert w (S.erase w) = S := insert_erase hw
    -- a `5`-set lies in at most one block of each design
    have hle : ∀ τ : ℕ, 3 ≤ τ → (∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S) →
        (∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6) →
        ((dependentSixSets (F := F) τ).filter (S ⊆ ·)).card ≤ 1 := by
      intro τ hτ H5 H6
      refine card_le_one.2 fun B₁ hB₁ B₂ hB₂ => ?_
      rw [mem_filter] at hB₁ hB₂
      exact block_unique hτ H5 H6 hT hwT hB₁.1 hB₂.1 (by rw [hins]; exact hB₁.2)
        (by rw [hins]; exact hB₂.2)
    have h1 := hle _ (three_le_sigma e he) H5σ H6σ
    have h2 := hle 4 (by norm_num) H54 H64
    have hpos : ∀ τ : ℕ, 0 < ((dependentSixSets (F := F) τ).filter (S ⊆ ·)).card ↔
        ∃ B ∈ dependentSixSets (F := F) τ, S ⊆ B := fun τ => by
      rw [card_pos, filter_nonempty_iff]
    have hiff := thm_4_5_2 e he hq S hS
    rw [← hpos, ← hpos] at hiff
    omega

end NMDSFourDesigns.Formal
