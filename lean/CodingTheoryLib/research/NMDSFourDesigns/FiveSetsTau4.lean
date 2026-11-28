import CodingTheoryLib.research.NMDSFourDesigns.Blocks
import CodingTheoryLib.research.NMDSFourDesigns.Codes

/-!
# Theorem 4.5(1) for `τ = 4`: the unpaired points of `T = {∞, 0, 1, c}`

For finite `u ∉ {0, 1, c}` and `v ∉ {0, 1, c, u}`, the set `{∞, 0, 1, c, u, v}` is a block of `D₄` iff
`e₂(1, c, u, v) = (c + u + cu) + v (1 + c + u) = 0` (`prop_4_1_2`, `prop_4_1_tau4`). So `u = 1 + c`
is unpaired (then `1 + c + u = 0 ≠ 1 + c + c²`), and otherwise the only candidate partner is
`v = (c + u + cu)/(1 + c + u)`, which is excluded exactly when `u` is `c/(1 + c)`, `1/c`, `c²` or
`√c = c^(q/2)`. Here `c² + c + 1 ≠ 0` because `q = 2^(2e+1)` gives `3 ∤ q - 1`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

section FiveSetsTau4

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem fs4_esymm_two (a b c d : F) :
    (univ.val.map (![a, b, c, d] : Fin 4 → F)).esymm 2 =
      a * b + a * c + a * d + b * c + b * d + c * d := by
  simp [Multiset.esymm, Fin.univ_val_map, List.ofFn_succ, Multiset.powersetCard_coe,
    List.sublistsLen, List.sublistsLenAux]
  ring

private theorem fs4_injective_four {a b c d : F} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective (![a, b, c, d] : Fin 4 → F) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; revert h; simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
        hbc.symm, hbd.symm, hcd.symm])

private theorem fs4_sixSet_eq (a b c d : F) :
    insert none (insert (some 0) (univ.image fun i => some ((![a, b, c, d] : Fin 4 → F) i))) =
      ({none, some 0, some a, some b, some c, some d} : Finset (Option F)) := by
  ext y
  simp [Fin.exists_fin_succ, eq_comm (a := y)]

/-- The block criterion for `D₄` on `{∞, 0, 1, c, u, v}`. -/
private theorem fs4_block_iff [CharP F 2] {c u v : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hu0 : u ≠ 0)
    (hu1 : u ≠ 1) (huc : u ≠ c) (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hvc : v ≠ c) (hvu : v ≠ u) :
    (({none, some 0, some 1, some c, some u, some v} : Finset (Option F)) ∈
        dependentSixSets (F := F) 4 ↔ (c + u + c * u) + v * (1 + c + u) = 0) ∧
      ({none, some 0, some 1, some c, some u, some v} : Finset (Option F)).card = 6 := by
  set x : Fin 4 → F := ![1, c, u, v] with hxdef
  have hx : Function.Injective x :=
    fs4_injective_four (Ne.symm hc1) (Ne.symm hu1) (Ne.symm hv1) (Ne.symm huc) (Ne.symm hvc)
      (Ne.symm hvu)
  have hx0 : ∀ i, x i ≠ 0 := by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact hc0
    · exact hu0
    · exact hv0
  have hcard : (insert none (insert (some 0) (univ.image fun i => some (x i)))).card = 6 := by
    rw [card_insert_of_notMem, card_insert_of_notMem,
      card_image_of_injective univ
        (show Function.Injective (fun i => some (x i)) from (Option.some_injective F).comp hx)]
    · simp
    · simp [hx0]
    · simp
  have hdep := prop_4_1_2 (F := F) 4 le_rfl x hx hx0
  simp only [Nat.reduceSub] at hdep
  rw [hxdef, fs4_sixSet_eq] at hcard hdep
  refine ⟨?_, hcard⟩
  rw [mem_dependentSixSets, hdep, (prop_4_1_tau4 (0 : Fin 6 → F) _).2, mul_eq_zero,
    or_iff_right ((Matrix.det_vandermonde_ne_zero_iff).2 hx), fs4_esymm_two]
  constructor
  · rintro ⟨-, h⟩
    linear_combination h
  · intro h
    exact ⟨hcard, by linear_combination h⟩

/-- A finite point `u ∉ {0, 1, c}` is paired with `T = {∞, 0, 1, c}` in `D₄` iff some
`v ∉ {0, 1, c, u}` has `e₂(1, c, u, v) = 0`. -/
private theorem fs4_paired_iff [CharP F 2] {c u : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hu0 : u ≠ 0)
    (hu1 : u ≠ 1) (huc : u ≠ c) :
    (∃ B ∈ dependentSixSets (F := F) 4,
        ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B ∧ some u ∈ B) ↔
      ∃ v : F, v ≠ 0 ∧ v ≠ 1 ∧ v ≠ c ∧ v ≠ u ∧ (c + u + c * u) + v * (1 + c + u) = 0 := by
  constructor
  · rintro ⟨B, hB, hTB, huB⟩
    have hB6 := ((mem_dependentSixSets 4 B).1 hB).1
    have hnot : ¬ B ⊆ insert (some u) ({none, some 0, some 1, some c} : Finset (Option F)) := by
      intro h
      have h1 := card_le_card h
      have h2 := card_insert_le (some u) ({none, some 0, some 1, some c} : Finset (Option F))
      have h3 := card_le_four (a := (none : Option F)) (b := some 0) (c := some 1) (d := some c)
      omega
    obtain ⟨w, hwB, hw⟩ := not_subset.1 hnot
    rcases w with _ | v
    · simp at hw
    · simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or,
        not_or] at hw
      obtain ⟨hvu, hv0, hv1, hvc⟩ := hw
      refine ⟨v, hv0, hv1, hvc, hvu, ?_⟩
      obtain ⟨hiff, hcard⟩ := fs4_block_iff hc0 hc1 hu0 hu1 huc hv0 hv1 hvc hvu
      have hsub : ({none, some 0, some 1, some c, some u, some v} : Finset (Option F)) ⊆ B := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hTB (by simp)
        · exact hTB (by simp)
        · exact hTB (by simp)
        · exact hTB (by simp)
        · exact huB
        · exact hwB
      have heq := eq_of_subset_of_card_le hsub (by rw [hB6, hcard])
      exact hiff.1 (heq ▸ hB)
  · rintro ⟨v, hv0, hv1, hvc, hvu, h⟩
    obtain ⟨hiff, -⟩ := fs4_block_iff hc0 hc1 hu0 hu1 huc hv0 hv1 hvc hvu
    refine ⟨_, hiff.2 h, ?_, by simp⟩
    intro y hy
    simp only [mem_insert, mem_singleton] at hy ⊢
    tauto

/-- `c² + c + 1 ≠ 0` when `|F| = 2^(2e+1)`: otherwise `c³ = 1 ≠ c`, but `3 ∤ |F| - 1`. -/
private theorem fs4_sq_add_add_one_ne (e : ℕ) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c : F}
    (hc1 : c ≠ 1) : c ^ 2 + c + 1 ≠ 0 := by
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

/-- Square roots: `y² = c ↔ y = c^(q/2)`. -/
private theorem fs4_sq_eq_iff [CharP F 2] (e : ℕ) (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c y : F) :
    y ^ 2 = c ↔ y = c ^ (Fintype.card F / 2) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hdvd : 2 ∣ Fintype.card F := by
    rw [hq]
    exact dvd_pow_self 2 (Nat.succ_ne_zero _)
  have hr : (c ^ (Fintype.card F / 2)) ^ 2 = c := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd, FiniteField.pow_card]
  constructor
  · intro h
    have hsq : (y - c ^ (Fintype.card F / 2)) ^ 2 = 0 := by
      linear_combination h - hr + ((c ^ (Fintype.card F / 2)) ^ 2 - y * c ^ (Fintype.card F / 2)) * h2
    exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq)
  · rintro rfl
    exact hr

/-- The five targets avoid `0`, `1` and `c`. -/
private theorem fs4_targets_ne [CharP F 2] (e : ℕ) (hq : Fintype.card F = 2 ^ (2 * e + 1)) {c u : F}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hu : u = 1 + c ∨ u = c / (1 + c) ∨ u = c⁻¹ ∨ u = c ^ 2 ∨ u = c ^ (Fintype.card F / 2)) :
    u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hc1' : 1 + c ≠ 0 := fun h => hc1 (by linear_combination h - h2)
  have hcc1 : c * (c - 1) ≠ 0 := mul_ne_zero hc0 (sub_ne_zero.2 hc1)
  have hcsq : (c - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hc1)
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · refine ⟨hc1', fun h => hc0 (by linear_combination h), fun h => ?_⟩
    exact one_ne_zero (by linear_combination h : (1 : F) = 0)
  · refine ⟨div_ne_zero hc0 hc1', fun h => ?_, fun h => ?_⟩
    · rw [div_eq_one_iff_eq hc1'] at h
      exact one_ne_zero (by linear_combination -h : (1 : F) = 0)
    · rw [div_eq_iff hc1'] at h
      exact pow_ne_zero 2 hc0 (by linear_combination -h)
  · refine ⟨inv_ne_zero hc0, fun h => hc1 (inv_eq_one.1 h), fun h => ?_⟩
    have : c * c = 1 := by
      calc c * c = c * c⁻¹ := by rw [h]
        _ = 1 := mul_inv_cancel₀ hc0
    exact hcsq (by linear_combination this + (1 - c) * h2)
  · refine ⟨pow_ne_zero 2 hc0, fun h => hcsq (by linear_combination h + (1 - c) * h2),
      fun h => hcc1 (by linear_combination h)⟩
  · have hr := (fs4_sq_eq_iff e hq c (c ^ (Fintype.card F / 2))).2 rfl
    refine ⟨fun h => hc0 (by rw [← hr, h]; ring), fun h => hc1 (by rw [← hr, h]; ring),
      fun h => ?_⟩
    rw [h] at hr
    exact hcc1 (by linear_combination hr)

/-- The algebra of Theorem 4.5(1) for `τ = 4`. -/
private theorem fs4_unpaired_iff [CharP F 2] (e : ℕ) (hq : Fintype.card F = 2 ^ (2 * e + 1))
    {c u : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (¬ ∃ v : F, v ≠ 0 ∧ v ≠ 1 ∧ v ≠ c ∧ v ≠ u ∧ (c + u + c * u) + v * (1 + c + u) = 0) ↔
      (u = 1 + c ∨ u = c / (1 + c) ∨ u = c⁻¹ ∨ u = c ^ 2 ∨ u = c ^ (Fintype.card F / 2)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hc1' : 1 + c ≠ 0 := fun h => hc1 (by linear_combination h - h2)
  have hcc := fs4_sq_add_add_one_ne e hq hc1
  by_cases hD : 1 + c + u = 0
  · have hu : u = 1 + c := by linear_combination hD - (1 + c) * h2
    refine ⟨fun _ => Or.inl hu, fun _ => ?_⟩
    rintro ⟨v, -, -, -, -, hv⟩
    exact hcc (by linear_combination hv - v * hD - (1 + c) * hu - c * h2)
  · have hu1c : u ≠ 1 + c := fun h => hD (by rw [h]; linear_combination (1 + c) * h2)
    -- the only candidate partner
    have hcand : ∀ v : F, (c + u + c * u) + v * (1 + c + u) = 0 ↔
        v * (1 + c + u) = c + u + c * u := fun v =>
      ⟨fun h => by linear_combination h - (c + u + c * u) * h2,
        fun h => by linear_combination h + (c + u + c * u) * h2⟩
    -- `v (1 + c + u) = w (1 + c + u)` forces `v = w`
    have hcancel : ∀ v w : F, v * (1 + c + u) = w * (1 + c + u) → v = w :=
      fun v w h => mul_right_cancel₀ hD h
    simp only [hcand]
    constructor
    · intro hno
      set M := (c + u + c * u) / (1 + c + u) with hM
      have hMD : M * (1 + c + u) = c + u + c * u := div_mul_cancel₀ _ hD
      have : M = 0 ∨ M = 1 ∨ M = c ∨ M = u := by
        by_contra hne
        push_neg at hne
        exact hno ⟨M, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hMD⟩
      rcases this with h | h | h | h <;> rw [h] at hMD
      · right; left
        rw [eq_div_iff hc1']
        linear_combination -hMD - c * h2
      · right; right; left
        exact eq_inv_of_mul_eq_one_right (by linear_combination -hMD)
      · right; right; right; left
        linear_combination -hMD
      · right; right; right; right
        exact (fs4_sq_eq_iff e hq c u).1 (by linear_combination hMD)
    · rintro hu ⟨v, hv0, hv1, hvc, hvu, hv⟩
      rcases hu with hu | hu | hu | hu | hu
      · exact hu1c hu
      · rw [eq_div_iff hc1'] at hu
        exact hv0 (hcancel v 0 (by linear_combination hv + hu + c * h2))
      · have hcu : c * u = 1 := by rw [hu]; exact mul_inv_cancel₀ hc0
        exact hv1 (hcancel v 1 (by linear_combination hv + hcu))
      · exact hvc (hcancel v c (by rw [hu] at hv ⊢; linear_combination hv))
      · have hsq := (fs4_sq_eq_iff e hq c u).2 hu
        exact hvu (hcancel v u (by linear_combination hv - hsq))

end FiveSetsTau4

/-- Theorem 4.5(1) for `τ = 4`. -/
theorem unpaired_tau4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) (c : F) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (univ.filter fun u => u ∉ ({none, some 0, some 1, some c} : Finset (Option F)) ∧
        ∀ B ∈ dependentSixSets 4, ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B → u ∉ B) =
      {some (1 + c), some (c / (1 + c)), some c⁻¹, some (c ^ 2), some (c ^ (Fintype.card F / 2))} := by
  ext u
  rcases u with _ | u
  · simp
  · have hiff : (∀ B ∈ dependentSixSets (F := F) 4,
        ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B → some u ∉ B) ↔
        ¬ ∃ B ∈ dependentSixSets (F := F) 4,
          ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B ∧ some u ∈ B := by
      constructor
      · rintro h ⟨B, hB, hTB, huB⟩
        exact h B hB hTB huB
      · intro h B hB hTB huB
        exact h ⟨B, hB, hTB, huB⟩
    rw [mem_filter, hiff]
    simp only [mem_univ, true_and, mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq,
      false_or]
    by_cases hT : u = 0 ∨ u = 1 ∨ u = c
    · have hR : ¬ (u = 1 + c ∨ u = c / (1 + c) ∨ u = c⁻¹ ∨ u = c ^ 2 ∨
          u = c ^ (Fintype.card F / 2)) := by
        intro hR
        obtain ⟨h0, h1, hc⟩ := fs4_targets_ne e hq hc0 hc1 hR
        rcases hT with h | h | h
        · exact h0 h
        · exact h1 h
        · exact hc h
      exact ⟨fun h => absurd hT h.1, fun h => absurd h hR⟩
    · have hT' := hT
      push_neg at hT'
      obtain ⟨hu0, hu1, huc⟩ := hT'
      rw [fs4_paired_iff hc0 hc1 hu0 hu1 huc, fs4_unpaired_iff e hq hc0 hc1]
      exact ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩

/-! ### Proposition 6.1: the completion of a `4`-set in `D_4` is a Möbius involution -/

/-- The value of `μ_c(t) = ((1+c)t + c)/(t + 1 + c)` at a finite point. -/
private theorem mu_some {F : Type*} [Field F] [DecidableEq F] (c t : F) :
    moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) (some t) =
      if t + (1 + c) = 0 then none else some (((1 + c) * t + c) / (t + (1 + c))) := by
  simp [moebius]

private theorem mu_none {F : Type*} [Field F] [DecidableEq F] (c : F) :
    moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) none = some (1 + c) := by
  simp [moebius]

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
  classical
  set μ := moebius F (1 + c) c 1 (1 + c) (RingEquiv.refl F) with hμ
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hc1' : 1 + c ≠ 0 := fun h => hc1 (by linear_combination h - h2)
  have hD : c ^ 2 + c + 1 ≠ 0 := fs4_sq_add_add_one_ne e hq hc1
  set r := c ^ (Fintype.card F / 2) with hr
  have hr2 : r ^ 2 = c := (fs4_sq_eq_iff e hq c r).2 rfl
  /- the values of `μ` -/
  have hval : ∀ t : F, t + (1 + c) ≠ 0 → μ (some t) = some (((1 + c) * t + c) / (t + (1 + c))) :=
    fun t ht => by rw [hμ, mu_some, if_neg ht]
  have hinf : μ none = some (1 + c) := mu_none c
  have hpole : μ (some (1 + c)) = none := by
    rw [hμ, mu_some, if_pos (by linear_combination (1 + c) * h2)]
  have hinvol : ∀ x, μ (μ x) = x := by
    rintro (_ | t)
    · rw [hinf, hpole]
    · by_cases ht : t + (1 + c) = 0
      · have : t = 1 + c := by linear_combination ht - (1 + c) * h2
        rw [this, hpole, hinf]
      · rw [hval t ht]
        have hw : ((1 + c) * t + c) / (t + (1 + c)) + (1 + c) ≠ 0 := by
          rw [div_add' _ _ _ ht]
          refine div_ne_zero ?_ ht
          intro h
          apply hD
          linear_combination h + (-t - t * c - c) * h2
        rw [hval _ hw]
        congr 1
        rw [div_eq_iff hw]
        field_simp
        linear_combination (c - c * t ^ 2 + c ^ 2 - t ^ 2) * h2
  have hden0 : (0 : F) + (1 + c) ≠ 0 := by simpa using hc1'
  have hden1 : (1 : F) + (1 + c) = c := by linear_combination h2
  have hdenc : c + (1 + c) = 1 := by linear_combination c * h2
  have hdenr : r + (1 + c) ≠ 0 := by
    intro h
    apply hD
    linear_combination hr2 - (r - (1 + c)) * h
  refine ⟨⟨⟨μ, μ, hinvol, hinvol⟩, Subgroup.subset_closure ⟨1 + c, c, 1, 1 + c, ?_, rfl⟩, rfl⟩,
    hinvol, hinf, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hD
    linear_combination h
  · rw [hval 0 hden0]
    congr 1
    ring
  · rw [hval 1 (by rw [hden1]; exact hc0), hden1,
      show (1 + c) * 1 + c = 1 by linear_combination c * h2, one_div]
  · rw [hval c (by rw [hdenc]; exact one_ne_zero), hdenc, div_one]
    congr 1
    linear_combination c * h2
  · rw [hval r hdenr]
    congr 1
    rw [div_eq_iff hdenr]
    linear_combination (-1 : F) * hr2
  · /- the blocks through `T` -/
    set T : Finset (Option F) := {none, some 0, some 1, some c} with hT
    have hU := unpaired_tau4 e he hq c hc0 hc1
    have hsix : ∀ u v : F, insert (some u) (insert (some v) T) =
        ({none, some 0, some 1, some c, some u, some v} : Finset (Option F)) := fun u v => by
      ext z; simp only [hT, mem_insert, mem_singleton]; tauto
    /- the partner of a paired point -/
    have hpartner : ∀ u v : F, u + (1 + c) ≠ 0 → (c + u + c * u) + v * (1 + c + u) = 0 →
        μ (some u) = some v := fun u v hu hv => by
      rw [hval u hu]
      congr 1
      rw [div_eq_iff hu]
      linear_combination hv - v * (1 + c + u) * h2
    have hnot1c : ∀ u v : F, (c + u + c * u) + v * (1 + c + u) = 0 → u + (1 + c) ≠ 0 :=
      fun u v hv hu => by
        apply hD
        have : u = 1 + c := by linear_combination hu - (1 + c) * h2
        subst this
        linear_combination hv - v * hu - c * h2
    ext B
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hB, hTB⟩
      have hB6 := ((mem_dependentSixSets 4 B).1 hB).1
      have hT4 : T.card = 4 := by
        rw [hT, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp [hc0.symm]),
          card_insert_of_notMem (by simp [hc1.symm]), card_singleton]
      have hsd : (B \ T).card = 2 := by rw [card_sdiff_of_subset hTB]; omega
      obtain ⟨x, y, hxy, hxyB⟩ := card_eq_two.1 hsd
      have hxB : x ∈ B \ T := by rw [hxyB]; simp
      have hyB : y ∈ B \ T := by rw [hxyB]; simp
      rw [mem_sdiff] at hxB hyB
      have hBeq : B = insert x (insert y T) := by
        ext z
        constructor
        · intro hz
          by_cases hzT : z ∈ T
          · simp [hzT]
          · have hz' : z ∈ B \ T := mem_sdiff.2 ⟨hz, hzT⟩
            rw [hxyB] at hz'
            simp only [mem_insert, mem_singleton] at hz'
            rcases hz' with rfl | rfl <;> simp
        · intro hz
          simp only [mem_insert] at hz
          rcases hz with rfl | rfl | hz
          · exact hxB.1
          · exact hyB.1
          · exact hTB hz
      obtain ⟨u, rfl⟩ : ∃ u, x = some u := by
        rcases x with _ | u
        · exact absurd (by simp [hT]) hxB.2
        · exact ⟨u, rfl⟩
      obtain ⟨v, rfl⟩ : ∃ v, y = some v := by
        rcases y with _ | v
        · exact absurd (by simp [hT]) hyB.2
        · exact ⟨v, rfl⟩
      have hu0 : u ≠ 0 := fun h => hxB.2 (by simp [hT, h])
      have hu1 : u ≠ 1 := fun h => hxB.2 (by simp [hT, h])
      have huc : u ≠ c := fun h => hxB.2 (by simp [hT, h])
      have hv0 : v ≠ 0 := fun h => hyB.2 (by simp [hT, h])
      have hv1 : v ≠ 1 := fun h => hyB.2 (by simp [hT, h])
      have hvc : v ≠ c := fun h => hyB.2 (by simp [hT, h])
      have hvu : v ≠ u := fun h => hxy (by rw [h])
      have hB' := hB
      rw [hBeq, hsix] at hB'
      have heq := (fs4_block_iff hc0 hc1 hu0 hu1 huc hv0 hv1 hvc hvu).1.1 hB'
      refine ⟨some u, ⟨hxB.2, ?_⟩, ?_⟩
      · intro hUu
        rw [← hU] at hUu
        simp only [mem_filter, mem_univ, true_and] at hUu
        exact hUu.2 B hB hTB hxB.1
      · rw [hpartner u v (hnot1c u v heq) heq, hBeq]
    · rintro ⟨w, ⟨hwT, hwU⟩, rfl⟩
      obtain ⟨u, rfl⟩ : ∃ u, w = some u := by
        rcases w with _ | u
        · exact absurd (by simp [hT]) hwT
        · exact ⟨u, rfl⟩
      have hu0 : u ≠ 0 := fun h => hwT (by simp [hT, h])
      have hu1 : u ≠ 1 := fun h => hwT (by simp [hT, h])
      have huc : u ≠ c := fun h => hwT (by simp [hT, h])
      have hpaired : ∃ B ∈ dependentSixSets (F := F) 4,
          ({none, some 0, some 1, some c} : Finset (Option F)) ⊆ B ∧ some u ∈ B := by
        by_contra hno
        apply hwU
        rw [← hU]
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hwT, fun B hB hTB huB => hno ⟨B, hB, hTB, huB⟩⟩
      obtain ⟨v, hv0, hv1, hvc, hvu, heq⟩ := (fs4_paired_iff hc0 hc1 hu0 hu1 huc).1 hpaired
      rw [hpartner u v (hnot1c u v heq) heq, hsix]
      refine ⟨(fs4_block_iff hc0 hc1 hu0 hu1 huc hv0 hv1 hvc hvu).1.2 heq, ?_⟩
      intro z hz
      simp only [hT, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp

end NMDSFourDesigns.Formal
