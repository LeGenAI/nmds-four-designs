import CodingTheoryLib.research.NMDSFourDesigns.MainCore
import CodingTheoryLib.research.NMDSFourDesigns.ZeroSets
import CodingTheoryLib.research.NMDSFourDesigns.CitedUnique

/-!
# Section 5.2: which twists are near-MDS (Lemmas 5.5–5.8)

Generic facts about `C_τ` for `3 ≤ τ` and `τ + 2 < q` (dimension `6`, two criteria for not being near-MDS and
one for being near-MDS), then Lemmas 5.5–5.8. Lemma 5.8 uses the cited theorem `Cited.gowQuinlan`.
-/

set_option linter.unusedSectionVars false

namespace NMDSFourDesigns.Formal

open Finset Polynomial

section Generic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- A member of `W_τ` whose values all vanish is zero (`τ + 2 < q`). -/
theorem formEval_wForm_eq_zero {τ : ℕ} (hτ : 3 ≤ τ) (hτq : τ + 2 < Fintype.card F) {c : Fin 6 → F}
    (h : formEval (τ + 2) (wForm τ c) = 0) : c = 0 := by
  rw [← wForm_eq_zero_iff hτ]
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (wForm τ c) (f := fun t : F => t)
    Function.injective_id
  · intro t
    have := congrFun h (some t)
    simpa [formEval] using this
  · exact lt_of_le_of_lt (natDegree_wForm_le τ c) hτq

theorem finrank_evalCode_six {τ : ℕ} (hτ : 3 ≤ τ) (hτq : τ + 2 < Fintype.card F) :
    Module.finrank F (evalCode (F := F) τ) = 6 := by
  rw [evalCode_eq_range]
  have hinj : Function.Injective (evalLin (F := F) τ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    apply formEval_wForm_eq_zero hτ hτq
    rw [← codeword_eq_formEval hτ]
    funext x
    have := congrFun hc x
    rw [evalLin_apply] at this
    simpa [codeword] using this
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

theorem finrank_dual_evalCode {τ : ℕ} (hτ : 3 ≤ τ) (hτq : τ + 2 < Fintype.card F) :
    Module.finrank F (dualCode (evalCode (F := F) τ)) = Fintype.card F - 5 := by
  have := finrank_evalCode_add_finrank_dual (F := F) τ
  rw [finrank_evalCode_six hτ hτq] at this
  omega

/-- A nonzero member with at least `7` zeros: `C_τ` is not near-MDS. -/
theorem not_nearMDS_of_zeroSet {τ : ℕ} (hτ : 3 ≤ τ) (hτq : τ + 2 < Fintype.card F) (c : Fin 6 → F)
    (hc : c ≠ 0) (h7 : 7 ≤ (zeroSet (τ + 2) (wForm τ c)).card) : ¬ NearMDS (evalCode (F := F) τ) := by
  rintro ⟨hA, -⟩
  unfold AlmostMDS at hA
  rw [Fintype.card_option, finrank_evalCode_six hτ hτq] at hA
  have hx := hA.2 (formEval (τ + 2) (wForm τ c)) ((mem_evalCode_iff hτ _).2 ⟨c, rfl⟩)
    (fun h0 => hc (formEval_wForm_eq_zero hτ hτq h0))
  rw [card_supp_formEval] at hx
  have hle : (zeroSet (τ + 2) (wForm τ c)).card ≤ Fintype.card F + 1 := by
    simpa [Fintype.card_option] using card_le_univ (zeroSet (τ + 2) (wForm τ c))
  omega

/-- A dependent set of at most `5` points: `C_τ` is not near-MDS. -/
theorem not_nearMDS_of_dependent {τ : ℕ} (hτ : 3 ≤ τ) (hτq : τ + 2 < Fintype.card F)
    (S : Finset (Option F)) (hS : S.card ≤ 5) (hdep : Dependent τ S) : ¬ NearMDS (evalCode (F := F) τ) := by
  rintro ⟨-, hD⟩
  unfold AlmostMDS at hD
  rw [Fintype.card_option, finrank_dual_evalCode hτ hτq] at hD
  obtain ⟨y, hy, hy0, hsub⟩ := (dependent_iff_exists_dual τ S).1 hdep
  have h1 := hD.2 y hy hy0
  have h2 := card_le_card hsub
  omega

/-- Zero sets of at most `6` points, independent `5`-sets and one dependent `6`-set: `C_τ` is near-MDS. -/
theorem nearMDS_of {τ : ℕ} (hτ : 3 ≤ τ) (hτq : τ + 2 < Fintype.card F)
    (H6 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (τ + 2) (wForm τ c)).card ≤ 6)
    (H5 : ∀ S : Finset (Option F), S.card = 5 → ¬ Dependent τ S)
    (hne : (dependentSixSets (F := F) τ).Nonempty) : NearMDS (evalCode (F := F) τ) := by
  have hdim := finrank_evalCode_six (F := F) hτ hτq
  have hdual := finrank_dual_evalCode (F := F) hτ hτq
  have hcw : ∀ x, x ∈ evalCode (F := F) τ ↔ ∃ c : Fin 6 → F, formEval (τ + 2) (wForm τ c) = x :=
    mem_evalCode_iff hτ
  obtain ⟨B, hB⟩ := hne
  have hB6 := (mem_dependentSixSets τ B).1 hB
  refine ⟨?_, ?_⟩
  · unfold AlmostMDS
    rw [Fintype.card_option, hdim]
    refine ⟨?_, fun x hx hx0 => ?_⟩
    · obtain ⟨c, hc, hZc⟩ := (dependent_six_iff_of hτ H6 B hB6.1).1 hB6.2
      refine ⟨_, (hcw _).2 ⟨c, rfl⟩, fun h0 => hc (formEval_wForm_eq_zero hτ hτq h0), ?_⟩
      rw [card_supp_formEval, hZc, hB6.1]
    · obtain ⟨c, rfl⟩ := (hcw x).1 hx
      have hc : c ≠ 0 := fun h => hx0 (by subst h; funext y; simp [wForm, formEval]; rcases y <;> simp)
      rw [card_supp_formEval]
      have := H6 c hc
      omega
  · unfold AlmostMDS
    rw [Fintype.card_option, hdual]
    have h6 : Fintype.card F + 1 - (Fintype.card F - 5) = 6 := by omega
    rw [h6]
    have hge : ∀ y ∈ dualCode (evalCode (F := F) τ), y ≠ 0 → 6 ≤ (supp y).card := by
      intro y hy hy0
      by_contra hlt
      push_neg at hlt
      obtain ⟨S, hsub, -, hS⟩ := exists_subsuperset_card_eq (s := supp y) (t := univ) (n := 5)
        (subset_univ _) (by omega) (by rw [card_univ, Fintype.card_option]; omega)
      exact H5 S hS ((dependent_iff_exists_dual τ S).2 ⟨y, hy, hy0, hsub⟩)
    refine ⟨?_, hge⟩
    obtain ⟨y, hy, hy0, hsub⟩ := (dependent_iff_exists_dual τ B).1 hB6.2
    refine ⟨y, hy, hy0, ?_⟩
    have := card_le_card hsub
    have := hge y hy hy0
    omega

end Generic

section Frobenius

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem pow_two_pow_card {h : ℕ} (hq : Fintype.card F = 2 ^ h) (x : F) : x ^ 2 ^ h = x := by
  rw [← hq]; exact FiniteField.pow_card x

/-- The exponents `a` with `x^(2^a) = x` are closed under `gcd`. -/
theorem pow_two_pow_gcd {x : F} {a b : ℕ} (ha : x ^ 2 ^ a = x) (hb : x ^ 2 ^ b = x) :
    x ^ 2 ^ Nat.gcd a b = x := by
  induction a, b using Nat.gcd.induction with
  | H0 n => simpa using hb
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ ha
    have hmul : x ^ 2 ^ (m * (n / m)) = x := pow_two_pow_mul_eq_self ha _
    have hn := Nat.div_add_mod n m
    rw [← hn, pow_add, pow_mul, hmul] at hb
    exact hb

theorem pow_two_pow_iff_gcd {h : ℕ} (hq : Fintype.card F = 2 ^ h) (j : ℕ) (x : F) :
    x ^ 2 ^ j = x ↔ x ^ 2 ^ Nat.gcd j h = x := by
  constructor
  · intro hj
    exact pow_two_pow_gcd hj (pow_two_pow_card hq x)
  · intro hg
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left j h
    rw [hk]
    exact pow_two_pow_mul_eq_self hg k

/-- A field of order `2^h'` embeds in `F` when `h' ∣ h`. -/
theorem exists_ringHom_of_dvd [CharP F 2] {K : Type*} [Field K] [Fintype K] [CharP K 2] {h h' : ℕ}
    (hq : Fintype.card F = 2 ^ h) (hK : Fintype.card K = 2 ^ h') (hdvd : h' ∣ h) : Nonempty (K →+* F) := by
  letI := ZMod.algebra K 2
  letI := ZMod.algebra F 2
  have hfK : Module.finrank (ZMod 2) K = h' := by
    have := FiniteField.pow_finrank_eq_card 2 K
    rw [hK] at this
    exact Nat.pow_right_injective le_rfl this
  have hfF : Module.finrank (ZMod 2) F = h := by
    have := FiniteField.pow_finrank_eq_card 2 F
    rw [hq] at this
    exact Nat.pow_right_injective le_rfl this
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := K) (L := F)
    (by rw [hfK, hfF]; exact hdvd)
  exact ⟨φ.toRingHom⟩

/-- For `g ∣ h`, `g ≥ 1`, exactly `2^g` elements satisfy `x^(2^g) = x`. -/
theorem card_fixed_two_pow [CharP F 2] {h g : ℕ} (hq : Fintype.card F = 2 ^ h) (hg : 1 ≤ g) (hgh : g ∣ h) :
    (univ.filter fun x : F => x ^ 2 ^ g = x).card = 2 ^ g := by
  apply le_antisymm
  · -- the elements are roots of `X^(2^g) - X`
    have hne : (X ^ 2 ^ g - X : F[X]) ≠ 0 :=
      FiniteField.X_pow_card_pow_sub_X_ne_zero F (by omega) (by norm_num)
    have hsub : (univ.filter fun x : F => x ^ 2 ^ g = x) ⊆ (X ^ 2 ^ g - X : F[X]).roots.toFinset := by
      intro x hx
      rw [mem_filter] at hx
      rw [Multiset.mem_toFinset, mem_roots hne]
      simp [hx.2]
    calc (univ.filter fun x : F => x ^ 2 ^ g = x).card
        ≤ (X ^ 2 ^ g - X : F[X]).roots.toFinset.card := card_le_card hsub
      _ ≤ Multiset.card (X ^ 2 ^ g - X : F[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ 2 ^ g - X : F[X]).natDegree := card_roots' _
      _ = 2 ^ g := FiniteField.X_pow_card_pow_sub_X_natDegree_eq F (by omega) (by norm_num)
  · -- the image of an embedded field of order `2^g`
    letI := Fintype.ofFinite (GaloisField 2 g)
    have hK : Fintype.card (GaloisField 2 g) = 2 ^ g := by
      rw [Fintype.card_eq_nat_card, GaloisField.card 2 g (by omega)]
    obtain ⟨ι⟩ := exists_ringHom_of_dvd (K := GaloisField 2 g) hq hK hgh
    have himg : (univ.image ι) ⊆ (univ.filter fun x : F => x ^ 2 ^ g = x) := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := mem_image.1 hy
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← map_pow, ← hK, FiniteField.pow_card]
    calc 2 ^ g = (univ : Finset (GaloisField 2 g)).card := by rw [card_univ, hK]
      _ = (univ.image ι).card := (card_image_of_injective _ ι.injective).symm
      _ ≤ _ := card_le_card himg

end Frobenius

/-! ## Lemma 5.7 -/

section Lemma57

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

theorem add_eq_zero_iff_eq' {a b : F} : a + b = 0 ↔ a = b := by
  constructor
  · intro h; rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h; exact h
  · intro h; rw [h, CharTwo.add_self_eq_zero]

theorem lem_5_7_1 (h : ℕ) (hh : 1 ≤ h) (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj : 1 ≤ j) :
    (∀ x : F, x ^ 2 ^ j + x ^ 2 = (x ^ 2 ^ (j - 1) + x) ^ 2) ∧
      (univ.filter fun x : F => x ^ 2 ^ j + x = 0) = (univ.filter fun x : F => x ^ 2 ^ Nat.gcd j h = x) ∧
      (univ.filter fun x : F => x ^ 2 ^ Nat.gcd j h = x).card = 2 ^ Nat.gcd j h ∧
      (univ.filter fun x : F => x ^ 2 ^ j + x ^ 2 = 0) =
        (univ.filter fun x : F => x ^ 2 ^ Nat.gcd (j - 1) h = x) ∧
      (univ.filter fun x : F => x ^ 2 ^ Nat.gcd (j - 1) h = x).card = 2 ^ Nat.gcd (j - 1) h := by
  have hsq : ∀ x : F, x ^ 2 ^ j + x ^ 2 = (x ^ 2 ^ (j - 1) + x) ^ 2 := by
    intro x
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have hj' : 2 ^ j = 2 ^ (j - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [hj', pow_mul]
    linear_combination (-(x ^ 2 ^ (j - 1) * x)) * h2
  have hpos : ∀ a, 0 < Nat.gcd a h := fun a => Nat.gcd_pos_of_pos_right _ (by omega)
  refine ⟨hsq, ?_, card_fixed_two_pow hq (hpos j) (Nat.gcd_dvd_right _ _), ?_,
    card_fixed_two_pow hq (hpos (j - 1)) (Nat.gcd_dvd_right _ _)⟩
  · ext x
    simp only [mem_filter, mem_univ, true_and]
    rw [add_eq_zero_iff_eq', pow_two_pow_iff_gcd hq]
  · ext x
    simp only [mem_filter, mem_univ, true_and]
    rw [hsq, sq_eq_zero_iff, add_eq_zero_iff_eq', pow_two_pow_iff_gcd hq]

theorem lem_5_7_2 {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (h h' j j' : ℕ)
    (hq : Fintype.card F = 2 ^ h) (hK : Fintype.card K = 2 ^ h') (hdvd : h' ∣ h) (hjj : j % h' = j' % h')
    (ι : K →+* F) (a b : K)
    (h8 : 8 ≤ (univ.filter fun x : K => x ^ 2 ^ j' + a * x ^ 2 + b * x = 0).card) :
    8 ≤ (univ.filter fun x : F => x ^ 2 ^ j + ι a * x ^ 2 + ι b * x = 0).card := by
  -- on `K`, `x^(2^j) = x^(2^j')`
  have hjK : ∀ x : K, x ^ 2 ^ j = x ^ 2 ^ j' := by
    intro x
    have hx : x ^ 2 ^ h' = x := pow_two_pow_card hK x
    have h1 : ∀ n, x ^ 2 ^ n = x ^ 2 ^ (n % h') := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n h']
      rw [pow_add, pow_mul, pow_two_pow_mul_eq_self hx]
    rw [h1 j, h1 j', hjj]
  calc 8 ≤ (univ.filter fun x : K => x ^ 2 ^ j' + a * x ^ 2 + b * x = 0).card := h8
    _ = ((univ.filter fun x : K => x ^ 2 ^ j' + a * x ^ 2 + b * x = 0).image ι).card :=
        (card_image_of_injective _ ι.injective).symm
    _ ≤ _ := by
        apply card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        rw [mem_filter] at hx ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [← hjK] at hx
        have := congrArg ι hx.2
        simpa using this

end Lemma57

/-! ## Lemmas 5.5, 5.6 and 5.8 -/

section Twists

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

theorem tau_bounds {h : ℕ} (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) {j : ℕ} (hj2 : 2 ≤ j)
    (hjh : j ≤ h - 1) : 3 ≤ 2 ^ j ∧ 2 ^ j + 2 < Fintype.card F := by
  have h1 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
  have h2 : 2 ^ j ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) hjh
  have h3 : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
  have h4 : 2 ^ 4 ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hq]
  omega

/-- Lemma 5.6. -/
theorem lem_5_6 (h : ℕ) (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj2 : 2 ≤ j)
    (hjh : j ≤ h - 1) (a b c : F) (hL : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (h8 : 8 ≤ (univ.filter fun x : F => c * x ^ 2 ^ j + a * x ^ 2 + b * x = 0).card) :
    (∃ c' : Fin 6 → F, c' ≠ 0 ∧ 9 ≤ (zeroSet (2 ^ j + 2) (wForm (2 ^ j) c')).card) ∧
      ¬ NearMDS (evalCode (F := F) (2 ^ j)) := by
  obtain ⟨hτ, hτq⟩ := tau_bounds hh hq hj2 hjh
  set c' : Fin 6 → F := ![0, b, a, c, 0, 0] with hc'
  have hc'0 : c' ≠ 0 := by
    intro h0
    apply hL
    refine ⟨?_, ?_, ?_⟩
    · simpa [hc'] using congrFun h0 2
    · simpa [hc'] using congrFun h0 1
    · simpa [hc'] using congrFun h0 3
  have hsub : insert none ((univ.filter fun x : F => c * x ^ 2 ^ j + a * x ^ 2 + b * x = 0).map
      Function.Embedding.some) ⊆ zeroSet (2 ^ j + 2) (wForm (2 ^ j) c') := by
    intro x hx
    rw [mem_zeroSet_wForm_iff hτ]
    rcases mem_insert.1 hx with rfl | hx
    · rw [sum_column_none]; simp [hc']
    · obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
      rw [mem_filter] at ht
      rw [Function.Embedding.some_apply, sum_column_some]
      simp [hc']
      linear_combination ht.2
  have h9 : 9 ≤ (zeroSet (2 ^ j + 2) (wForm (2 ^ j) c')).card := by
    refine le_trans ?_ (card_le_card hsub)
    rw [card_insert_of_notMem (by simp), card_map]
    omega
  exact ⟨⟨c', hc'0, h9⟩, not_nearMDS_of_zeroSet hτ hτq c' hc'0 (by omega)⟩

/-- Lemma 5.5(3). -/
theorem lem_5_5_3 (h : ℕ) (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj2 : 2 ≤ j)
    (hjh : j ≤ h - 1) (hg : 2 ≤ Nat.gcd j h) :
    (∀ S : Finset (Option F), S.card = 5 → (∀ t : F, some t ∈ S → t ^ 2 ^ Nat.gcd j h = t) →
        Dependent (2 ^ j) S) ∧
      ¬ NearMDS (evalCode (F := F) (2 ^ j)) := by
  obtain ⟨hτ, hτq⟩ := tau_bounds hh hq hj2 hjh
  have part1 : ∀ S : Finset (Option F), S.card = 5 → (∀ t : F, some t ∈ S → t ^ 2 ^ Nat.gcd j h = t) →
      Dependent (2 ^ j) S := by
    intro S hS hsub
    unfold Dependent
    intro hli
    let V : Submodule F (Fin 6 → F) :=
      { carrier := {v | v 3 = v 1 ∧ v 4 = v 2}
        add_mem' := by
          rintro u w ⟨h1, h2⟩ ⟨h3, h4⟩
          simp only [Set.mem_setOf_eq, Pi.add_apply]
          exact ⟨by rw [h1, h3], by rw [h2, h4]⟩
        zero_mem' := by simp
        smul_mem' := by
          rintro r u ⟨h1, h2⟩
          simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul]
          exact ⟨by rw [h1], by rw [h2]⟩ }
    have hspan : Submodule.span F (Set.range fun x : S => column (2 ^ j) (x : Option F)) ≤ V := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rcases x with _ | t
      · simp [V, column, Pi.single_apply]
      · have ht : t ^ 2 ^ j = t := (pow_two_pow_iff_gcd hq j t).2 (hsub t hx)
        show t ^ (2 ^ j) = t ^ 1 ∧ t ^ (2 ^ j + 1) = t ^ 2
        exact ⟨by rw [ht, pow_one], by rw [pow_succ, ht, sq]⟩
    let φ : (Fin 6 → F) →ₗ[F] (Fin 4 → F) :=
      LinearMap.pi fun k => LinearMap.proj (![0, 1, 2, 5] k)
    have hdisj : Disjoint (Submodule.span F (Set.range fun x : S => column (2 ^ j) (x : Option F)))
        (LinearMap.ker φ) := by
      rw [Submodule.disjoint_def]
      intro v hv hk
      have hvV := hspan hv
      obtain ⟨h31, h42⟩ := hvV
      rw [LinearMap.mem_ker] at hk
      have hk0 := congrFun hk 0
      have hk1 := congrFun hk 1
      have hk2 := congrFun hk 2
      have hk3 := congrFun hk 3
      simp [φ] at hk0 hk1 hk2 hk3
      funext i
      fin_cases i <;> simp_all
    have hli' := hli.map hdisj
    have hcard := hli'.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_coe, hS] at hcard
    omega
  refine ⟨part1, ?_⟩
  -- five points of the subline
  have hfix := card_fixed_two_pow (F := F) hq (by omega : 1 ≤ Nat.gcd j h) (Nat.gcd_dvd_right j h)
  have h4 : 4 ≤ 2 ^ Nat.gcd j h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Nat.gcd j h := Nat.pow_le_pow_right (by norm_num) hg
  obtain ⟨T, hT, hT4⟩ := exists_subset_card_eq (s := univ.filter fun x : F => x ^ 2 ^ Nat.gcd j h = x)
    (n := 4) (by rw [hfix]; exact h4)
  set S : Finset (Option F) := insert none (T.map Function.Embedding.some) with hSdef
  have hS5 : S.card = 5 := by
    rw [hSdef, card_insert_of_notMem (by simp), card_map, hT4]
  have hdep := part1 S hS5 (by
    intro t ht
    rw [hSdef, mem_insert] at ht
    rcases ht with ht | ht
    · exact absurd ht (by simp)
    · obtain ⟨u, hu, hut⟩ := mem_map.1 ht
      simp only [Function.Embedding.some_apply, Option.some.injEq] at hut
      subst hut
      exact (mem_filter.1 (hT hu)).2)
  exact not_nearMDS_of_dependent hτ hτq S (by omega) hdep

/-- Lemma 5.5(1). -/
theorem lem_5_5_1 (h : ℕ) (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) :
    Module.finrank F (evalCode (F := F) 2) = 5 := by
  have hq32 : 2 ^ 5 ≤ Fintype.card F := hq ▸ Nat.pow_le_pow_right (by norm_num) hh
  set v : Fin 6 → F := Pi.single 2 1 - Pi.single 3 1 with hv
  have hv0 : v ≠ 0 := by
    intro h0
    have := congrFun h0 2
    simp [hv] at this
  have hker : LinearMap.ker (evalLin (F := F) 2) = Submodule.span F {v} := by
    ext c
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hc
      have hsome : ∀ t : F, c 0 + c 1 * t + (c 2 + c 3) * t ^ 2 + c 4 * t ^ 3 + c 5 * t ^ 4 = 0 := by
        intro t
        have := congrFun hc (some t)
        rw [evalLin_apply, sum_column_some] at this
        simp only [Pi.zero_apply] at this
        linear_combination this
      have hnone : c 5 = 0 := by
        have := congrFun hc none
        rwa [evalLin_apply, sum_column_none] at this
      obtain ⟨e, he⟩ : ∃ e, e = c 2 + c 3 := ⟨_, rfl⟩
      set p : F[X] := C (c 0) + C (c 1) * X + C e * X ^ 2 + C (c 4) * X ^ 3 + C (c 5) * X ^ 4
        with hp
      have hp0 : p = 0 := by
        apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := fun t : F => t)
          Function.injective_id
        · intro t; simpa [hp, he] using hsome t
        · have : p.natDegree ≤ 4 := by rw [hp]; compute_degree
          omega
      have hco : ∀ n, p.coeff n = 0 := fun n => by rw [hp0, coeff_zero]
      have h0 := hco 0
      have h1 := hco 1
      have h2 := hco 2
      have h3 := hco 3
      simp only [hp, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_C_mul, coeff_X] at h0 h1 h2 h3
      norm_num at h0 h1 h2 h3
      refine ⟨c 2, ?_⟩
      funext i
      fin_cases i <;> simp [hv, Pi.single_apply, h0, h1, h3, hnone]
      linear_combination -(he.symm.trans h2)
    · rintro ⟨r, rfl⟩
      funext x
      rw [evalLin_apply]
      rcases x with _ | t
      · rw [sum_column_none]; simp [hv]
      · rw [sum_column_some]; simp [hv]; ring
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalLin (F := F) 2)
  rw [hker, finrank_span_singleton hv0, Module.finrank_fin_fun] at hrn
  rw [evalCode_eq_range]
  omega

/-- The square of a member of `W_{q/2}`, a form of degree `5`. -/
noncomputable def sqPoly (c : Fin 6 → F) : F[X] :=
  C (c 0 ^ 2) + C (c 3 ^ 2) * X + C (c 1 ^ 2) * X ^ 2 + C (c 4 ^ 2) * X ^ 3 + C (c 2 ^ 2) * X ^ 4 +
    C (c 5 ^ 2) * X ^ 5

theorem natDegree_sqPoly_le (c : Fin 6 → F) : (sqPoly c).natDegree ≤ 5 := by
  unfold sqPoly; compute_degree

theorem sqPoly_ne_zero {c : Fin 6 → F} (hc : c ≠ 0) : sqPoly c ≠ 0 := by
  intro h0
  apply hc
  have hco : ∀ n, (sqPoly c).coeff n = 0 := fun n => by rw [h0, coeff_zero]
  have h0' := hco 0
  have h1 := hco 1
  have h2 := hco 2
  have h3 := hco 3
  have h4 := hco 4
  have h5 := hco 5
  simp only [sqPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0' h1 h2 h3 h4 h5
  norm_num at h0' h1 h2 h3 h4 h5
  funext i
  fin_cases i <;> simp_all

/-- On `F`, the square of a member of `W_{q/2}` is the corresponding member of the forms of degree `5`. -/
theorem zeroSet_wForm_half {h : ℕ} (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) (c : Fin 6 → F) :
    zeroSet (2 ^ (h - 1) + 2) (wForm (2 ^ (h - 1)) c) = zeroSet 5 (sqPoly c) := by
  obtain ⟨hτ, -⟩ := tau_bounds (F := F) hh hq (j := h - 1) (by omega) le_rfl
  ext x
  rw [mem_zeroSet_wForm_iff hτ, mem_zeroSet_iff]
  rcases x with _ | t
  · rw [sum_column_none]
    simp only [formEval, sqPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · rw [sum_column_some]
    have hT : (t ^ 2 ^ (h - 1)) ^ 2 = t := by
      rw [← pow_mul, ← pow_succ, show h - 1 + 1 = h by omega]
      exact pow_two_pow_card hq t
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have key : ((c 0 + c 1 * t + c 2 * t ^ 2) + t ^ 2 ^ (h - 1) * (c 3 + c 4 * t + c 5 * t ^ 2)) ^ 2 =
        (sqPoly c).eval t := by
      simp only [sqPoly, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      linear_combination
        (c 0 * c 1 * t + c 0 * c 2 * t ^ 2 + c 1 * c 2 * t ^ 3 +
          (c 0 + c 1 * t + c 2 * t ^ 2) * t ^ 2 ^ (h - 1) * (c 3 + c 4 * t + c 5 * t ^ 2) +
          (t ^ 2 ^ (h - 1)) ^ 2 * (c 3 * c 4 * t + c 3 * c 5 * t ^ 2 + c 4 * c 5 * t ^ 3)) * h2 +
        (c 3 ^ 2 + c 4 ^ 2 * t ^ 2 + c 5 ^ 2 * t ^ 4) * hT
    simp only [formEval]
    rw [← key, sq_eq_zero_iff]

/-- Lemma 5.5(2). -/
theorem lem_5_5_2 (h : ℕ) (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) :
    Module.finrank F (evalCode (F := F) (2 ^ (h - 1))) = 6 ∧
      IsMinDist (evalCode (F := F) (2 ^ (h - 1))) (Fintype.card F - 4) ∧
      ¬ NearMDS (evalCode (F := F) (2 ^ (h - 1))) := by
  obtain ⟨hτ, hτq⟩ := tau_bounds (F := F) hh hq (j := h - 1) (by omega) le_rfl
  have hdim := finrank_evalCode_six (F := F) hτ hτq
  have hcw := mem_evalCode_iff (F := F) hτ
  -- zero sets have at most five points
  have H5 : ∀ c : Fin 6 → F, c ≠ 0 → (zeroSet (2 ^ (h - 1) + 2) (wForm (2 ^ (h - 1)) c)).card ≤ 5 := by
    intro c hc
    rw [zeroSet_wForm_half hh hq]
    exact card_le_of_vanish (sqPoly_ne_zero hc) (natDegree_sqPoly_le c) _
      fun x hx => mem_zeroSet_iff.1 hx
  have hge : ∀ x ∈ evalCode (F := F) (2 ^ (h - 1)), x ≠ 0 → Fintype.card F - 4 ≤ (supp x).card := by
    intro x hx hx0
    obtain ⟨c, rfl⟩ := (hcw x).1 hx
    have hc : c ≠ 0 := fun h0 => hx0 (by subst h0; funext y; simp [wForm, formEval]; rcases y <;> simp)
    rw [card_supp_formEval]
    have := H5 c hc
    omega
  refine ⟨hdim, ⟨?_, hge⟩, ?_⟩
  · -- a member with exactly five zeros
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset F)) (n := 5)
      (by rw [card_univ, hq]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hh))
    set R : F[X] := ∏ a ∈ A, (X - C a) with hR
    have hRdeg : R.natDegree = 5 := by
      rw [hR, natDegree_finset_prod_X_sub_C_eq_card, hA]
    have hRmon : R.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
    set sq : F → F := fun y => y ^ 2 ^ (h - 1) with hsq
    have hsq2 : ∀ y : F, sq y ^ 2 = y := by
      intro y
      simp only [hsq]
      rw [← pow_mul, ← pow_succ, show h - 1 + 1 = h by omega]
      exact pow_two_pow_card hq y
    set c : Fin 6 → F := ![sq (R.coeff 0), sq (R.coeff 2), sq (R.coeff 4), sq (R.coeff 1), sq (R.coeff 3),
      sq (R.coeff 5)] with hc
    have e0 : c 0 ^ 2 = R.coeff 0 := hsq2 (R.coeff 0)
    have e1 : c 1 ^ 2 = R.coeff 2 := hsq2 (R.coeff 2)
    have e2 : c 2 ^ 2 = R.coeff 4 := hsq2 (R.coeff 4)
    have e3 : c 3 ^ 2 = R.coeff 1 := hsq2 (R.coeff 1)
    have e4 : c 4 ^ 2 = R.coeff 3 := hsq2 (R.coeff 3)
    have e5 : c 5 ^ 2 = R.coeff 5 := hsq2 (R.coeff 5)
    have hsqR : sqPoly c = R := by
      ext n
      simp only [sqPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, e0, e1, e2, e3, e4, e5]
      rcases n with _ | _ | _ | _ | _ | _ | n
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < n + 1 + 1 + 1 + 1 + 1 + 1)]
        have : ∀ k ≤ 5, n + 1 + 1 + 1 + 1 + 1 + 1 ≠ k := fun k hk => by omega
        simp [this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega), this 4 (by omega),
          this 5 (by omega), (this 1 (by omega)).symm]
    have hZ : zeroSet 5 (sqPoly c) = A.map Function.Embedding.some := by
      rw [hsqR]
      ext x
      rw [mem_zeroSet_iff]
      rcases x with _ | t
      · simp only [formEval, mem_map, Function.Embedding.some_apply, reduceCtorEq, and_false,
          exists_false, iff_false]
        rw [← hRdeg]
        exact hRmon.coeff_natDegree ▸ one_ne_zero
      · simp only [formEval, hR, eval_prod, eval_sub, eval_X, eval_C, prod_eq_zero_iff, sub_eq_zero,
          mem_map, Function.Embedding.some_apply, Option.some.injEq]
        constructor <;> rintro ⟨a, ha, hat⟩ <;> exact ⟨a, ha, hat.symm⟩
    have hc0 : c ≠ 0 := by
      intro h0
      have := congrFun h0 5
      simp only [hc, Matrix.cons_val, Pi.zero_apply] at this
      have h5 := hsq2 (R.coeff 5)
      rw [this, ← hRdeg, hRmon.coeff_natDegree] at h5
      simp at h5
    refine ⟨formEval (2 ^ (h - 1) + 2) (wForm (2 ^ (h - 1)) c), (hcw _).2 ⟨c, rfl⟩,
      fun h0 => hc0 (formEval_wForm_eq_zero hτ hτq h0), ?_⟩
    rw [card_supp_formEval, zeroSet_wForm_half hh hq, hZ, card_map, hA]
    omega
  · -- not near-MDS: no codeword of weight `q - 5`
    rintro ⟨hA, -⟩
    unfold AlmostMDS at hA
    rw [Fintype.card_option, hdim] at hA
    obtain ⟨x, hx, hx0, hw⟩ := hA.1
    have := hge x hx hx0
    have hq5 : 6 ≤ Fintype.card F := by omega
    omega

/-- Lemma 5.8, arithmetic part. -/
theorem lem_5_8_1 (h : ℕ) (hh : 5 ≤ h) (j : ℕ) (hj2 : 2 ≤ j) (hjh : j ≤ h - 1) :
    (∃ b δ : ZMod h, ({b, b + δ, b + 2 * δ} : Finset (ZMod h)) = {0, 1, (j : ZMod h)}) ↔
      j = 2 ∨ j = h - 1 ∨ (Odd h ∧ j = (h + 1) / 2) := by
  haveI : Fact (1 < h) := ⟨by omega⟩
  set J : ZMod h := (j : ZMod h) with hJ
  -- translation of the three conditions
  have e1 : J + 1 = 0 ↔ j = h - 1 := by
    have : J + 1 = ((j + 1 : ℕ) : ZMod h) := by push_cast; rfl
    rw [this, show (0 : ZMod h) = ((0 : ℕ) : ZMod h) by simp, ZMod.natCast_eq_natCast_iff',
      Nat.zero_mod]
    constructor
    · intro hm
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega)] at hm
      omega
    · intro he
      rw [show j + 1 = h by omega, Nat.mod_self]
  have e2 : J = 2 ↔ j = 2 := by
    rw [show (2 : ZMod h) = ((2 : ℕ) : ZMod h) by simp, hJ, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (by omega : j < h), Nat.mod_eq_of_lt (by omega : 2 < h)]
  have e3 : 2 * J = 1 ↔ (Odd h ∧ j = (h + 1) / 2) := by
    have : 2 * J = ((2 * j : ℕ) : ZMod h) := by push_cast; rfl
    rw [this, show (1 : ZMod h) = ((1 : ℕ) : ZMod h) by simp, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (by omega : 1 < h)]
    have hdm := Nat.div_add_mod (2 * j) h
    have hk : 2 * j / h < 2 := Nat.div_lt_of_lt_mul (by omega)
    constructor
    · intro hm
      rw [hm] at hdm
      interval_cases hk' : 2 * j / h
      · omega
      · refine ⟨⟨j - 1, by omega⟩, by omega⟩
    · rintro ⟨⟨m, hm⟩, hjm⟩
      have h2j : 2 * j = h + 1 := by omega
      rw [h2j, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < h)]
  have h01 : (0 : ZMod h) ≠ 1 := zero_ne_one
  have hJ0 : J ≠ 0 := by
    intro h0
    rw [hJ, show (0 : ZMod h) = ((0 : ℕ) : ZMod h) by simp, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (by omega : j < h)] at h0
    simp at h0; omega
  have hJ1 : J ≠ 1 := by
    intro h0
    rw [hJ, show (1 : ZMod h) = ((1 : ℕ) : ZMod h) by simp, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (by omega : j < h), Nat.mod_eq_of_lt (by omega : 1 < h)] at h0
    omega
  have hcard3 : ({0, 1, J} : Finset (ZMod h)).card = 3 := by
    rw [card_insert_of_notMem (by simp [h01, Ne.symm hJ0]),
      card_insert_of_notMem (by simp [Ne.symm hJ1]), card_singleton]
  have hle2 : ∀ x y z : ZMod h, (x = y ∨ y = z ∨ x = z) → ({x, y, z} : Finset (ZMod h)).card ≤ 2 := by
    have h2 : ∀ u w : ZMod h, ({u, w} : Finset (ZMod h)).card ≤ 2 := fun u w =>
      (card_insert_le _ _).trans (by simp)
    rintro x y z (rfl | rfl | rfl)
    · exact (card_le_card (by intro w; simp only [mem_insert, mem_singleton]; tauto)).trans (h2 x z)
    · exact (card_le_card (by intro w; simp only [mem_insert, mem_singleton]; tauto)).trans (h2 x y)
    · exact (card_le_card (by intro w; simp only [mem_insert, mem_singleton]; tauto)).trans (h2 x y)
  constructor
  · rintro ⟨b, δ, hS⟩
    have hd1 : b ≠ b + δ := fun hc => by
      have := hle2 b (b + δ) (b + 2 * δ) (Or.inl hc); rw [hS, hcard3] at this; omega
    have hd2 : b + δ ≠ b + 2 * δ := fun hc => by
      have := hle2 b (b + δ) (b + 2 * δ) (Or.inr (Or.inl hc)); rw [hS, hcard3] at this; omega
    have hd3 : b ≠ b + 2 * δ := fun hc => by
      have := hle2 b (b + δ) (b + 2 * δ) (Or.inr (Or.inr hc)); rw [hS, hcard3] at this; omega
    have hb : b ∈ ({0, 1, J} : Finset (ZMod h)) := hS ▸ mem_insert_self _ _
    have hm : b + δ ∈ ({0, 1, J} : Finset (ZMod h)) := hS ▸ by simp
    have he : b + 2 * δ ∈ ({0, 1, J} : Finset (ZMod h)) := hS ▸ by simp
    have key : ∀ x y z : ZMod h, b = x → b + δ = y → b + 2 * δ = z → x + z = 2 * y := by
      rintro x y z rfl rfl rfl; ring
    simp only [mem_insert, mem_singleton] at hb hm he
    rw [← e1, ← e2, ← e3]
    rcases hb with hb | hb | hb <;> rcases hm with hm | hm | hm <;> rcases he with he | he | he <;>
      have key := key _ _ _ hb hm he <;>
      first
        | exact absurd (hb.trans hm.symm) hd1
        | exact absurd (hm.trans he.symm) hd2
        | exact absurd (hb.trans he.symm) hd3
        | (left; linear_combination key)
        | (right; left; linear_combination key)
        | (right; right; linear_combination -key)
  · intro hcase
    rw [← e1, ← e2, ← e3] at hcase
    rcases hcase with hc | hc | hc
    · refine ⟨0, 1, ?_⟩
      rw [hc, zero_add, zero_add, mul_one]
    · refine ⟨J, 1, ?_⟩
      have h2 : J + 2 * 1 = 1 := by linear_combination hc
      rw [hc, h2, insert_comm, pair_comm]
    · refine ⟨0, J, ?_⟩
      rw [zero_add, zero_add, hc, pair_comm]

/-- Lemma 5.8, roots. -/
theorem lem_5_8_2 (h : ℕ) (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj2 : 2 ≤ j)
    (hjh : j ≤ h - 1)
    (hap : ∃ b δ : ZMod h, ({b, b + δ, b + 2 * δ} : Finset (ZMod h)) = {0, 1, (j : ZMod h)})
    (a b c : F) (hL : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    (univ.filter fun x : F => c * x ^ 2 ^ j + a * x ^ 2 + b * x = 0).card ≤ 4 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rcases (lem_5_8_1 h hh j hj2 hjh).1 hap with rfl | rfl | ⟨hodd, hj⟩
  · have := Cited.gowQuinlan (F := F) h 1 hq (Nat.coprime_one_left h) b a c (by tauto)
    convert this using 2
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> intro H <;> linear_combination H
  · have hX : ∀ x : F, (x ^ 2 ^ (h - 1)) ^ 2 = x := by
      intro x
      rw [← pow_mul, ← pow_succ, show h - 1 + 1 = h by omega]
      exact pow_two_pow_card hq x
    have := Cited.gowQuinlan (F := F) h 1 hq (Nat.coprime_one_left h) (c ^ 2) (b ^ 2) (a ^ 2)
      (by
        rintro ⟨h1, h2, h3⟩
        exact hL ⟨(pow_eq_zero_iff two_ne_zero).1 h3, (pow_eq_zero_iff two_ne_zero).1 h2,
          (pow_eq_zero_iff two_ne_zero).1 h1⟩)
    convert this using 2
    ext x
    simp only [mem_filter, mem_univ, true_and]
    have key : (c * x ^ 2 ^ (h - 1) + a * x ^ 2 + b * x) ^ 2 =
        c ^ 2 * x + b ^ 2 * x ^ 2 ^ 1 + a ^ 2 * x ^ 2 ^ (2 * 1) := by
      linear_combination (c * x ^ 2 ^ (h - 1) * a * x ^ 2 + c * x ^ 2 ^ (h - 1) * b * x +
        a * x ^ 2 * b * x) * h2 + c ^ 2 * hX x
    rw [← key, sq_eq_zero_iff]
  · have h2j : 2 * j = h + 1 := by obtain ⟨m, hm⟩ := hodd; omega
    have hcop : Nat.Coprime j h := by
      have hg1 : Nat.gcd j h ∣ 2 * j - h := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left j h) 2)
        (Nat.gcd_dvd_right j h)
      rw [show 2 * j - h = 1 by omega] at hg1
      exact Nat.dvd_one.1 hg1
    have hX : ∀ x : F, x ^ 2 ^ (2 * j) = x ^ 2 := by
      intro x
      rw [h2j, pow_succ, pow_mul, pow_two_pow_card hq x]
    have := Cited.gowQuinlan (F := F) h j hq hcop b c a (by tauto)
    convert this using 2
    ext x
    simp only [mem_filter, mem_univ, true_and]
    rw [hX x]
    constructor <;> intro H <;> linear_combination H

end Twists

end NMDSFourDesigns.Formal
