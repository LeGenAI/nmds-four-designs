import CodingTheoryLib.research.NMDSFourDesigns.Induced
import CodingTheoryLib.research.NMDSFourDesigns.Closed
import CodingTheoryLib.research.NMDSFourDesigns.Weights
import CodingTheoryLib.research.NMDSFourDesigns.Twists
import CodingTheoryLib.research.NMDSFourDesigns.CitedUnique

/-!
# Proposition 5.4 and Theorem 1.3(1)

Proposition 5.4 from Lemmas 5.2 and 5.3 (for `d ≢ 0`) and the cited theorem `Cited.dtt21Theorem11` (for `d ≡ 0`);
Theorem 1.3(1) from Lemma 5.1 and Proposition 5.4.
-/

set_option linter.unusedSectionVars false

namespace NMDSFourDesigns.Formal

open Finset

namespace Twisted

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- A field automorphism applied to every coordinate, as a semilinear map. -/
def coordMap (φ : F ≃+* F) : (Option F → F) →ₛₗ[(φ : F →+* F)] (Option F → F) where
  toFun x := fun P => φ (x P)
  map_add' x y := by funext P; simp
  map_smul' c x := by funext P; simp

theorem coordMap_apply (φ : F ≃+* F) (x : Option F → F) (P : Option F) : coordMap φ x P = φ (x P) := rfl

theorem digitLE_le {b a : ℕ} (h : DigitLE b a) : b ≤ a := by
  have : b &&& a = b := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_land]
    cases hb : b.testBit i
    · simp
    · simp [h i hb]
  rw [← this]
  exact Nat.and_le_right

/-- `M_d` depends on `d` only modulo `q - 1`. -/
theorem Md_mod {h : ℕ} (hq : Fintype.card F = 2 ^ h) (d : ℕ) : Md (F := F) d = Md (d % (2 ^ h - 1)) := by
  have key : ∀ c : F, c ≠ 0 → c ^ d = c ^ (d % (2 ^ h - 1)) := by
    intro c hc
    have h1 : c ^ (2 ^ h - 1) = 1 := by rw [← hq]; exact FiniteField.pow_card_sub_one_eq_one c hc
    conv_lhs => rw [← Nat.div_add_mod d (2 ^ h - 1), pow_add, pow_mul, h1, one_pow, one_mul]
  ext f
  simp only [Induced.mem_Md]
  constructor
  · rintro ⟨h0, hf⟩
    exact ⟨h0, fun c v hc => by rw [hf c v hc, key c hc]⟩
  · rintro ⟨h0, hf⟩
    exact ⟨h0, fun c v hc => by rw [hf c v hc, key c hc]⟩

/-- Evaluation is injective on `M_d`. -/
theorem evalAt_injOn {d : ℕ} {f g : (Fin 2 → F) → F} (hf : f ∈ Md d) (hg : g ∈ Md d)
    (hfg : evalAt f = evalAt g) : f = g := by
  funext v
  by_cases hv : v = 0
  · subst hv; rw [(Induced.mem_Md.1 hf).1, (Induced.mem_Md.1 hg).1]
  · rw [Induced.Md_apply hf hv, Induced.Md_apply hg hv]
    congr 1
    exact congrFun hfg _

theorem finrank_map_evalAt {d : ℕ} {W : Submodule F ((Fin 2 → F) → F)} (hW : W ≤ Md d) :
    Module.finrank F (W.map evalAt) = Module.finrank F W := by
  have hinj : Function.Injective (evalAt.comp W.subtype) := by
    intro f g hfg
    exact Subtype.ext (evalAt_injOn (hW f.2) (hW g.2) hfg)
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]

theorem map_evalAt_Md (d : ℕ) : (Md (F := F) d).map evalAt = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨f, hf, rfl⟩ := Induced.evalAt_surj (F := F) d x
  exact Submodule.mem_map_of_mem hf

theorem finrank_dual_rep :
    Module.finrank F (dualCode (Submodule.span F {fun _ : Option F => (1 : F)})) = Fintype.card F := by
  let ψ : (Option F → F) →ₗ[F] F :=
    { toFun := fun y => ∑ P, y P
      map_add' := fun y z => by simp [sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_sum] }
  have hker : dualCode (Submodule.span F {fun _ : Option F => (1 : F)}) = LinearMap.ker ψ := by
    ext y
    rw [LinearMap.mem_ker]
    constructor
    · intro hy
      have := hy (fun _ => 1) (Submodule.subset_span rfl)
      simpa [ψ] using this
    · intro hy x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have : ∑ P, y P = 0 := hy
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      rw [← mul_sum, this, mul_zero]
  have hsurj : LinearMap.range ψ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Pi.single none c, by simp [ψ]⟩
  have := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hsurj, finrank_top, Module.finrank_self, ← hker, Module.finrank_fintype_fun_eq_card,
    Fintype.card_option] at this
  omega

/-- The rows of the generator matrix of `C_τ` are the evaluations of the `m_a`, `a ∈ T_j`, of degree `τ + 2`. -/
theorem evalCode_eq_span_mono {j : ℕ} (hj : 2 ≤ j) :
    evalCode (F := F) (2 ^ j) =
      Submodule.span F ((fun a => evalAt (monoMd (F := F) (2 ^ j + 2) a)) '' ↑(expSet j)) := by
  have hτ : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  unfold evalCode
  congr 1
  have hrow : ∀ i : Fin 6, (fun x : Option F => column (2 ^ j) x i) =
      evalAt (monoMd (F := F) (2 ^ j + 2) (wExp (2 ^ j) i)) := by
    intro i
    funext P
    rcases P with _ | t
    · rw [Induced.evalAt_apply]
      show (Pi.single 5 1 : Fin 6 → F) i = monoMd (2 ^ j + 2) (wExp (2 ^ j) i) ![1, 0]
      simp only [monoMd, Matrix.cons_val_one, Matrix.head_cons, ne_eq, not_true_eq_false, if_false,
        Matrix.cons_val_zero, one_pow]
      by_cases hi : i = 5
      · subst hi; simp [wExp]
      · have hlt : wExp (2 ^ j) i < 2 ^ j + 2 := by
          fin_cases i <;> simp [wExp] at hi ⊢ <;> omega
        rw [Pi.single_apply, if_neg hi, if_neg hlt.ne]
    · simp [column, Induced.evalAt_apply, homVec, monoMd]
  have hT : (↑(expSet j) : Set ℕ) = Set.range (wExp (2 ^ j)) := by
    ext a
    simp only [expSet, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [wExp]
  rw [hT, ← Set.range_comp]
  exact congrArg Set.range (funext hrow)

end Twisted

open Twisted in
/-- Proposition 5.4. -/
theorem prop_5_4 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (d : ℕ) (W : Submodule F ((Fin 2 → F) → F)) (hW : IsGLSubmodule d W)
    (hdim : Module.finrank F W = 6) :
    ∃ (φ : F ≃+* F) (j : ℕ), 2 ≤ j ∧ j ≤ h - 1 ∧
      (fun x : Option F → F => fun P => φ (x P)) '' (W.map evalAt : Set (Option F → F)) =
        (evalCode (F := F) (2 ^ j) : Set (Option F → F)) := by
  classical
  set N := 2 ^ h - 1 with hN
  have hq32 : 32 ≤ 2 ^ h := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hh)
  have hcardq : Fintype.card F = N + 1 := by omega
  have hV6 : Module.finrank F (W.map evalAt) = 6 := by rw [finrank_map_evalAt hW.1, hdim]
  obtain ⟨d', hd'⟩ : ∃ d', d' = d % N := ⟨_, rfl⟩
  have hWd' : IsGLSubmodule d' W := ⟨by rw [hd', ← Md_mod hq]; exact hW.1, hW.2⟩
  rcases Nat.eq_zero_or_pos d' with h0 | hpos
  · -- `d ≡ 0`: the permutation action; no invariant subspace of dimension 6
    exfalso
    rw [h0] at hWd'
    have hinv : ∀ π ∈ PGL2 F, ∀ x ∈ W.map evalAt, (fun P => x (π.symm P)) ∈ W.map evalAt := by
      intro π hπ x hx
      obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hx
      obtain ⟨g, hg⟩ := Induced.piGL_surj (⟨π, hπ⟩ : PGL2 F)
      refine Submodule.mem_map.2 ⟨glAct g f, hWd'.2 g f hf, ?_⟩
      funext Q
      rw [Induced.evalAt_glAct (hWd'.1 hf), pow_zero, one_mul, ← Induced.piGL_symm_apply, hg]
    rcases Cited.dtt21Theorem11 (F := F) h (by omega) hq _ hinv with hb | ht | hr | hd
    · rw [hb, finrank_bot] at hV6; omega
    · rw [ht, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hV6; omega
    · rw [hr, finrank_span_singleton (by intro h1; have := congrFun h1 none; simp at this)] at hV6
      omega
    · rw [hd, finrank_dual_rep] at hV6; omega
  · have hd'N : d' < N := hd' ▸ Nat.mod_lt _ (by omega)
    -- some `m_a` with `a ∉ {0, d'}` lies in `W`
    have hex : ∃ a₀, a₀ ≤ 2 ^ h - 2 ∧ a₀ ≠ 0 ∧ a₀ ≠ d' ∧ monoMd (F := F) d' a₀ ∈ W := by
      by_contra hno
      push_neg at hno
      have := finrank_le_four_of_no_mono (F := F) h hh hq d' hpos (by omega) W hWd'
        (fun a ha ha0 had => hno a ha ha0 had)
      omega
    obtain ⟨a₀, ha₀, ha₀0, ha₀d, hm⟩ := hex
    have hWne : W ≠ Md d' := by
      intro heq
      have := congrArg (fun U => Module.finrank F (U.map evalAt)) heq
      simp only at this
      rw [hV6, map_evalAt_Md, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at this
      omega
    obtain ⟨hspan, hm0, hmd, hdown, hrefl⟩ :=
      lem_5_2 (F := F) h hh hq d' hpos (by omega) W hWd' hWne a₀ ha₀ ha₀0 ha₀d hm
    set S := (range (2 ^ h - 1)).filter fun a => monoMd (F := F) d' a ∈ W with hS
    have hSsub : S ⊆ range (2 ^ h - 1) := filter_subset _ _
    have hScard : S.card = 6 := by
      rw [← hdim, hspan, finrank_span_monoMd h hh hq d' hpos (by omega) S hSsub]
    have hmemS : ∀ a, a ∈ S ↔ a < N ∧ monoMd (F := F) d' a ∈ W := by
      intro a; rw [hS, mem_filter, mem_range]
    obtain ⟨k, j, hj2, hjh, hSeq, hdk⟩ := lem_5_3 h hh d' hpos (by omega) S hSsub hScard
      ((hmemS 0).2 ⟨by omega, hm0⟩) ((hmemS d').2 ⟨hd'N, hmd⟩)
      (fun a ha b hb => (hmemS b).2 ⟨lt_of_le_of_lt (digitLE_le hb) ((hmemS a).1 ha).1,
        hdown a (by have := ((hmemS a).1 ha).1; omega) ((hmemS a).1 ha).2 b hb⟩)
      (fun a ha => (hmemS _).2 ⟨Nat.mod_lt _ (by omega),
        hrefl a (by have := ((hmemS a).1 ha).1; omega) ((hmemS a).1 ha).2⟩)
    -- the Frobenius twist
    set Fr : F ≃+* F := iterateFrobeniusEquiv F 2 k with hFr
    have hFr_apply : ∀ y : F, Fr y = y ^ 2 ^ k := fun y => by
      rw [hFr, coe_iterateFrobeniusEquiv, iterateFrobenius_def]
    have hcop : Nat.Coprime (2 ^ k) N := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left]
      rw [hN, Nat.odd_sub (by omega)]
      simp [Nat.even_pow, show h ≠ 0 by omega]
    set D := 2 ^ j + 2 with hD
    have hDN : D < N := by
      have : 2 ^ j ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) hjh
      have : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have hexpN : ∀ a ∈ expSet j, a ≤ D := by
      intro a ha
      simp only [expSet, mem_insert, mem_singleton] at ha
      have hpj : 4 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj2)
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hD] <;> omega
    have hclaimA : ∀ a ∈ expSet j, evalAt (monoMd (F := F) d' (2 ^ k * a % N)) =
        coordMap Fr (evalAt (monoMd (F := F) D a)) := by
      intro a ha
      have haN : a < N := lt_of_le_of_lt (hexpN a ha) hDN
      funext P
      rw [coordMap_apply]
      rcases P with _ | t
      · simp only [Induced.evalAt_apply, homVec, monoMd]
        simp only [Matrix.cons_val_one, Matrix.head_cons, ne_eq, not_true_eq_false, if_false,
          Matrix.cons_val_zero, one_pow]
        have hiff : 2 ^ k * a % N = d' ↔ a = D := by
          constructor
          · intro he
            have h1 : 2 ^ k * a ≡ 2 ^ k * D [MOD N] := by
              rw [Nat.ModEq, he, hdk]
            have h2 := Nat.ModEq.cancel_left_of_coprime (by
              rw [Nat.gcd_comm]; exact hcop) h1
            rw [Nat.ModEq, Nat.mod_eq_of_lt haN, Nat.mod_eq_of_lt hDN] at h2
            exact h2
          · rintro rfl
            rw [hdk]
        by_cases haD : a = D
        · rw [if_pos (hiff.2 haD), if_pos haD, map_one]
        · rw [if_neg (fun he => haD (hiff.1 he)), if_neg haD, map_zero]
      · simp only [Induced.evalAt_apply, homVec, monoMd]
        simp only [Matrix.cons_val_one, Matrix.head_cons, ne_eq, one_ne_zero, not_false_eq_true,
          if_true, one_pow, Matrix.cons_val_zero, div_one, one_mul]
        rw [hFr_apply, ← pow_mul, mul_comm a]
        by_cases ht : t = 0
        · subst ht
          rcases Nat.eq_zero_or_pos a with ha0 | ha0
          · subst ha0; simp
          · have h1 : 2 ^ k * a % N ≠ 0 := by
              intro h0
              have : N ∣ a := (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop)
                (Nat.dvd_of_mod_eq_zero h0))
              exact absurd (Nat.le_of_dvd ha0 this) (by omega)
            rw [zero_pow h1, zero_pow (by positivity)]
        · have h1 : t ^ N = 1 := by
            rw [hN, ← hq]; exact FiniteField.pow_card_sub_one_eq_one t ht
          conv_rhs => rw [← Nat.div_add_mod (2 ^ k * a) N, pow_add, pow_mul, h1, one_pow, one_mul]
    -- the image of `W` is the Frobenius twist of `C_{2^j}`
    have hX : (fun a => evalAt (monoMd (F := F) d' a)) '' ↑S =
        coordMap Fr '' ((fun a => evalAt (monoMd (F := F) D a)) '' ↑(expSet j)) := by
      rw [hSeq, coe_image, Set.image_image, Set.image_image]
      exact Set.image_congr (fun a ha => hclaimA a ha)
    haveI : RingHomSurjective (Fr : F →+* F) := ⟨Fr.surjective⟩
    have hWmap : W.map evalAt =
        (Submodule.span F ((fun a => evalAt (monoMd (F := F) D a)) '' ↑(expSet j))).map (coordMap Fr) := by
      rw [Submodule.map_span, ← hX]
      conv_lhs => rw [hspan]
      rw [Submodule.map_span, Set.image_image]
    refine ⟨Fr.symm, j, hj2, hjh, ?_⟩
    rw [hWmap, Submodule.map_coe, Set.image_image, evalCode_eq_span_mono hj2]
    have : (fun x : Option F → F => fun P => Fr.symm (coordMap Fr x P)) = id := by
      funext x P; simp [coordMap_apply]
    rw [this, Set.image_id]

theorem finrank_map_inj {F : Type*} [Field F] {M M' : Type*} [AddCommGroup M] [Module F M] [AddCommGroup M']
    [Module F M'] (f : M →ₗ[F] M') (hf : Function.Injective f) (C : Submodule F M) :
    Module.finrank F (C.map f) = Module.finrank F C := by
  have hinj : Function.Injective (f.comp C.subtype) := hf.comp Subtype.val_injective
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]

/-- Theorem 1.3(1). -/
theorem thm_1_3_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (h : ℕ) (hh : 5 ≤ h)
    (hq : Fintype.card F = 2 ^ h) (ρ : PGL2 F →* ((Option F → F) ≃ₗ[F] (Option F → F)))
    (hρ : IsMonomialAction ρ) (C : Submodule F (Option F → F)) (hC : Module.finrank F C = 6)
    (hinv : ∀ g : PGL2 F, ∀ x ∈ C, ρ g x ∈ C) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ h - 1 ∧ SemilinearlyEquivalent C (evalCode (F := F) (2 ^ j)) := by
  obtain ⟨d, r, hdr⟩ := lem_5_1 h hh hq ρ hρ
  obtain ⟨W, hW, hCW⟩ := (hdr C).1 hinv
  have hW6 : Module.finrank F W = 6 := by
    rw [← Twisted.finrank_map_evalAt hW.1, ← hCW, finrank_map_inj _ (Induced.rescale_injective r), hC]
  obtain ⟨φ, j, hj2, hjh, himg⟩ := prop_5_4 h hh hq d W hW hW6
  refine ⟨j, hj2, hjh, Equiv.refl _, fun P => Units.map φ.toMonoidHom (r P), φ, ?_⟩
  have hcomp : semilinearMap (Equiv.refl (Option F)) (fun P => Units.map φ.toMonoidHom (r P)) φ =
      (fun x : Option F → F => fun P => φ (x P)) ∘ rescale r := by
    funext x P
    simp [semilinearMap, Induced.rescale_apply, map_mul]
  rw [hcomp, Set.image_comp, ← Submodule.map_coe, hCW]
  exact himg

end NMDSFourDesigns.Formal
