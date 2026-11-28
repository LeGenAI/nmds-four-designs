import CodingTheoryLib.research.NMDSFourDesigns.Twists
import CodingTheoryLib.research.NMDSFourDesigns.Main
import CodingTheoryLib.research.NMDSFourDesigns.FiveSets
import CodingTheoryLib.research.NMDSFourDesigns.Computed

/-!
# Theorem 5.9 and Theorem 1.3(2)

Theorem 5.9 uses the computed certificate `Computed.trinomialCertificate` (case 1) and the cited theorem
`Cited.bartoliZhou` (case 2). The near-MDS property of `C_4` is derived from Proposition 3.4(1) (any five points
are independent, also for `τ = 4`) and Theorem 4.5(1) (which gives a block of `D_4`), and that of `C_σ` is
Theorem 1.1(1).
-/

set_option linter.unusedSectionVars false

namespace NMDSFourDesigns.Formal

open Finset Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- `D_4` has a block, from Theorem 4.5(1): only five points outside `{∞, 0, 1, c}` are unpaired. -/
theorem dependentSixSets_four_nonempty' {e : ℕ} (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    (dependentSixSets (F := F) 4).Nonempty := by
  have hq32 : 2 ^ 5 ≤ Fintype.card F := hq ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (s := ({0, 1} : Finset F)) (t := univ)
    (by rw [card_univ]; exact lt_of_le_of_lt (card_insert_le _ _) (by simp; omega))
  have hc0 : c ≠ 0 := fun h => hc (by simp [h])
  have hc1 : c ≠ 1 := fun h => hc (by simp [h])
  have h5 := thm_4_5_1 e he hq 4 (Or.inl rfl) c hc0 hc1
  set T : Finset (Option F) := {none, some 0, some 1, some c} with hT
  set U : Finset (Option F) := {some (1 + c), some (c / (1 + c)), some c⁻¹, some (c ^ 2),
    some (c ^ (Fintype.card F / 2))} with hU
  have hTU : (T ∪ U).card < (univ : Finset (Option F)).card := by
    have h1 : T.card ≤ 4 := by
      rw [hT]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    have h2 : U.card ≤ 5 := by
      rw [hU]
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
          (by simp)))))))
    rw [card_univ, Fintype.card_option]
    have := card_union_le T U
    omega
  obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_card_lt_card hTU
  have huT : u ∉ T := fun h => hu (mem_union_left _ h)
  have huU : u ∉ U := fun h => hu (mem_union_right _ h)
  have hnot : u ∉ (univ.filter fun u => u ∉ T ∧ ∀ B ∈ dependentSixSets 4, T ⊆ B → u ∉ B) := by
    rw [h5]; exact huU
  simp only [mem_filter, mem_univ, true_and, not_and, not_forall, not_not] at hnot
  obtain ⟨B, hB, -, -⟩ := hnot huT
  exact ⟨B, hB⟩

/-- `C_4` is near-MDS for odd `h ≥ 5`. -/
theorem nearMDS_four {e : ℕ} (he : 2 ≤ e) (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    NearMDS (evalCode (F := F) 4) := by
  have hq32 : 2 ^ 5 ≤ Fintype.card F := hq ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  refine nearMDS_of (by norm_num) (by omega) ?_ (fun S hS => prop_3_4_1 e he hq 4 (Or.inl rfl) S hS)
    (dependentSixSets_four_nonempty' he hq)
  intro c hc
  exact card_le_of_vanish ((wForm_eq_zero_iff (by norm_num)).not.2 hc) (natDegree_wForm_le 4 c) _
    fun x hx => mem_zeroSet_iff.1 hx

/-- A nonzero `c x^(2^j) + a x² + b x` with at least `8` roots in `F`. -/
def HasTrinomial (F : Type*) [Field F] [Fintype F] [DecidableEq F] (j : ℕ) : Prop :=
  ∃ a b c : F, ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧
    8 ≤ (univ.filter fun x : F => c * x ^ 2 ^ j + a * x ^ 2 + b * x = 0).card

theorem hasTrinomial_of_gcd {h : ℕ} (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) {j : ℕ} (hj : 2 ≤ j)
    (hg : 3 ≤ Nat.gcd (j - 1) h) : HasTrinomial F j := by
  obtain ⟨-, -, -, hk, hcard⟩ := lem_5_7_1 (F := F) h (by omega) hq j (by omega)
  refine ⟨1, 0, 1, by simp, ?_⟩
  have h8 : 8 ≤ 2 ^ Nat.gcd (j - 1) h :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hg
  have heq : (univ.filter fun x : F => 1 * x ^ 2 ^ j + 1 * x ^ 2 + 0 * x = 0) =
      univ.filter fun x : F => x ^ 2 ^ j + x ^ 2 = 0 := by
    ext x; simp
  rw [heq, hk, hcard]
  exact h8

/-- Case 2 of Theorem 5.9, through the cited theorem of Bartoli and Zhou. -/
theorem hasTrinomial_of_BZ {h : ℕ} (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) {j : ℕ} (hj2 : 2 ≤ j)
    (hjh : j ≤ h - 2) (hj2' : j ≠ 2) (hBZ : 4 * j + 2 < h ∨ 4 * (h - j + 1) + 2 < h) : HasTrinomial F j := by
  rcases hBZ with hBZ | hBZ
  · obtain ⟨c₀, c₁, c₂, hc, h8⟩ := Cited.bartoliZhou (F := F) h 1 j hq one_pos (by omega) (by omega) hBZ
    refine ⟨c₁, c₀, c₂, by tauto, ?_⟩
    convert h8 using 2
    ext x
    simp only [mem_filter, mem_univ, true_and, pow_one]
    constructor <;> intro H <;> linear_combination H
  · obtain ⟨c₀, c₁, c₂, hc, h8⟩ := Cited.bartoliZhou (F := F) h (h - j) (h - j + 1) hq (by omega) (by omega)
      (by omega) hBZ
    have hfx : ∀ x : F, x ^ 2 ^ h = x := pow_two_pow_card hq
    have hpow : ∀ y : F, y ^ 2 ^ j = 0 ↔ y = 0 := fun y => pow_eq_zero_iff (by positivity)
    refine ⟨c₂ ^ 2 ^ j, c₁ ^ 2 ^ j, c₀ ^ 2 ^ j, ?_, ?_⟩
    · rw [hpow, hpow, hpow]; tauto
    · convert h8 using 2
      ext x
      simp only [mem_filter, mem_univ, true_and]
      have key : (c₀ * x + c₁ * x ^ 2 ^ (h - j) + c₂ * x ^ 2 ^ (h - j + 1)) ^ 2 ^ j =
          c₀ ^ 2 ^ j * x ^ 2 ^ j + c₂ ^ 2 ^ j * x ^ 2 + c₁ ^ 2 ^ j * x := by
        rw [add_pow_char_pow (p := 2), add_pow_char_pow (p := 2), mul_pow, mul_pow, mul_pow, ← pow_mul,
          ← pow_mul, ← pow_add, ← pow_add, show h - j + j = h by omega, show h - j + 1 + j = h + 1 by omega,
          pow_succ, pow_mul, hfx]
        ring
      rw [← key, hpow]

/-- Case 4 of Theorem 5.9: descent from a subfield, with the certificate for `h'`. -/
theorem hasTrinomial_or_gcd_of_divisor {h : ℕ} (hq : Fintype.card F = 2 ^ h) {j h' : ℕ} (hdvd : h' ∣ h)
    (hh' : 5 ≤ h') (hh'100 : h' ≤ 100) (hj'2 : 2 ≤ j % h') (hj'h : j % h' ≤ h' - 2)
    (hnap : ¬ ∃ b δ : ZMod h', ({b, b + δ, b + 2 * δ} : Finset (ZMod h')) = {0, 1, ((j % h' : ℕ) : ZMod h')}) :
    HasTrinomial F j ∨ 2 ≤ Nat.gcd j h ∨ 3 ≤ Nat.gcd (j - 1) h := by
  have hh0 : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · have := Fintype.one_lt_card (α := F); rw [hq, h0] at this; simp at this
    · exact h0
  have hdm := Nat.div_add_mod j h'
  generalize hm : h' * (j / h') = m at hdm
  have hmd : h' ∣ m := hm ▸ dvd_mul_right _ _
  by_cases hg1 : 2 ≤ Nat.gcd (j % h') h'
  · right; left
    have hd : Nat.gcd (j % h') h' ∣ Nat.gcd j h := by
      refine Nat.dvd_gcd ?_ ((Nat.gcd_dvd_right _ _).trans hdvd)
      have : Nat.gcd (j % h') h' ∣ m + j % h' :=
        dvd_add ((Nat.gcd_dvd_right _ _).trans hmd) (Nat.gcd_dvd_left _ _)
      rwa [hdm] at this
    exact le_trans hg1 (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hh0) hd)
  by_cases hg2 : 3 ≤ Nat.gcd (j % h' - 1) h'
  · right; right
    have hd : Nat.gcd (j % h' - 1) h' ∣ Nat.gcd (j - 1) h := by
      refine Nat.dvd_gcd ?_ ((Nat.gcd_dvd_right _ _).trans hdvd)
      have h1 : j - 1 = m + (j % h' - 1) := by omega
      have : Nat.gcd (j % h' - 1) h' ∣ m + (j % h' - 1) :=
        dvd_add ((Nat.gcd_dvd_right _ _).trans hmd) (Nat.gcd_dvd_left _ _)
      rwa [← h1] at this
    exact le_trans hg2 (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hh0) hd)
  left
  letI := Fintype.ofFinite (GaloisField 2 h')
  classical
  have hK : Fintype.card (GaloisField 2 h') = 2 ^ h' := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 h' (by omega)]
  have hg1' : Nat.gcd (j % h') h' = 1 := by
    have := Nat.gcd_pos_of_pos_right (j % h') (by omega : 0 < h'); omega
  obtain ⟨a, b, h8⟩ := Computed.trinomialCertificate (F := GaloisField 2 h') h' (j % h') hK hh' hh'100 hj'2
    hj'h hnap hg1' (by omega)
  obtain ⟨ι⟩ := exists_ringHom_of_dvd (K := GaloisField 2 h') hq hK hdvd
  have h8' := lem_5_7_2 (F := F) (K := GaloisField 2 h') h h' j (j % h') hq hK hdvd (Nat.mod_mod _ _).symm ι a b h8
  refine ⟨ι a, ι b, 1, by simp, ?_⟩
  simpa using h8'

/-- Theorem 5.9. -/
theorem thm_5_9 (h : ℕ) (hh : 5 ≤ h) (hq : Fintype.card F = 2 ^ h) (j : ℕ) (hj2 : 2 ≤ j)
    (hjh : j ≤ h - 2)
    (hcase : h ≤ 100 ∨ (4 * j + 2 < h ∨ 4 * (h - j + 1) + 2 < h) ∨
      (2 ≤ Nat.gcd j h ∨ 3 ≤ Nat.gcd (j - 1) h) ∨
      ∃ h', h' ∣ h ∧ 5 ≤ h' ∧ h' ≤ 100 ∧ 2 ≤ j % h' ∧ j % h' ≤ h' - 2 ∧
        ¬ ∃ b δ : ZMod h', ({b, b + δ, b + 2 * δ} : Finset (ZMod h')) = {0, 1, ((j % h' : ℕ) : ZMod h')}) :
    NearMDS (evalCode (F := F) (2 ^ j)) ↔ Odd h ∧ (j = 2 ∨ j = (h + 1) / 2) := by
  obtain ⟨hτ, hτq⟩ := tau_bounds hh hq hj2 (by omega : j ≤ h - 1)
  constructor
  · intro hN
    have hg1 : Nat.gcd j h = 1 := by
      by_contra hne
      have : 2 ≤ Nat.gcd j h := by have := Nat.gcd_pos_of_pos_right j (by omega : 0 < h); omega
      exact (lem_5_5_3 h hh hq j hj2 (by omega) this).2 hN
    have notri : ¬ HasTrinomial F j := by
      rintro ⟨a, b, c, hL, h8⟩
      exact (lem_5_6 h hh hq j hj2 (by omega) a b c hL h8).2 hN
    have hng : ¬ 3 ≤ Nat.gcd (j - 1) h := fun hg => notri (hasTrinomial_of_gcd hh hq hj2 hg)
    have hAP : ∃ b δ : ZMod h, ({b, b + δ, b + 2 * δ} : Finset (ZMod h)) = {0, 1, (j : ZMod h)} := by
      by_contra hnap
      have hj2' : j ≠ 2 := fun h2 => hnap ((lem_5_8_1 h hh j hj2 (by omega)).2 (Or.inl h2))
      rcases hcase with h100 | hBZ | hgcd | ⟨h', hdvd, hh', hh'100, hj'2, hj'h, hnap'⟩
      · exact notri (by
          obtain ⟨a, b, h8⟩ := Computed.trinomialCertificate (F := F) h j hq hh h100 hj2 hjh hnap hg1
            (by omega)
          exact ⟨a, b, 1, by simp, by simpa using h8⟩)
      · exact notri (hasTrinomial_of_BZ hh hq hj2 hjh hj2' hBZ)
      · omega
      · rcases hasTrinomial_or_gcd_of_divisor hq hdvd hh' hh'100 hj'2 hj'h hnap' with ht | hg | hg
        · exact notri ht
        · omega
        · exact hng hg
    rcases (lem_5_8_1 h hh j hj2 (by omega)).1 hAP with rfl | hj | ⟨hodd, hj⟩
    · refine ⟨?_, Or.inl rfl⟩
      rw [Nat.odd_iff]
      by_contra hev
      have h2 : 2 ∣ h := by omega
      have := Nat.dvd_gcd (dvd_refl 2) h2
      rw [hg1] at this
      omega
    · omega
    · exact ⟨hodd, Or.inr hj⟩
  · rintro ⟨⟨e, he⟩, hj | hj⟩
    · subst hj
      have hq' : Fintype.card F = 2 ^ (2 * e + 1) := by rw [hq, he]
      exact nearMDS_four (by omega) hq'
    · have hq' : Fintype.card F = 2 ^ (2 * e + 1) := by rw [hq, he]
      have hj' : j = e + 1 := by omega
      subst hj'
      exact (thm_1_1_1 e (by omega) hq').2.2.2.2

/-- Theorem 1.3(2). -/
theorem thm_1_3_2 (h : ℕ) (hh : 5 ≤ h) (hh100 : h ≤ 100) (hq : Fintype.card F = 2 ^ h) (j : ℕ)
    (hj2 : 2 ≤ j) (hjh : j ≤ h - 1) :
    NearMDS (evalCode (F := F) (2 ^ j)) ↔ Odd h ∧ (j = 2 ∨ j = (h + 1) / 2) := by
  by_cases hj : j = h - 1
  · subst hj
    have := (lem_5_5_2 h hh hq).2.2
    constructor
    · intro hN; exact absurd hN this
    · rintro ⟨-, hj | hj⟩ <;> omega
  · exact thm_5_9 h hh hq j hj2 (by omega) (Or.inl hh100)

end NMDSFourDesigns.Formal
