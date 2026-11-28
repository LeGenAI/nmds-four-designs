import CodingTheoryLib.research.NMDSFourDesigns.Defs

/-!
# Lemma 2.5: the exponent `σ`

`h = 2e + 1`, `q = 2^h`, `s = 2^e`, `σ = 2s`. Then `σ² = 2q ≡ 2` and `sσ = q ≡ 1 (mod q - 1)`, so
`t ↦ t^σ` and `t ↦ t^s` are mutually inverse automorphisms of `F_q`.
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

theorem lem_2_5_arith (e : ℕ) (he : 2 ≤ e) :
    (2 ^ (e + 1)) ^ 2 = 2 * 2 ^ (2 * e + 1) ∧
      (2 ^ (e + 1)) ^ 2 % (2 ^ (2 * e + 1) - 1) = 2 ∧
      2 ^ e * 2 ^ (e + 1) % (2 ^ (2 * e + 1) - 1) = 1 := by
  have hsq : (2 ^ (e + 1)) ^ 2 = 2 * 2 ^ (2 * e + 1) := by ring
  have hsσ : 2 ^ e * 2 ^ (e + 1) = 2 ^ (2 * e + 1) := by ring
  have hq : 32 ≤ 2 ^ (2 * e + 1) := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 * e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set m := 2 ^ (2 * e + 1) - 1 with hm
  have hqm : 2 ^ (2 * e + 1) = m + 1 := by omega
  refine ⟨hsq, ?_, ?_⟩
  · rw [hsq, hqm, show 2 * (m + 1) = 2 + m * 2 by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [hsσ, hqm, show m + 1 = 1 + m * 1 by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

/-- A field with `2^h` elements has characteristic `2`. -/
theorem charP_two_of_card {F : Type*} [Field F] [Fintype F] (h : ℕ) (hq : Fintype.card F = 2 ^ h) :
    CharP F 2 := by
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI := hp
  have hprime : p.Prime := CharP.char_is_prime F p
  haveI := Fact.mk hprime
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  have hdvd : p ∣ 2 ^ h := by
    rw [← hq, hn]
    exact dvd_pow_self p (by have := n.pos; omega)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).1 (hprime.dvd_of_dvd_pow hdvd)
  exact hp2 ▸ hp

theorem pow_card_of_card {F : Type*} [Field F] [Fintype F] (h : ℕ) (hq : Fintype.card F = 2 ^ h)
    (t : F) : t ^ 2 ^ h = t := by
  rw [← hq]
  exact FiniteField.pow_card t

theorem lem_2_5_field {F : Type*} [Field F] [Fintype F] (e : ℕ) (he : 2 ≤ e)
    (hq : Fintype.card F = 2 ^ (2 * e + 1)) :
    (∀ t : F, (t ^ 2 ^ (e + 1)) ^ 2 ^ e = t ∧ (t ^ 2 ^ e) ^ 2 ^ (e + 1) = t ∧
      (t ^ 2 ^ (e + 1)) ^ 2 ^ (e + 1) = t ^ 2) ∧
      ∃ φ : F ≃+* F, ∀ t, φ t = t ^ 2 ^ (e + 1) ∧ φ.symm t = t ^ 2 ^ e := by
  haveI := charP_two_of_card (2 * e + 1) hq
  have hcard := pow_card_of_card (F := F) (2 * e + 1) hq
  have h1 : ∀ t : F, (t ^ 2 ^ (e + 1)) ^ 2 ^ e = t := fun t => by
    rw [← pow_mul, show 2 ^ (e + 1) * 2 ^ e = 2 ^ (2 * e + 1) by ring, hcard]
  have h2 : ∀ t : F, (t ^ 2 ^ e) ^ 2 ^ (e + 1) = t := fun t => by
    rw [← pow_mul, show 2 ^ e * 2 ^ (e + 1) = 2 ^ (2 * e + 1) by ring, hcard]
  have h3 : ∀ t : F, (t ^ 2 ^ (e + 1)) ^ 2 ^ (e + 1) = t ^ 2 := fun t => by
    rw [← pow_mul, show 2 ^ (e + 1) * 2 ^ (e + 1) = 2 ^ (2 * e + 1) * 2 by ring, pow_mul, hcard]
  refine ⟨fun t => ⟨h1 t, h2 t, h3 t⟩, ?_⟩
  let f : F →+* F := iterateFrobenius F 2 (e + 1)
  have hf : ∀ t, f t = t ^ 2 ^ (e + 1) := fun t => iterateFrobenius_def 2 (e + 1) t
  have hbij : Function.Bijective f := by
    refine ⟨f.injective, fun t => ⟨t ^ 2 ^ e, ?_⟩⟩
    rw [hf, h2]
  refine ⟨RingEquiv.ofBijective f hbij, fun t => ⟨hf t, ?_⟩⟩
  apply (RingEquiv.ofBijective f hbij).injective
  rw [RingEquiv.apply_symm_apply]
  change t = f (t ^ 2 ^ e)
  rw [hf, h2]

end NMDSFourDesigns.Formal
