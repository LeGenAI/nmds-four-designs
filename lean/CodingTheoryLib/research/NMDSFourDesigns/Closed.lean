import CodingTheoryLib.research.NMDSFourDesigns.DefsUnique

/-!
# Lemma 5.3: the closed six-element exponent sets

Let `q = 2^h` with `h ≥ 5`, and let `S ⊆ [0, q - 2]` be a six-element set containing `0` and `d`,
closed under `b ⪯ a` (binary digits) and under the reflection `a ↦ (d - a) mod (q - 1)`.
Then, up to multiplication by a power of `2` modulo `q - 1`, `S = T_j` and `d = 2^j + 2`.

The proof follows the paper. Multiplication by `2` modulo `q - 1` rotates the binary digits, so it
preserves all hypotheses; this reduces to `d = 1` (impossible) and `d = 1 + 2^u`. The reflection is
used in the symmetric form `a + b ≡ d (mod q - 1)`, which for `a, b < q - 1` is the linear condition
`a + b = d ∨ a + b = d + (q - 1)`.
-/

namespace NMDSFourDesigns.Formal

open Finset

/-! ### Binary digits -/

private lemma tb_two {i j : ℕ} (hij : i < j) (n : ℕ) :
    (2 ^ i + 2 ^ j).testBit n = decide (n = i ∨ n = j) := by
  rw [add_comm]
  rcases lt_trichotomy n j with hn | rfl | hn
  · rw [Nat.testBit_two_pow_add_gt hn, Nat.testBit_two_pow]
    by_cases hni : n = i
    · subst hni; simp
    · simp [hni, Ne.symm hni, hn.ne]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_two_pow]
    simp [hij.ne]
  · rw [Nat.testBit_eq_false_of_lt]
    · symm; simp only [decide_eq_false_iff_not]; omega
    · calc 2 ^ j + 2 ^ i < 2 ^ j + 2 ^ j := by
            have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr hij; omega
        _ = 2 ^ (j + 1) := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

private lemma tb_two_left {i j : ℕ} (hij : i < j) : (2 ^ i + 2 ^ j).testBit i := by
  rw [tb_two hij]; simp

private lemma tb_two_right {i j : ℕ} (hij : i < j) : (2 ^ i + 2 ^ j).testBit j := by
  rw [tb_two hij]; simp

private lemma tb_bounds (x i m : ℕ) (h1 : (2 * m + 1) * 2 ^ i ≤ x) (h2 : x < (2 * m + 2) * 2 ^ i) :
    x.testBit i = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le h1 (by simpa using h2)]
  exact decide_eq_true (by omega)

private lemma exp_lt {m n : ℕ} (h : 2 ^ m < 2 ^ n) : m < n :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).mp h

private lemma pow_lt_pow' {m n : ℕ} (h : m < n) : 2 * 2 ^ m ≤ 2 ^ n := by
  calc 2 * 2 ^ m = 2 ^ (m + 1) := by ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h

private lemma pow_one_or_even (w : ℕ) : 2 ^ w = 1 ∨ 2 ^ w % 2 = 0 := by
  rcases w with _ | w
  · left; rfl
  · right; have := pow_succ 2 w; omega

private lemma digitLE_two_pow {a m : ℕ} (hm : a.testBit m) : DigitLE (2 ^ m) a := by
  intro n hn
  rw [Nat.testBit_two_pow] at hn
  have : m = n := of_decide_eq_true hn
  subst this; exact hm

private lemma digitLE_two_pow_add {a m n : ℕ} (hmn : m < n) (hm : a.testBit m)
    (hn : a.testBit n) : DigitLE (2 ^ m + 2 ^ n) a := by
  intro i hi
  rw [tb_two hmn] at hi
  rcases of_decide_eq_true hi with rfl | rfl <;> assumption

private lemma digitLE_le {a b : ℕ} (h : DigitLE b a) : b ≤ a := Nat.le_of_testBit h

/-! ### Counting -/

private lemma length_le_card {S : Finset ℕ} (l : List ℕ) (hl : l.Nodup) (hsub : ∀ x ∈ l, x ∈ S) :
    l.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup hl]
  exact card_le_card (fun x hx => hsub x (List.mem_toFinset.mp hx))

/-- An element of `S` has at most two binary digits equal to `1`: otherwise `S` would contain
seven elements below it. -/
private lemma noThree {S : Finset ℕ} (hcard : S.card = 6)
    (hdown : ∀ a ∈ S, ∀ b, DigitLE b a → b ∈ S) {a : ℕ} (ha : a ∈ S) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hi : a.testBit i) (hj : a.testBit j) (hk : a.testBit k) :
    False := by
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h2 := pow_lt_pow' hij
  have h3 := pow_lt_pow' hjk
  have := length_le_card (S := S) [0, 2 ^ i, 2 ^ j, 2 ^ k, 2 ^ i + 2 ^ j, 2 ^ i + 2 ^ k, 2 ^ j + 2 ^ k]
    (by simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, List.nodup_nil, or_false,
      not_false_eq_true, and_true]; omega)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hdown a ha 0 (fun n hn => by simp at hn)
      · exact hdown a ha _ (digitLE_two_pow hi)
      · exact hdown a ha _ (digitLE_two_pow hj)
      · exact hdown a ha _ (digitLE_two_pow hk)
      · exact hdown a ha _ (digitLE_two_pow_add hij hi hj)
      · exact hdown a ha _ (digitLE_two_pow_add (hij.trans hjk) hi hk)
      · exact hdown a ha _ (digitLE_two_pow_add hjk hj hk))
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- A nonzero number with no three binary digits equal to `1` is `2^w` or `2^v + 2^w`, `v < w`. -/
private lemma form_of_noThree {a : ℕ} (ha : a ≠ 0)
    (h3 : ∀ i j k, i < j → j < k → a.testBit i → a.testBit j → a.testBit k → False) :
    (∃ w, a = 2 ^ w) ∨ (∃ v w, v < w ∧ a = 2 ^ v + 2 ^ w) := by
  have hw1 := Nat.pow_log_le_self 2 ha
  have hw2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  generalize Nat.log 2 a = w at hw1 hw2
  rw [Nat.succ_eq_add_one, pow_succ] at hw2
  by_cases hr : a = 2 ^ w
  · exact Or.inl ⟨w, hr⟩
  have hr0 : a - 2 ^ w ≠ 0 := by omega
  have hv1 := Nat.pow_log_le_self 2 hr0
  have hv2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (a - 2 ^ w)
  generalize Nat.log 2 (a - 2 ^ w) = v at hv1 hv2
  rw [Nat.succ_eq_add_one, pow_succ] at hv2
  have hvw : v < w := exp_lt (by omega)
  by_cases hs : a - 2 ^ w = 2 ^ v
  · exact Or.inr ⟨v, w, hvw, by omega⟩
  exfalso
  obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero (show a - 2 ^ w - 2 ^ v ≠ 0 by omega)
  have htv : t < v := by
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt] at ht
    · exact absurd ht (by simp)
    · calc a - 2 ^ w - 2 ^ v < 2 ^ v := by omega
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrep : a = 2 ^ w + (2 ^ v + (a - 2 ^ w - 2 ^ v)) := by omega
  apply h3 t v w htv hvw
  · rw [hrep, Nat.testBit_two_pow_add_gt (htv.trans hvw), Nat.testBit_two_pow_add_gt htv]
    exact ht
  · rw [hrep, Nat.testBit_two_pow_add_gt hvw, Nat.testBit_two_pow_add_eq,
      Nat.testBit_eq_false_of_lt (by omega)]
    rfl
  · rw [hrep, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt (by omega)]
    rfl

/-! ### Multiplication by powers of `2` modulo `N = 2^h - 1` -/

private lemma rot_rot (N a b x : ℕ) : 2 ^ a * (2 ^ b * x % N) % N = 2 ^ (a + b) * x % N := by
  rw [Nat.mul_mod_mod, ← mul_assoc, ← pow_add]

private lemma pow_h_mul_mod {h N : ℕ} (hN : N + 1 = 2 ^ h) (x : ℕ) : 2 ^ h * x % N = x % N := by
  rw [← hN, add_mul, one_mul, Nat.mul_add_mod]

private lemma rot_inv {h N : ℕ} (hN : N + 1 = 2 ^ h) {r : ℕ} (hr : r ≤ h) {x : ℕ} (hx : x < N) :
    2 ^ (h - r) * (2 ^ r * x % N) % N = x := by
  rw [rot_rot, Nat.sub_add_cancel hr, pow_h_mul_mod hN, Nat.mod_eq_of_lt hx]

private lemma rot_inv' {h N : ℕ} (hN : N + 1 = 2 ^ h) {r : ℕ} (hr : r ≤ h) {x : ℕ} (hx : x < N) :
    2 ^ r * (2 ^ (h - r) * x % N) % N = x := by
  rw [rot_rot, show r + (h - r) = h by omega, pow_h_mul_mod hN, Nat.mod_eq_of_lt hx]

/-- Doubling modulo `2^h - 1` rotates the binary digits. -/
private lemma testBit_double_mod {h N : ℕ} (hN : N + 1 = 2 ^ h) (hh : 1 ≤ h) {x : ℕ}
    (hx : x < N) (i : ℕ) : (2 * x % N).testBit i =
      if i = 0 then x.testBit (h - 1) else (decide (i < h) && x.testBit (i - 1)) := by
  have hP : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
  have hle : ∀ m, h - 1 ≤ m → ∀ y, y < 2 ^ (h - 1) → y.testBit m = false := fun m hm y hy =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hm))
  by_cases hxP : x < 2 ^ (h - 1)
  · rw [Nat.mod_eq_of_lt (by omega : 2 * x < N)]
    rcases i with _ | i
    · rw [Nat.testBit_zero, show 2 * x % 2 = 0 by omega, hle (h - 1) le_rfl x hxP]; simp
    · rw [← Nat.testBit_div_two, show 2 * x / 2 = x by omega, if_neg (Nat.add_one_ne_zero i),
        Nat.add_sub_cancel]
      by_cases hi : i + 1 < h
      · simp [hi]
      · rw [hle i (by omega) x hxP]; simp
  · obtain ⟨y, rfl⟩ : ∃ y, x = 2 ^ (h - 1) + y := ⟨x - 2 ^ (h - 1), by omega⟩
    have hy : y < 2 ^ (h - 1) := by omega
    rw [show 2 * (2 ^ (h - 1) + y) = N + (2 * y + 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : 2 * y + 1 < N)]
    rcases i with _ | i
    · rw [Nat.testBit_zero, show (2 * y + 1) % 2 = 1 by omega, Nat.testBit_two_pow_add_eq,
        hle (h - 1) le_rfl y hy]; simp
    · rw [← Nat.testBit_div_two, show (2 * y + 1) / 2 = y by omega,
        if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel]
      by_cases hi : i + 1 < h
      · rw [Nat.testBit_two_pow_add_gt (by omega : i < h - 1)]; simp [hi]
      · rw [hle i (by omega) y hy]; simp [hi]

private lemma digitLE_double {h N : ℕ} (hN : N + 1 = 2 ^ h) (hh : 1 ≤ h) {a b : ℕ}
    (ha : a < N) (hb : b < N) (hba : DigitLE b a) : DigitLE (2 * b % N) (2 * a % N) := by
  intro i hi
  rw [testBit_double_mod hN hh hb] at hi
  rw [testBit_double_mod hN hh ha]
  by_cases h0 : i = 0
  · rw [if_pos h0] at hi ⊢; exact hba _ hi
  · rw [if_neg h0] at hi ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
    exact ⟨hi.1, hba _ hi.2⟩

private lemma digitLE_rot {h N : ℕ} (hN : N + 1 = 2 ^ h) (hh : 1 ≤ h) {a b : ℕ}
    (ha : a < N) (hba : DigitLE b a) (r : ℕ) : DigitLE (2 ^ r * b % N) (2 ^ r * a % N) := by
  have hb : b < N := lt_of_le_of_lt (digitLE_le hba) ha
  have hN0 : 0 < N := by omega
  induction r with
  | zero => simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hba
  | succ r ih =>
    have e : ∀ x, 2 ^ (r + 1) * x % N = 2 * (2 ^ r * x % N) % N := by
      intro x; rw [Nat.mul_mod_mod, ← mul_assoc, ← pow_succ']
    rw [e, e]
    exact digitLE_double hN hh (Nat.mod_lt _ hN0) (Nat.mod_lt _ hN0) ih

private lemma pair_lin {N a b d : ℕ} (ha : a < N) (hb : b < N) (h : (a + b) % N = d) :
    a + b = d ∨ a + b = d + N := by
  by_cases hab : a + b < N
  · left; rw [Nat.mod_eq_of_lt hab] at h; exact h
  · right
    have : (a + b) % N = a + b - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma pair_rot {N a b d : ℕ} (h : (a + b) % N = d) (r : ℕ) :
    (2 ^ r * a % N + 2 ^ r * b % N) % N = 2 ^ r * d % N := by
  rw [← Nat.add_mod, ← mul_add, ← h, Nat.mul_mod_mod]

/-- Multiplication by `2^r` modulo `N` preserves all hypotheses. -/
private lemma transport {h N : ℕ} (hN : N + 1 = 2 ^ h) (hh : 1 ≤ h) {r : ℕ} (hr : r ≤ h)
    {S : Finset ℕ} {d : ℕ} (hS : S ⊆ range N) (hcard : S.card = 6) (h0 : 0 ∈ S) (hdS : d ∈ S)
    (hdown : ∀ a ∈ S, ∀ b, DigitLE b a → b ∈ S)
    (hpair : ∀ a ∈ S, ∃ b ∈ S, (a + b) % N = d) :
    S.image (fun a => 2 ^ r * a % N) ⊆ range N ∧ (S.image (fun a => 2 ^ r * a % N)).card = 6 ∧
      0 ∈ S.image (fun a => 2 ^ r * a % N) ∧ 2 ^ r * d % N ∈ S.image (fun a => 2 ^ r * a % N) ∧
      (∀ a ∈ S.image (fun a => 2 ^ r * a % N), ∀ b, DigitLE b a →
        b ∈ S.image (fun a => 2 ^ r * a % N)) ∧
      (∀ a ∈ S.image (fun a => 2 ^ r * a % N), ∃ b ∈ S.image (fun a => 2 ^ r * a % N),
        (a + b) % N = 2 ^ r * d % N) := by
  have hlt : ∀ a ∈ S, a < N := fun a ha => mem_range.mp (hS ha)
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hlt 0 h0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hN0)
  · rw [card_image_of_injOn, hcard]
    intro a ha b hb hab
    have := congrArg (fun x => 2 ^ (h - r) * x % N) hab
    simp only at this
    rwa [rot_inv hN hr (hlt a ha), rot_inv hN hr (hlt b hb)] at this
  · exact mem_image.mpr ⟨0, h0, by simp⟩
  · exact mem_image_of_mem _ hdS
  · intro x hx b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have hbN : b < N := lt_of_le_of_lt (digitLE_le hb) (Nat.mod_lt _ hN0)
    have key := digitLE_rot hN hh (Nat.mod_lt _ hN0) hb (h - r)
    rw [rot_inv hN hr (hlt a ha)] at key
    exact mem_image.mpr ⟨_, hdown a ha _ key, rot_inv' hN hr hbN⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, hab⟩ := hpair a ha
    exact ⟨_, mem_image_of_mem _ hb, pair_rot hab r⟩

private lemma image_back {h N : ℕ} (hN : N + 1 = 2 ^ h) {r : ℕ} (hr : r ≤ h) {S : Finset ℕ}
    (hS : ∀ a ∈ S, a < N) :
    (S.image (fun a => 2 ^ r * a % N)).image (fun a => 2 ^ (h - r) * a % N) = S := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rwa [rot_inv hN hr (hS a ha)]
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, rot_inv hN hr (hS x hx)⟩

/-! ### The case `d = 1` -/

private lemma core_one {h N : ℕ} (hN : N + 1 = 2 ^ h) (hh : 5 ≤ h) {S : Finset ℕ}
    (hS : S ⊆ range N) (hcard : S.card = 6)
    (hdown : ∀ a ∈ S, ∀ b, DigitLE b a → b ∈ S)
    (hpair : ∀ a ∈ S, ∃ b ∈ S, (a + b) % N = 1) : False := by
  have hlt : ∀ a ∈ S, a < N := fun a ha => mem_range.mp (hS ha)
  have e1 : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
  have e2 : 2 ^ (h - 1) = 2 * 2 ^ (h - 2) := by rw [← pow_succ']; congr 1; omega
  have e3 : 2 ^ (h - 2) = 2 * 2 ^ (h - 3) := by rw [← pow_succ']; congr 1; omega
  have e4 : 2 ^ (h - 3) = 2 * 2 ^ (h - 4) := by rw [← pow_succ']; congr 1; omega
  have e5 : 1 ≤ 2 ^ (h - 4) := Nat.one_le_two_pow
  have h3 : ∀ {a}, a ∈ S → ∀ i j k, i < j → j < k → a.testBit i → a.testBit j →
      a.testBit k → False :=
    fun ha _ _ _ hij hjk => noThree hcard hdown ha hij hjk
  have hpartner : ∀ a ∈ S, ∃ b ∈ S, a + b = 1 ∨ a + b = 1 + N := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hpair a ha
    exact ⟨b, hb, pair_lin (hlt a ha) (hlt b hb) hab⟩
  -- a power `2^w ≠ 1` in `S` is `2^(h-2)` or `2^(h-1)`
  have hA : ∀ w, 1 ≤ w → 2 ^ w ∈ S → 2 ^ w = 2 ^ (h - 2) ∨ 2 ^ w = 2 ^ (h - 1) := by
    intro w hw hmem
    have hwh : w < h := exp_lt (by have := hlt _ hmem; omega)
    by_cases hw3 : w ≤ h - 3
    · exfalso
      have hpw : 2 ^ w ≤ 2 ^ (h - 3) := Nat.pow_le_pow_right (by norm_num) hw3
      have hpw2 : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      obtain ⟨b, hb, hab⟩ := hpartner _ hmem
      rcases hab with hab | hab
      · omega
      · exact h3 hb (h - 3) (h - 2) (h - 1) (by omega) (by omega)
          (tb_bounds b (h - 3) 3 (by omega) (by omega))
          (tb_bounds b (h - 2) 1 (by omega) (by omega))
          (tb_bounds b (h - 1) 0 (by omega) (by omega))
    · have : w = h - 2 ∨ w = h - 1 := by omega
      rcases this with rfl | rfl
      · left; rfl
      · right; rfl
  have hall : ∀ a ∈ S, a = 0 ∨ a = 1 ∨ a = 2 ^ (h - 2) ∨ a = 2 ^ (h - 1) ∨
      a = 2 ^ (h - 2) + 2 ^ (h - 1) := by
    intro a ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    rcases form_of_noThree ha0 (h3 ha) with ⟨w, rfl⟩ | ⟨v, w, hvw, rfl⟩
    · rcases Nat.eq_zero_or_pos w with rfl | hw
      · right; left; rfl
      · rcases hA w hw ha with h' | h'
        · right; right; left; exact h'
        · right; right; right; left; exact h'
    · have hvS : 2 ^ v ∈ S := hdown _ ha _ (digitLE_two_pow (tb_two_left hvw))
      have hwS : 2 ^ w ∈ S := hdown _ ha _ (digitLE_two_pow (tb_two_right hvw))
      have hlt' := pow_lt_pow' hvw
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · exfalso
        obtain ⟨b, hb, hab⟩ := hpartner _ ha
        rw [pow_zero] at hab hlt'
        rcases hA w (by omega) hwS with h' | h'
        · rcases hab with hab | hab
          · omega
          · exact h3 hb (h - 4) (h - 3) (h - 1) (by omega) (by omega)
              (tb_bounds b (h - 4) 5 (by omega) (by omega))
              (tb_bounds b (h - 3) 2 (by omega) (by omega))
              (tb_bounds b (h - 1) 0 (by omega) (by omega))
        · rcases hab with hab | hab
          · omega
          · exact h3 hb (h - 4) (h - 3) (h - 2) (by omega) (by omega)
              (tb_bounds b (h - 4) 3 (by omega) (by omega))
              (tb_bounds b (h - 3) 1 (by omega) (by omega))
              (tb_bounds b (h - 2) 0 (by omega) (by omega))
      · rcases hA v hv hvS with h' | h' <;> rcases hA w (by omega) hwS with h'' | h'' <;> omega
  have hsub : S ⊆ [0, 1, 2 ^ (h - 2), 2 ^ (h - 1), 2 ^ (h - 2) + 2 ^ (h - 1)].toFinset := by
    intro a ha
    simp only [List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false]
    exact hall a ha
  have := (card_le_card hsub).trans (List.toFinset_card_le _)
  simp only [List.length_cons, List.length_nil] at this
  omega

/-! ### The case `d = 1 + 2^u` -/

/-- Linear core of the mixed case: `x = p + q` with `p < q` powers of `2` in `S`. -/
private lemma tcase {N H1 U U1 x y p q : ℕ} (hN : N + 1 = 2 * H1) (hU : U = 2 * U1)
    (hU1 : 1 ≤ U1) (hUH : U ≤ H1)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hyU : y ≠ U) (hyd : y ≠ 1 + U) (hxy : x ≠ y)
    (hxN : x < N) (hyN : y < N)
    (hrel : x + y = 1 + U ∨ x + y = 1 + U + N)
    (hpq : x = p + q) (hp1 : 1 ≤ p) (hpq2 : 2 * p ≤ q) (hqH : q ≤ H1)
    (hp2 : p = 1 ∨ p % 2 = 0) (hq2 : q % 2 = 0)
    (hp : p = 0 ∨ p = 1 ∨ p = U ∨ p = 1 + U ∨ p = x ∨ p = y)
    (hq : q = 0 ∨ q = 1 ∨ q = U ∨ q = 1 + U ∨ q = x ∨ q = y) :
    (y = H1 ∧ x = U + H1 ∧ 2 * U ≤ H1) ∨ (2 ≤ U1 ∧ y = U1 ∧ x = 1 + U1) := by
  omega

/-- Linear core of the case where `x` and `y` are both powers of `2`. -/
private lemma ppcase {N H1 U U1 x y : ℕ} (hN : N + 1 = 2 * H1) (hU : U = 2 * U1)
    (hU1 : 1 ≤ U1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxH : x ≤ H1) (hyH : y ≤ H1)
    (hx2 : x = 1 ∨ x % 2 = 0) (hy2 : y = 1 ∨ y % 2 = 0)
    (hrel : x + y = 1 + U ∨ x + y = 1 + U + N) : False := by
  omega

private lemma modN_eq {N x m r : ℕ} (hx : x = N * m + r) (hr : r < N) : x % N = r := by
  rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma image_expSet (f : ℕ → ℕ) (j : ℕ) :
    (expSet j).image f = {f 0, f 1, f 2, f (2 ^ j), f (2 ^ j + 1), f (2 ^ j + 2)} := by
  simp only [expSet, image_insert, image_singleton]

private lemma core {h N : ℕ} (hN : N + 1 = 2 ^ h) (hh : 5 ≤ h) {u : ℕ} (hu1 : 1 ≤ u)
    (hu : u ≤ h - 1) {S : Finset ℕ} (hS : S ⊆ range N) (hcard : S.card = 6) (h0 : 0 ∈ S)
    (hdS : 1 + 2 ^ u ∈ S) (hdown : ∀ a ∈ S, ∀ b, DigitLE b a → b ∈ S)
    (hpair : ∀ a ∈ S, ∃ b ∈ S, (a + b) % N = 1 + 2 ^ u) :
    ∃ k j : ℕ, 2 ≤ j ∧ j ≤ h - 1 ∧ S = (expSet j).image (fun a => 2 ^ k * a % N) ∧
      1 + 2 ^ u = 2 ^ k * (2 ^ j + 2) % N := by
  have hlt : ∀ a ∈ S, a < N := fun a ha => mem_range.mp (hS ha)
  have e1 : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
  have eU : 2 ^ u = 2 * 2 ^ (u - 1) := by rw [← pow_succ']; congr 1; omega
  have hU1 : 1 ≤ 2 ^ (u - 1) := Nat.one_le_two_pow
  have hUH : 2 ^ u ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) hu
  have hH16 : 16 ≤ 2 ^ (h - 1) := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hH1N : 2 ^ (h - 1) < N := by omega
  have h3 : ∀ {a}, a ∈ S → ∀ i j k, i < j → j < k → a.testBit i → a.testBit j →
      a.testBit k → False :=
    fun ha _ _ _ hij hjk => noThree hcard hdown ha hij hjk
  -- the set `D = {0, 1, 2^u, d}`
  have hdS' : 2 ^ 0 + 2 ^ u ∈ S := by simpa using hdS
  have h1S : 1 ∈ S := by
    have := hdown _ hdS' _ (digitLE_two_pow (tb_two_left hu1)); simpa using this
  have hUS : 2 ^ u ∈ S := hdown _ hdS' _ (digitLE_two_pow (tb_two_right hu1))
  have hD : ({0, 1, 2 ^ u, 1 + 2 ^ u} : Finset ℕ) ⊆ S := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1S
    · exact hUS
    · exact hdS
  have hDc : ({0, 1, 2 ^ u, 1 + 2 ^ u} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      card_pair (by omega)]
  have hR : (S \ {0, 1, 2 ^ u, 1 + 2 ^ u}).card = 2 := by
    rw [card_sdiff_of_subset hD, hcard, hDc]
  -- the two remaining elements `x`, `y`
  obtain ⟨x, y, hxy, hRxy⟩ := card_eq_two.mp hR
  have hx : x ∈ S \ {0, 1, 2 ^ u, 1 + 2 ^ u} := by rw [hRxy]; simp
  have hy : y ∈ S \ {0, 1, 2 ^ u, 1 + 2 ^ u} := by rw [hRxy]; simp
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx hy
  obtain ⟨hxS, hx0, hx1, hxU, hxd⟩ := hx
  obtain ⟨hyS, hy0, hy1, hyU, hyd⟩ := hy
  have hmem : ∀ a ∈ S, a = 0 ∨ a = 1 ∨ a = 2 ^ u ∨ a = 1 + 2 ^ u ∨ a = x ∨ a = y := by
    intro a ha
    by_cases haD : a ∈ ({0, 1, 2 ^ u, 1 + 2 ^ u} : Finset ℕ)
    · simp only [mem_insert, mem_singleton] at haD
      tauto
    · have : a ∈ S \ {0, 1, 2 ^ u, 1 + 2 ^ u} := mem_sdiff.mpr ⟨ha, haD⟩
      rw [hRxy] at this
      simp only [mem_insert, mem_singleton] at this
      tauto
  have hxN := hlt x hxS
  have hyN := hlt y hyS
  -- `x + y ≡ d`
  have hpartner : ∀ a ∈ S, ∃ b ∈ S, a + b = 1 + 2 ^ u ∨ a + b = 1 + 2 ^ u + N := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hpair a ha
    exact ⟨b, hb, pair_lin (hlt a ha) (hlt b hb) hab⟩
  have hxyrel : x + y = 1 + 2 ^ u ∨ x + y = 1 + 2 ^ u + N := by
    obtain ⟨b, hb, hb'⟩ := hpartner x hxS
    obtain ⟨c, hc, hc'⟩ := hpartner y hyS
    rcases hmem b hb with h' | h' | h' | h' | h' | h' <;>
      rcases hmem c hc with h'' | h'' | h'' | h'' | h'' | h'' <;> subst h' <;> subst h'' <;> omega
  -- the shape of the elements of `S`
  have hform : ∀ a ∈ S, a ≠ 0 → (a ≤ 2 ^ (h - 1) ∧ (a = 1 ∨ a % 2 = 0)) ∨
      (∃ p q, a = p + q ∧ p ∈ S ∧ q ∈ S ∧ 1 ≤ p ∧ 2 * p ≤ q ∧ q ≤ 2 ^ (h - 1) ∧
        (p = 1 ∨ p % 2 = 0) ∧ q % 2 = 0) := by
    intro a ha ha0
    have haN := hlt a ha
    rcases form_of_noThree ha0 (h3 ha) with ⟨w, rfl⟩ | ⟨v, w, hvw, rfl⟩
    · left
      have hw : w < h := exp_lt (by omega)
      exact ⟨Nat.pow_le_pow_right (by norm_num) (by omega), pow_one_or_even w⟩
    · right
      have hw : w < h := exp_lt (by have := @Nat.one_le_two_pow v; omega)
      refine ⟨2 ^ v, 2 ^ w, rfl, hdown _ ha _ (digitLE_two_pow (tb_two_left hvw)),
        hdown _ ha _ (digitLE_two_pow (tb_two_right hvw)), Nat.one_le_two_pow, pow_lt_pow' hvw,
        Nat.pow_le_pow_right (by norm_num) (by omega), pow_one_or_even v, ?_⟩
      rcases pow_one_or_even w with h' | h'
      · have := pow_lt_pow' hvw; have := @Nat.one_le_two_pow v; omega
      · exact h'
  have hfam : ((y = 2 ^ (h - 1) ∧ x = 2 ^ u + 2 ^ (h - 1) ∧ 2 * 2 ^ u ≤ 2 ^ (h - 1)) ∨
      (2 ≤ 2 ^ (u - 1) ∧ y = 2 ^ (u - 1) ∧ x = 1 + 2 ^ (u - 1))) ∨
      ((x = 2 ^ (h - 1) ∧ y = 2 ^ u + 2 ^ (h - 1) ∧ 2 * 2 ^ u ≤ 2 ^ (h - 1)) ∨
      (2 ≤ 2 ^ (u - 1) ∧ x = 2 ^ (u - 1) ∧ y = 1 + 2 ^ (u - 1))) := by
    rcases hform x hxS hx0 with ⟨hxH, hx2⟩ | ⟨p, q, hpq, hpS, hqS, hp1, hpq2, hqH, hp2, hq2⟩
    · rcases hform y hyS hy0 with ⟨hyH, hy2⟩ | ⟨p, q, hpq, hpS, hqS, hp1, hpq2, hqH, hp2, hq2⟩
      · exact (ppcase (by omega) eU hU1 hx1 hy1 hxH hyH hx2 hy2 hxyrel).elim
      · right
        exact tcase (by omega) eU hU1 hUH hx0 hx1 hxU hxd (Ne.symm hxy) hyN hxN
          (by omega) hpq hp1 hpq2 hqH hp2 hq2 (by have := hmem p hpS; omega)
          (by have := hmem q hqS; omega)
    · left
      exact tcase (by omega) eU hU1 hUH hy0 hy1 hyU hyd hxy hxN hyN
        hxyrel hpq hp1 hpq2 hqH hp2 hq2 (hmem p hpS) (hmem q hqS)
  have hSiff : ∀ a, a ∈ S ↔ a = 0 ∨ a = 1 ∨ a = 2 ^ u ∨ a = 1 + 2 ^ u ∨ a = x ∨ a = y := by
    intro a
    constructor
    · exact hmem a
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  -- first family: `S = 2^(h-1) T_(u+1)`
  have fam1 : 2 * 2 ^ u ≤ 2 ^ (h - 1) → (∀ a, a ∈ S ↔ a = 0 ∨ a = 1 ∨ a = 2 ^ u ∨
      a = 1 + 2 ^ u ∨ a = 2 ^ u + 2 ^ (h - 1) ∨ a = 2 ^ (h - 1)) →
      ∃ k j : ℕ, 2 ≤ j ∧ j ≤ h - 1 ∧ S = (expSet j).image (fun a => 2 ^ k * a % N) ∧
        1 + 2 ^ u = 2 ^ k * (2 ^ j + 2) % N := by
    intro hle hiff
    have hu2 : u + 1 ≤ h - 1 := by
      have : 2 ^ (u + 1) ≤ 2 ^ (h - 1) := by rw [pow_succ]; omega
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
    have P : 2 ^ (h - 1) * 2 ^ (u + 1) = (N + 1) * 2 ^ u := by
      rw [← pow_add, hN, ← pow_add]; congr 1; omega
    have f0 : 2 ^ (h - 1) * 0 % N = 0 := by simp
    have f1 : 2 ^ (h - 1) * 1 % N = 2 ^ (h - 1) := by rw [mul_one, Nat.mod_eq_of_lt hH1N]
    have f2 : 2 ^ (h - 1) * 2 % N = 1 := modN_eq (m := 1) (by omega) (by omega)
    have f3 : 2 ^ (h - 1) * 2 ^ (u + 1) % N = 2 ^ u :=
      modN_eq (m := 2 ^ u) (by rw [P]; ring) (by omega)
    have f4 : 2 ^ (h - 1) * (2 ^ (u + 1) + 1) % N = 2 ^ u + 2 ^ (h - 1) :=
      modN_eq (m := 2 ^ u) (by rw [mul_add, P]; ring) (by omega)
    have f5 : 2 ^ (h - 1) * (2 ^ (u + 1) + 2) % N = 1 + 2 ^ u := by
      refine modN_eq (m := 2 ^ u + 1) ?_ (by omega)
      rw [mul_add, P, show 2 ^ (h - 1) * 2 = N + 1 by omega]
      ring
    refine ⟨h - 1, u + 1, by omega, hu2, ?_, f5.symm⟩
    rw [image_expSet]
    simp only [f0, f1, f2, f3, f4, f5]
    ext a
    simp only [mem_insert, mem_singleton]
    rw [hiff]
    omega
  -- second family: `S = 2^(u-1) T_(h-u+1)`
  have fam2 : 2 ≤ 2 ^ (u - 1) → (∀ a, a ∈ S ↔ a = 0 ∨ a = 1 ∨ a = 2 ^ u ∨
      a = 1 + 2 ^ u ∨ a = 1 + 2 ^ (u - 1) ∨ a = 2 ^ (u - 1)) →
      ∃ k j : ℕ, 2 ≤ j ∧ j ≤ h - 1 ∧ S = (expSet j).image (fun a => 2 ^ k * a % N) ∧
        1 + 2 ^ u = 2 ^ k * (2 ^ j + 2) % N := by
    intro hle hiff
    have hu2 : 2 ≤ u := by
      by_contra hc
      have : u - 1 = 0 := by omega
      rw [this] at hle
      norm_num at hle
    have P : 2 ^ (u - 1) * 2 ^ (h - u + 1) = N + 1 := by
      rw [← pow_add, hN]; congr 1; omega
    have f0 : 2 ^ (u - 1) * 0 % N = 0 := by simp
    have f1 : 2 ^ (u - 1) * 1 % N = 2 ^ (u - 1) := by
      rw [mul_one, Nat.mod_eq_of_lt (by omega)]
    have f2 : 2 ^ (u - 1) * 2 % N = 2 ^ u := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have f3 : 2 ^ (u - 1) * 2 ^ (h - u + 1) % N = 1 :=
      modN_eq (m := 1) (by rw [P]; ring) (by omega)
    have f4 : 2 ^ (u - 1) * (2 ^ (h - u + 1) + 1) % N = 1 + 2 ^ (u - 1) :=
      modN_eq (m := 1) (by rw [mul_add, P]; ring) (by omega)
    have f5 : 2 ^ (u - 1) * (2 ^ (h - u + 1) + 2) % N = 1 + 2 ^ u :=
      modN_eq (m := 1) (by rw [mul_add, P]; omega) (by omega)
    refine ⟨u - 1, h - u + 1, by omega, by omega, ?_, f5.symm⟩
    rw [image_expSet]
    simp only [f0, f1, f2, f3, f4, f5]
    ext a
    simp only [mem_insert, mem_singleton]
    rw [hiff]
    omega
  rcases hfam with (⟨hy', hx', hle⟩ | ⟨hle, hy', hx'⟩) | (⟨hx', hy', hle⟩ | ⟨hle, hx', hy'⟩)
  · exact fam1 hle (fun a => by rw [hSiff]; omega)
  · exact fam2 hle (fun a => by rw [hSiff]; omega)
  · exact fam1 hle (fun a => by rw [hSiff]; omega)
  · exact fam2 hle (fun a => by rw [hSiff]; omega)

/-! ### Lemma 5.3 -/

theorem lem_5_3 (h : ℕ) (hh : 5 ≤ h) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 2 ^ h - 2) (S : Finset ℕ)
    (hS : S ⊆ range (2 ^ h - 1)) (hcard : S.card = 6) (h0 : 0 ∈ S) (hdS : d ∈ S)
    (hdown : ∀ a ∈ S, ∀ b, DigitLE b a → b ∈ S)
    (hrefl : ∀ a ∈ S, (d + (2 ^ h - 1) - a) % (2 ^ h - 1) ∈ S) :
    ∃ k j : ℕ, 2 ≤ j ∧ j ≤ h - 1 ∧ S = (expSet j).image (fun a => 2 ^ k * a % (2 ^ h - 1)) ∧
      d = 2 ^ k * (2 ^ j + 2) % (2 ^ h - 1) := by
  have h32 : 32 ≤ 2 ^ h := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have e1 : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
  generalize hNdef : 2 ^ h - 1 = N at hS hrefl ⊢
  have hN : N + 1 = 2 ^ h := by omega
  have hdN : d < N := by omega
  have hh1 : 1 ≤ h := by omega
  have hlt : ∀ a ∈ S, a < N := fun a ha => mem_range.mp (hS ha)
  have hpair : ∀ a ∈ S, ∃ b ∈ S, (a + b) % N = d := by
    intro a ha
    refine ⟨_, hrefl a ha, ?_⟩
    have := hlt a ha
    rw [Nat.add_mod_mod, show a + (d + N - a) = d + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hdN]
  rcases form_of_noThree (by omega : d ≠ 0) (fun _ _ _ hij hjk => noThree hcard hdown hdS hij hjk)
    with ⟨w, rfl⟩ | ⟨v, w, hvw, rfl⟩
  · -- `d = 2^w`: rotating gives `d = 1`, which is impossible
    have hw : w < h := exp_lt (by omega)
    obtain ⟨hS', hc', -, -, hdown', hpair'⟩ :=
      transport hN hh1 (r := h - w) (by omega) hS hcard h0 hdS hdown hpair
    have e : 2 ^ (h - w) * 2 ^ w % N = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hw.le, ← hN, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [e] at hpair'
    exact (core_one hN hh hS' hc' hdown' hpair').elim
  · -- `d = 2^v + 2^w`: rotating gives `d = 1 + 2^(w-v)`
    have hw : w < h := exp_lt (by have := @Nat.one_le_two_pow v; omega)
    obtain ⟨hS', hc', h0', hd', hdown', hpair'⟩ :=
      transport hN hh1 (r := h - v) (by omega) hS hcard h0 hdS hdown hpair
    have e : 2 ^ (h - v) * (2 ^ v + 2 ^ w) % N = 1 + 2 ^ (w - v) := by
      have hle : 2 ^ (w - v) ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      refine modN_eq (m := 1 + 2 ^ (w - v)) ?_ (by omega)
      rw [mul_add, ← pow_add, ← pow_add, show h - v + v = h by omega,
        show h - v + w = h + (w - v) by omega, pow_add, ← hN]
      ring
    rw [e] at hd' hpair'
    obtain ⟨k, j, hj1, hj2, hSj, hdj⟩ :=
      core hN hh (u := w - v) (by omega) (by omega) hS' hc' h0' hd' hdown' hpair'
    refine ⟨h - (h - v) + k, j, hj1, hj2, ?_, ?_⟩
    · calc S = (S.image (fun a => 2 ^ (h - v) * a % N)).image
              (fun a => 2 ^ (h - (h - v)) * a % N) := (image_back hN (by omega) hlt).symm
        _ = (expSet j).image (fun a => 2 ^ (h - (h - v) + k) * a % N) := by
            rw [hSj, image_image]
            apply image_congr
            intro a _
            simp only [Function.comp_apply]
            exact rot_rot N _ _ _
    · rw [← rot_inv hN (r := h - v) (by omega) hdN, e, hdj, rot_rot]

end NMDSFourDesigns.Formal
