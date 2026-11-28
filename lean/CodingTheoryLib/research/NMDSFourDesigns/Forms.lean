import CodingTheoryLib.research.NMDSFourDesigns.Defs

/-!
# Forms of degree `d` on `PG(1,F)`

Generic facts about `formEval` and `mult` (Def. 2.6) for forms of degree `d` on `PG(1,F) = Option F`,
and the projective-coordinate helpers `homRep` (a standard representative of a point) and `ofHom`
(the point `[u : v]`).

Main facts, for `f ≠ 0` with `natDegree f ≤ d`:
* `one_le_mult_iff`: `1 ≤ mult d f x ↔ formEval d f x = 0`;
* `sum_mult_eq`: `∑ₓ mult d f x = #roots f + (d - natDegree f)`;
* `sum_mult_le`: `∑ₓ mult d f x ≤ d`;
* `sum_mult_ne_pred`: `∑ₓ mult d f x ≠ d - 1` (a form cannot have exactly `d - 1` rational zeros
  counted with multiplicity).
-/

namespace NMDSFourDesigns.Formal

open Finset Polynomial

section Forms

variable {F : Type*} [Field F]

@[simp] theorem formEval_some (d : ℕ) (f : F[X]) (t : F) : formEval d f (some t) = f.eval t := rfl

@[simp] theorem formEval_none (d : ℕ) (f : F[X]) : formEval d f none = f.coeff d := rfl

@[simp] theorem mult_some (d : ℕ) (f : F[X]) (t : F) :
    mult d f (some t) = f.rootMultiplicity t := rfl

/-- The multiplicity at `∞` is `d - natDegree f`. -/
@[simp] theorem mult_none (d : ℕ) (f : F[X]) : mult d f none = d - f.natDegree := rfl

/-- A point where the form does not vanish has multiplicity `0`. -/
theorem mult_eq_zero_of_formEval_ne_zero {d : ℕ} {f : F[X]} (hd : f.natDegree ≤ d)
    {x : Option F} (hx : formEval d f x ≠ 0) : mult d f x = 0 := by
  cases x with
  | none =>
    simp only [formEval_none] at hx
    have : d ≤ f.natDegree := le_natDegree_of_ne_zero hx
    simp only [mult_none]
    omega
  | some t => exact rootMultiplicity_eq_zero hx

/-- For a nonzero form, a point is a zero iff its multiplicity is positive. -/
theorem one_le_mult_iff {d : ℕ} {f : F[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ d) (x : Option F) :
    1 ≤ mult d f x ↔ formEval d f x = 0 := by
  cases x with
  | none =>
    simp only [mult_none, formEval_none]
    constructor
    · intro h
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro h
      have hne : f.natDegree ≠ d := by
        intro h'
        apply hf
        rw [← leadingCoeff_eq_zero, leadingCoeff, h', h]
      omega
  | some t =>
    simp only [mult_some, formEval_some]
    exact Nat.one_le_iff_ne_zero.trans ((Nat.pos_iff_ne_zero.symm.trans (rootMultiplicity_pos hf)))

/-- The multiplicity at `∞` from the top coefficients: if the coefficients of `t^d, …, t^(d-k+1)`
vanish and that of `t^(d-k)` does not, the multiplicity at `∞` is `k`. -/
theorem mult_none_eq {d k : ℕ} {f : F[X]} (hd : f.natDegree ≤ d) (hk : k ≤ d)
    (hz : ∀ j < k, f.coeff (d - j) = 0) (hne : f.coeff (d - k) ≠ 0) : mult d f none = k := by
  have hdeg : f.natDegree = d - k := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ hne
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    by_cases hNd : N ≤ d
    · have := hz (d - N) (by omega)
      rwa [show d - (d - N) = N by omega] at this
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [mult_none, hdeg]
  omega

/-- Root multiplicity of a sum: if `(X - t)^(k+1) ∣ p` and `q` has multiplicity exactly `k` at `t`,
then so has `p + q`. -/
theorem rootMultiplicity_add_of_dvd {p q : F[X]} {t : F} {k : ℕ} (hq0 : q ≠ 0)
    (hq : q.rootMultiplicity t = k) (hp : (X - C t) ^ (k + 1) ∣ p) :
    (p + q).rootMultiplicity t = k := by
  have hpq : p + q ≠ 0 := by
    intro h
    have hq' : q = -p := by linear_combination h
    have : (X - C t) ^ (k + 1) ∣ q := hq' ▸ (dvd_neg.2 hp)
    have := (le_rootMultiplicity_iff hq0).2 this
    omega
  apply le_antisymm
  · rw [rootMultiplicity_le_iff hpq]
    intro h
    have : (X - C t) ^ (k + 1) ∣ q := by
      have := dvd_sub h hp
      rwa [add_sub_cancel_left] at this
    have := (le_rootMultiplicity_iff hq0).2 this
    omega
  · rw [le_rootMultiplicity_iff hpq]
    exact dvd_add ((pow_dvd_pow _ (Nat.le_succ k)).trans hp) (hq ▸ pow_rootMultiplicity_dvd q t)

/-- A nonconstant polynomial over a field cannot have exactly `natDegree - 1` roots counted with
multiplicity. -/
theorem card_roots_ne_natDegree_sub_one {f : F[X]} (hf : f ≠ 0) (h1 : 1 ≤ f.natDegree) :
    Multiset.card f.roots ≠ f.natDegree - 1 := by
  intro h
  obtain ⟨R, hR⟩ := prod_multiset_X_sub_C_dvd f
  set Q := (f.roots.map fun a => X - C a).prod with hQdef
  have hQ0 : Q ≠ 0 := by
    intro hQ
    rw [hQ, zero_mul] at hR
    exact hf hR
  have hR0 : R ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hR
    exact hf hR
  have hQdeg : Q.natDegree = Multiset.card f.roots := natDegree_multiset_prod_X_sub_C_eq_card _
  have hdeg : f.natDegree = Q.natDegree + R.natDegree := by
    rw [hR, natDegree_mul hQ0 hR0]
  have hRdeg : R.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one (degree_eq_iff_natDegree_eq hR0 |>.2 hRdeg)
  have hroots : f.roots = Q.roots + R.roots := by
    conv_lhs => rw [hR]
    exact roots_mul (hR ▸ hf)
  have hQroots : Q.roots = f.roots := roots_multiset_prod_X_sub_C f.roots
  have hrR : r ∈ R.roots := (mem_roots hR0).2 hr
  have hcard := congrArg Multiset.card hroots
  rw [Multiset.card_add, hQroots] at hcard
  have : 0 < Multiset.card R.roots := Multiset.card_pos_iff_exists_mem.2 ⟨r, hrR⟩
  omega

/-- Zeros of a nonzero form, read through multiplicities. -/
theorem formEval_eq_zero_iff_mult_ne_zero {d : ℕ} {f : F[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ d)
    (x : Option F) : formEval d f x = 0 ↔ mult d f x ≠ 0 := by
  rw [← one_le_mult_iff hf hd]
  omega

variable [Fintype F]

/-- The total multiplicity of a form on `PG(1,F)`: the number of its roots in `F` plus the
multiplicity at `∞`. -/
theorem sum_mult_eq (d : ℕ) (f : F[X]) :
    ∑ x : Option F, mult d f x = Multiset.card f.roots + (d - f.natDegree) := by
  rw [Fintype.sum_option, add_comm]
  simp only [mult_none, mult_some]
  congr 1
  classical
  rw [← Multiset.sum_count_eq_card (s := univ) (m := f.roots) (fun a _ => mem_univ a)]
  exact sum_congr rfl fun a _ => (count_roots f).symm

/-- A form of degree `d` has at most `d` zeros in `PG(1,F)`, counted with multiplicity. -/
theorem sum_mult_le {d : ℕ} {f : F[X]} (hd : f.natDegree ≤ d) :
    ∑ x : Option F, mult d f x ≤ d := by
  rw [sum_mult_eq]
  have := card_roots' f
  omega

/-- A nonzero form of degree `d ≥ 1` cannot have exactly `d - 1` zeros in `PG(1,F)`, counted with
multiplicity (the cofactor would be a linear form, which has a rational zero). -/
theorem sum_mult_ne_pred {d : ℕ} {f : F[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ d) (h1 : 1 ≤ d) :
    ∑ x : Option F, mult d f x ≠ d - 1 := by
  rw [sum_mult_eq]
  have hle := card_roots' f
  by_cases h0 : f.natDegree = 0
  · have : Multiset.card f.roots = 0 := by omega
    omega
  · have := card_roots_ne_natDegree_sub_one hf (by omega)
    omega

end Forms

/-! ## Homogeneous coordinates on `PG(1,F)` -/

section Hom

variable {F : Type*} [Field F]

/-- The standard representative of a point of `PG(1,F)`: `t ↦ (t, 1)`, `∞ ↦ (1, 0)`. -/
def homRep : Option F → F × F
  | some t => (t, 1)
  | none => (1, 0)

@[simp] theorem homRep_some (t : F) : homRep (some t) = (t, 1) := rfl

@[simp] theorem homRep_none : homRep (none : Option F) = (1, 0) := rfl

theorem homRep_ne_zero (x : Option F) : ¬ ((homRep x).1 = 0 ∧ (homRep x).2 = 0) := by
  cases x <;> simp

variable [DecidableEq F]

/-- The point `[u : v]` of `PG(1,F)` (`∞` when `v = 0`). -/
def ofHom (u v : F) : Option F := if v = 0 then none else some (u / v)

@[simp] theorem ofHom_homRep (x : Option F) : ofHom (homRep x).1 (homRep x).2 = x := by
  cases x <;> simp [ofHom]

theorem ofHom_smul {l : F} (hl : l ≠ 0) (u v : F) : ofHom (l * u) (l * v) = ofHom u v := by
  unfold ofHom
  by_cases hv : v = 0
  · simp [hv]
  · simp only [mul_eq_zero, hl, hv, or_self, if_false]
    rw [mul_div_mul_left _ _ hl]

/-- The representative of `[u : v]` is a nonzero multiple of `(u, v)`. -/
theorem homRep_ofHom {u v : F} (h : ¬ (u = 0 ∧ v = 0)) :
    ∃ l : F, l ≠ 0 ∧ homRep (ofHom u v) = (l * u, l * v) := by
  unfold ofHom
  by_cases hv : v = 0
  · have hu : u ≠ 0 := fun hu => h ⟨hu, hv⟩
    refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
    simp [hv, hu]
  · refine ⟨v⁻¹, inv_ne_zero hv, ?_⟩
    simp only [hv, if_false, homRep_some, Prod.mk.injEq]
    exact ⟨by rw [div_eq_inv_mul], (inv_mul_cancel₀ hv).symm⟩

/-- `[u : v] = x` iff `(u, v)` is proportional to the representative of `x`. -/
theorem ofHom_eq_iff {u v : F} (h : ¬ (u = 0 ∧ v = 0)) (x : Option F) :
    ofHom u v = x ↔ u * (homRep x).2 = v * (homRep x).1 := by
  unfold ofHom
  cases x with
  | none =>
    by_cases hv : v = 0 <;> simp [hv, Ne.symm]
  | some t =>
    by_cases hv : v = 0
    · have hu : u ≠ 0 := fun hu => h ⟨hu, hv⟩
      simp [hv, hu]
    · simp only [hv, if_false, Option.some.injEq, homRep_some, mul_one]
      constructor
      · rintro rfl
        field_simp
      · intro hut
        rw [hut]
        field_simp

/-- Two nonzero pairs with vanishing cross product are proportional. -/
theorem exists_smul_of_cross {U V a b : F} (hUV : ¬ (U = 0 ∧ V = 0)) (hab : ¬ (a = 0 ∧ b = 0))
    (h : U * b = V * a) : ∃ μ : F, μ ≠ 0 ∧ U = μ * a ∧ V = μ * b := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hab ⟨ha, hb⟩
    have hU : U = 0 := by
      rw [ha, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_right hb
    have hV : V ≠ 0 := fun hV => hUV ⟨hU, hV⟩
    refine ⟨V / b, div_ne_zero hV hb, by rw [hU, ha, mul_zero], by field_simp⟩
  · have hμ : U ≠ 0 := by
      intro hU
      rw [hU, zero_mul] at h
      exact hUV ⟨hU, (mul_eq_zero.1 h.symm).resolve_right ha⟩
    refine ⟨U / a, div_ne_zero hμ ha, by field_simp, ?_⟩
    field_simp
    linear_combination h.symm

end Hom

end NMDSFourDesigns.Formal
