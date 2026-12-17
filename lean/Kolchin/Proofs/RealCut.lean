-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Real semivaluations from rational comparisons in an arbitrary value group.
The ordinary valuation is written multiplicatively. -/

public section
namespace Kolchin

open scoped ENNReal

private theorem fraction_sum (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    (a : ℝ≥0∞) / b + (c : ℝ≥0∞) / d =
      ((a*d + c*b : ℕ) : ℝ≥0∞) / ((b*d : ℕ) : ℝ≥0∞) := by
  have hb' := (Nat.cast_pos (α := ℝ≥0∞)).mpr hb
  have hd' := (Nat.cast_pos (α := ℝ≥0∞)).mpr hd
  have hbd := (Nat.cast_pos (α := ℝ≥0∞)).mpr (Nat.mul_pos hb hd)
  apply (ENNReal.mul_left_inj hbd.ne' (ENNReal.natCast_ne_top _)).mp
  rw [ENNReal.div_mul_cancel hbd.ne' (ENNReal.natCast_ne_top _), Nat.cast_mul b d,
    add_mul, ← mul_assoc, ENNReal.div_mul_cancel hb'.ne' (ENNReal.natCast_ne_top _),
    mul_comm (b : ℝ≥0∞) d, ← mul_assoc,
    ENNReal.div_mul_cancel hd'.ne' (ENNReal.natCast_ne_top _)]
  simp

private theorem fraction_between {x y : ℝ≥0∞} (h : x < y) :
    ∃ a b : ℕ, 0 < b ∧ x < (a : ℝ≥0∞) / b ∧ (a : ℝ≥0∞) / b < y := by
  obtain ⟨q, hq, hl, hr⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
  refine ⟨q.num.natAbs, q.den, q.den_pos, ?_⟩
  have eq : ENNReal.ofReal (q : ℝ) = (q.num.natAbs : ℝ≥0∞) / q.den := by
    rw [Rat.cast_def, ← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq), Int.cast_natCast,
      ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr q.den_pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
    simp [abs_of_nonneg (Rat.num_nonneg.mpr hq)]
  rw [← eq]
  exact ⟨hl, hr⟩

private theorem raise_fraction {x y z : ℝ≥0∞} (h : x + y < z) :
    ∃ a b : ℕ, 0 < b ∧ x < (a : ℝ≥0∞) / b ∧ (a : ℝ≥0∞) / b + y < z := by
  obtain ⟨r, hr, he⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp h
  have hx : x ≠ ∞ := ne_top_of_le_ne_top h.ne_top le_self_add
  have hi : x < x + (r : ℝ≥0∞) := by
    simpa only [add_zero] using ENNReal.add_lt_add_left hx (ENNReal.coe_pos.mpr hr)
  obtain ⟨a,b,hb,hl,hu⟩ := fraction_between hi
  rw [add_right_comm] at he
  exact ⟨a,b,hb,hl, (add_le_add hu.le le_rfl).trans_lt he⟩

variable {Γ : Type*} [LinearOrderedCommMonoidWithZero Γ]

private abbrev Below (t x : Γ) :=
  {p : ℕ × ℕ // 0 < p.2 ∧ x ^ p.2 ≤ t ^ p.1}

private noncomputable def cut (t x : Γ) : ℝ≥0∞ :=
  ⨆ p : Below t x, (p.val.1 : ℝ≥0∞) / p.val.2

private theorem le_cut {t x : Γ} {a b : ℕ} (hb : 0 < b) (h : x ^ b ≤ t ^ a) :
    (a : ℝ≥0∞) / b ≤ cut t x :=
  le_iSup (fun p : Below t x => (p.val.1 : ℝ≥0∞) / p.val.2) ⟨(a,b), hb, h⟩

private theorem cut_le {t x : Γ} (ht : 0 < t) (ht1 : t < 1)
    {a b : ℕ} (hb : 0 < b) (h : t ^ a ≤ x ^ b) : cut t x ≤ (a : ℝ≥0∞) / b := by
  refine iSup_le ?_
  rintro ⟨⟨c,d⟩, hd, hc⟩
  change 0 < d at hd
  change x ^ d ≤ t ^ c at hc
  have comp : t ^ (a*d) ≤ t ^ (c*b) := by
    rw [pow_mul, pow_mul]
    apply (pow_le_pow_left₀ zero_le h d).trans
    rw [← pow_mul, mul_comm b, pow_mul]
    exact pow_le_pow_left₀ zero_le hc b
  have cross := (pow_le_pow_iff_right_of_lt_one₀ ht ht1).mp comp
  change (c : ℝ≥0∞) / d ≤ (a : ℝ≥0∞) / b
  rw [ENNReal.div_le_iff (Nat.cast_pos.mpr hd).ne' (ENNReal.natCast_ne_top _),
    ← ENNReal.mul_le_mul_iff_left (Nat.cast_pos.mpr hb).ne' (ENNReal.natCast_ne_top _),
    mul_right_comm ((a : ℝ≥0∞) / b),
    ENNReal.div_mul_cancel (Nat.cast_pos.mpr hb).ne' (ENNReal.natCast_ne_top _)]
  exact_mod_cast cross

private theorem cut_anti (t : Γ) : Antitone (cut t) := by
  intro x y h
  refine iSup_le ?_
  rintro ⟨⟨a,b⟩, hb, hp⟩
  exact le_cut hb ((pow_le_pow_left₀ zero_le h b).trans hp)

private theorem cut_mul {t : Γ} (ht : 0 < t) (ht1 : t < 1) {x y : Γ}
    (hx : x ≤ 1) (hy : y ≤ 1) : cut t (x*y) = cut t x + cut t y := by
  apply le_antisymm
  · by_contra! he
    obtain ⟨a,b,hb,hx',hua⟩ := raise_fraction he
    rw [add_comm] at hua
    obtain ⟨c,d,hd,hy',huc⟩ := raise_fraction hua
    have h₁ : t ^ a ≤ x ^ b := le_of_not_ge (fun h => hx'.not_ge (le_cut hb h))
    have h₂ : t ^ c ≤ y ^ d := le_of_not_ge (fun h => hy'.not_ge (le_cut hd h))
    rw [add_comm, fraction_sum a b c d hb hd] at huc
    apply huc.not_ge
    apply cut_le ht ht1 (Nat.mul_pos hb hd)
    rw [pow_add, pow_mul t a, pow_mul t c, mul_pow, pow_mul x, mul_comm b d, pow_mul y]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le h₁ _) (pow_le_pow_left₀ zero_le h₂ _)
  · have : Nonempty (Below t x) := ⟨⟨(0,1), Nat.one_pos, by simpa using hx⟩⟩
    have : Nonempty (Below t y) := ⟨⟨(0,1), Nat.one_pos, by simpa using hy⟩⟩
    unfold cut
    rw [ENNReal.iSup_add]
    refine iSup_le fun ⟨⟨a,b⟩, hb, hp⟩ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun ⟨⟨c,d⟩, hd, hq⟩ => ?_
    change (a : ℝ≥0∞) / b + (c : ℝ≥0∞) / d ≤ cut t (x*y)
    rw [fraction_sum a b c d hb hd]
    apply le_cut (Nat.mul_pos hb hd)
    rw [pow_add, pow_mul t a, pow_mul t c, mul_pow, pow_mul x, mul_comm b d, pow_mul y]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hp _) (pow_le_pow_left₀ zero_le hq _)

private theorem cut_zero (t : Γ) : cut t 0 = ∞ := by
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun n => ?_
  simpa using le_cut (t := t) (x := 0) (a := n) Nat.one_pos (by simp)

private theorem cut_one {t : Γ} (ht : 0 < t) (ht1 : t < 1) : cut t 1 = 0 := by
  apply le_antisymm _ bot_le
  simpa using cut_le (x := 1) (a := 0) ht ht1 Nat.one_pos (by simp)

private theorem cut_self {t : Γ} (ht : 0 < t) (ht1 : t < 1) : cut t t = 1 := by
  have he := le_antisymm (cut_le (x := t) (a := 1) ht ht1 Nat.one_pos le_rfl)
    (le_cut Nat.one_pos le_rfl)
  simpa using he

variable {R : Type*} [CommRing R]

/-- A scale in the maximal ideal of a dominating valuation ring gives a real cut.
Elements infinitesimal relative to every power of this scale receive infinite value. -/
private noncomputable def scaledCut (v : Valuation R Γ) (hv : ∀ x, v x ≤ 1)
    (t : Γ) (ht : 0 < t) (ht1 : t < 1) (M : ℕ) (hM : 0 < M) : AddValuation R ℝ≥0∞ :=
  AddValuation.of (fun x => M * cut t (v x))
    (by rw [v.map_zero, cut_zero, ENNReal.mul_top (Nat.cast_pos.mpr hM).ne'])
    (by rw [v.map_one, cut_one ht ht1, mul_zero])
    (by
      intro x y
      rcases le_max_iff.mp (v.map_add x y) with hx | hy
      · exact min_le_of_left_le (mul_le_mul_right (cut_anti t hx) _)
      · exact min_le_of_right_le (mul_le_mul_right (cut_anti t hy) _))
    (by
      intro x y
      rw [v.map_mul, cut_mul ht ht1 (hv x) (hv y), mul_add])

/-- A nonzero finite list in the maximal ideal can be assigned value at least
any specified positive integer, with one entry attaining that value. -/
theorem local_scale [IsDomain R] [IsLocalRing R] (M : ℕ) (hM : 0 < M)
    (s : Finset R) (hs : ∀ x ∈ s, x ∈ IsLocalRing.maximalIdeal R)
    (hne : ∃ x ∈ s, x ≠ 0) :
    ∃ b : AddValuation R ℝ≥0∞, (∀ x ∈ s, (M : ℝ≥0∞) ≤ b x) ∧ ∃ x ∈ s, b x ≠ ∞ := by
  let f := algebraMap R (FractionRing R)
  obtain ⟨A, hr, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  let v := A.valuation.comap f
  have hv (x : R) : v x ≤ 1 := (A.valuation_le_one_iff _).mpr (hr x)
  obtain ⟨x, hx, hx0⟩ := hne
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image v ⟨x, hx⟩
  have hxv : v x ≠ 0 := A.valuation.ne_zero_iff.mpr
    ((map_ne_zero_iff f (IsFractionRing.injective R (FractionRing R))).mpr hx0)
  have ht : 0 < v a := (pos_iff_ne_zero.mpr hxv).trans_le (hmax x hx)
  have ht1 : v a < 1 := by
    apply (A.valuation_lt_one_iff (f.codRestrict A.toSubring hr a)).mp
    exact fun hu => hs _ ha (IsUnit.of_map (f.codRestrict A.toSubring hr) a hu)
  refine ⟨scaledCut v hv (v a) ht ht1 M hM, ?_, a, ha, ?_⟩
  · intro y hy
    change (M : ℝ≥0∞) ≤ M * cut (v a) (v y)
    have ineq := cut_anti (v a) (hmax y hy)
    rw [cut_self ht ht1] at ineq
    simpa only [mul_one] using mul_le_mul_right ineq (M : ℝ≥0∞)
  · change (M : ℝ≥0∞) * cut (v a) (v a) ≠ ∞
    rw [cut_self ht ht1, mul_one]
    exact ENNReal.natCast_ne_top _

end Kolchin
