-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.ValuationLimit
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Choose.Sum

/-! The Gauss semivaluation on the Taylor image for a single derivation.
Iteration of this construction treats any finite family of commuting derivations. -/

public section
namespace Kolchin
open scoped ENNReal
open Finset

variable {R : Type*} [CommRing R]
variable (v : AddValuation R ℝ≥0∞) (D : Derivation ℤ R R)

private theorem iter_prod (x y : R) (n : ℕ) :
    D^[n] (x*y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] x * D^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R)
      (fun i j => D^[i] x * D^[j] y) n]
    have der (a b : R) : D (a*b) = a * D b + D a * b := by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, der, smul_add,
      sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]

private noncomputable def weight (x : R) (n : ℕ) : ℝ≥0∞ := v (D^[n] x) + n

private noncomputable def lowest (x : R) := ⨅ n, weight v D x n

private theorem lowest_le (x : R) (n : ℕ) : lowest v D x ≤ weight v D x n :=
  iInf_le _ n

private theorem first_lowest (x : R) :
    ∃ i, weight v D x i = lowest v D x ∧ ∀ k < i, lowest v D x < weight v D x k := by
  classical
  have att : ∃ i, weight v D x i = lowest v D x := by
    by_cases h : ∀ n, weight v D x n = ∞
    · exact ⟨0, le_antisymm (le_iInf fun n => by rw [h n]; exact le_top) (lowest_le v D x 0)⟩
    push Not at h
    obtain ⟨n, hn⟩ := h
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hn
    have hnN : n < N := Nat.cast_lt.mp (lt_of_le_of_lt le_add_self hN)
    obtain ⟨i, _, hi⟩ := exists_min_image (range N) (weight v D x)
      ⟨n, mem_range.mpr hnN⟩
    refine ⟨i, le_antisymm (le_iInf fun k => ?_) (lowest_le v D x i)⟩
    rcases lt_or_ge k N with hk | hk
    · exact hi k (mem_range.mpr hk)
    exact (hi n (mem_range.mpr hnN)).trans (hN.le.trans ((Nat.cast_le.mpr hk).trans le_add_self))
  exact ⟨Nat.find att, Nat.find_spec att,
    fun k hk => lt_of_le_of_ne (lowest_le v D x k) (Ne.symm (Nat.find_min att hk))⟩

variable [Algebra ℚ R]

private theorem term_weight (x y : R) {n : ℕ} {ij : ℕ × ℕ} (h : ij ∈ antidiagonal n) :
    v (n.choose ij.1 • (D^[ij.1] x * D^[ij.2] y)) + n =
      weight v D x ij.1 + weight v D y ij.2 := by
  have he := mem_antidiagonal.mp h
  have pos : 0 < n.choose ij.1 := Nat.choose_pos (he ▸ Nat.le_add_right _ _)
  have un : IsUnit (n.choose ij.1 : R) := by
    have a : IsUnit (n.choose ij.1 : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne')
    simpa only [map_natCast] using a.map (algebraMap ℚ R)
  rw [nsmul_eq_mul, v.map_mul, unit_value v un, zero_add, v.map_mul, ← he, Nat.cast_add]
  exact add_add_add_comm _ _ _ _

private theorem product_lower (x y : R) :
    lowest v D x + lowest v D y ≤ lowest v D (x*y) := by
  refine le_iInf fun n => ?_
  let term := fun ij : ℕ × ℕ => n.choose ij.1 • (D^[ij.1] x * D^[ij.2] y)
  obtain ⟨ij, hij, hmin⟩ := exists_min_image (antidiagonal n) (fun ij => v (term ij))
    ⟨(n,0), mem_antidiagonal.mpr (Nat.add_zero n)⟩
  have hsum : v (term ij) ≤ v (∑ p ∈ antidiagonal n, term p) := v.map_le_sum hmin
  unfold weight
  rw [iter_prod]
  apply le_trans _ (add_le_add_left hsum (n : ℝ≥0∞))
  unfold term
  rw [term_weight v D x y hij]
  exact add_le_add (lowest_le v D x _) (lowest_le v D y _)

private theorem product_exact (x y : R) :
    lowest v D (x*y) = lowest v D x + lowest v D y := by
  refine le_antisymm ?_ (product_lower v D x y)
  by_cases top : lowest v D x + lowest v D y = ∞
  · rw [top]; exact le_top
  obtain ⟨hx, hy⟩ := not_or.mp (mt ENNReal.add_eq_top.mpr top)
  obtain ⟨i, hi, before_i⟩ := first_lowest v D x
  obtain ⟨j, hj, before_j⟩ := first_lowest v D y
  let n := i+j
  let term := fun ab : ℕ × ℕ => n.choose ab.1 • (D^[ab.1] x * D^[ab.2] y)
  have hit : (i,j) ∈ antidiagonal n := mem_antidiagonal.mpr rfl
  have val : v (term (i,j)) + n = lowest v D x + lowest v D y :=
    (term_weight v D x y hit).trans (congrArg₂ (· + ·) hi hj)
  have fin : v (term (i,j)) ≠ ∞ :=
    (ENNReal.add_ne_top.mp (val ▸ top : v (term (i,j)) + n ≠ ∞)).1
  have uniq : ∀ ab ∈ (antidiagonal n).erase (i,j), v (term (i,j)) < v (term ab) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨hne, hin⟩ := mem_erase.mp hab
    have he : a+b = i+j := mem_antidiagonal.mp hin
    rw [← ENNReal.add_lt_add_iff_right (ENNReal.natCast_ne_top n), val]
    unfold term
    rw [term_weight v D x y hin]
    have split : a < i ∨ b < j := by
      by_contra! bad
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rcases split with ha | hb
    · exact ENNReal.add_lt_add_of_lt_of_le hy (before_i _ ha) (lowest_le v D y _)
    · exact ENNReal.add_lt_add_of_le_of_lt hx (lowest_le v D x _) (before_j _ hb)
  have hsum : v (∑ ab ∈ antidiagonal n, term ab) = v (term (i,j)) := by
    rw [← add_sum_erase _ term hit]
    exact v.map_add_eq_of_lt_left (v.map_lt_sum fin uniq)
  refine (lowest_le v D (x*y) n).trans ?_
  unfold weight
  rw [iter_prod]
  exact le_of_eq ((congrArg (· + (n : ℝ≥0∞)) hsum).trans val)

omit [Algebra ℚ R] in
private theorem iter_add (x y : R) (n : ℕ) : D^[n] (x+y) = D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Apply a Taylor expansion with weight one and take its Gauss value. -/
noncomputable def taylor : AddValuation R ℝ≥0∞ :=
  AddValuation.of (lowest v D)
    (by
      have hzero (n : ℕ) : D^[n] 0 = 0 := Function.iterate_fixed (map_zero D) n
      simp [lowest, weight, hzero])
    (le_antisymm ((lowest_le v D 1 0).trans (by simp [weight])) bot_le)
    (by
      intro x y
      refine le_iInf fun n => ?_
      unfold weight
      rw [iter_add]
      rcases v.map_add' (D^[n] x) (D^[n] y) with h | h
      · exact min_le_of_left_le ((lowest_le v D x n).trans (add_le_add h le_rfl))
      · exact min_le_of_right_le ((lowest_le v D y n).trans (add_le_add h le_rfl)))
    (product_exact v D)

theorem taylor_value (x : R) :
    taylor v D x = ⨅ n : ℕ, v (D^[n] x) + n := by
  rfl

private theorem taylor_shift (x : R) : taylor v D x ≤ taylor v D (D x) + 1 := by
  obtain ⟨n, hn, _⟩ := first_lowest v D (D x)
  refine (lowest_le v D x (n+1)).trans ?_
  change weight v D x (n+1) ≤ lowest v D (D x) + 1
  rw [← hn, weight, weight, Function.iterate_succ_apply, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem taylor_preserve (E : Derivation ℤ R R)
    (hcomm : Function.Commute D E) (hE : ∀ x, v x ≤ v (E x) + 1) (x : R) :
    taylor v D x ≤ taylor v D (E x) + 1 := by
  obtain ⟨n, hn, _⟩ := first_lowest v D (E x)
  refine (lowest_le v D x n).trans ?_
  change weight v D x n ≤ lowest v D (E x) + 1
  rw [← hn, weight, weight, hcomm.iterate_left n x, add_right_comm]
  exact add_le_add (hE _) le_rfl

variable {ι : Type*} [IsLocalRing R]

/-- To preserve a finite list of lower bounds, impose the bounds also on the
first few derivatives before taking the Taylor value. A finite value on any
one of these jets ensures a finite value on at least one original element. -/
theorem taylor_approximation (D : ι → Derivation ℤ R R)
    (hcomm : ∀ i j, Function.Commute (D i) (D j))
    (hstable : ∀ i x, x ∈ IsLocalRing.maximalIdeal R → D i x ∈ IsLocalRing.maximalIdeal R)
    (M : ℕ)
    (base : ∀ s : Finset R, (∀ x ∈ s, x ∈ IsLocalRing.maximalIdeal R) →
      (∃ x ∈ s, x ≠ 0) → ∃ b : AddValuation R ℝ≥0∞,
        (∀ x ∈ s, M ≤ b x) ∧ ∃ x ∈ s, b x ≠ ∞)
    (t : Finset ι) (s : Finset R) (hs : ∀ x ∈ s, x ∈ IsLocalRing.maximalIdeal R)
    (hne : ∃ x ∈ s, x ≠ 0) :
    ∃ w : AddValuation R ℝ≥0∞, (∀ x ∈ s, M ≤ w x) ∧ (∃ x ∈ s, w x ≠ ∞) ∧
      ∀ i ∈ t, ∀ x, w x ≤ w (D i x) + 1 := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨b, hb, hfin⟩ := base s hs hne
    exact ⟨b, hb, hfin, by simp⟩
  | @insert i t _ ih =>
    let jets := s.biUnion fun x => (range (M+1)).image fun n => (D i)^[n] x
    have hmem (x) (hx : x ∈ s) (n : ℕ) (hn : n ≤ M) : (D i)^[n] x ∈ jets :=
      mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨n, mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩⟩
    have hjets : ∀ z ∈ jets, z ∈ IsLocalRing.maximalIdeal R := by
      intro z hz
      obtain ⟨x, hx, hm⟩ := mem_biUnion.mp hz
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      clear hm hn hz
      induction n with
      | zero => exact hs _ hx
      | succ n hn => rw [Function.iterate_succ_apply']; exact hstable _ _ hn
    obtain ⟨x, hx, hx0⟩ := hne
    obtain ⟨b, hb, ⟨z, hz, hzfin⟩, hder⟩ := ih jets hjets ⟨x, hmem _ hx 0 (Nat.zero_le M), hx0⟩
    refine ⟨taylor b (D i), ?_, ?_, ?_⟩
    · intro a ha
      change (M : ℝ≥0∞) ≤ ⨅ n, weight b (D i) a n
      refine le_iInf fun n => ?_
      rcases le_total n M with hn | hn
      · exact (hb _ (hmem _ ha n hn)).trans le_self_add
      exact (Nat.cast_le.mpr hn).trans le_add_self
    · obtain ⟨a, ha, hm⟩ := mem_biUnion.mp hz
      obtain ⟨n, _, rfl⟩ := mem_image.mp hm
      exact ⟨a, ha, ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hzfin, ENNReal.natCast_ne_top n⟩)
        (lowest_le b (D i) a n)⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact taylor_shift _ _
      exact taylor_preserve b _ _ (hcomm i j) (hder j hj)

end Kolchin
