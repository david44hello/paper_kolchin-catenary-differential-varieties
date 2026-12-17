-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Normalized limits of real semivaluations with bounded differentiation loss. -/

public section
namespace Kolchin
open Filter Topology
open scoped ENNReal

variable {R ι : Type*} [CommRing R]

/-- Dividing by the value of the distinguished element sends the differentiation
loss to zero. A single ultrafilter gives simultaneous convergence at every element. -/
theorem contractive_limit (D : ι → R → R) (h : R)
    (approx : ∀ n : ℕ, 0 < n → ∃ v : AddValuation R ℝ≥0∞,
      n ≤ v h ∧ v h ≠ ∞ ∧ ∀ i x, v x ≤ v (D i x) + 1) :
    ∃ w : AddValuation R ℝ≥0∞, w h = 1 ∧ ∀ i x, w x ≤ w (D i x) := by
  choose v hv using fun n : ℕ => approx (n+1) (Nat.succ_pos n)
  have pos (n : ℕ) : v n h ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos n)) (hv n).1)
  have fin (n : ℕ) : v n h ≠ ∞ := (hv n).2.1
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let F : Filter ℕ := U
  let a (x : R) (n : ℕ) := v n x / v n h
  let W (x : R) := (U.map (a x)).lim
  have ht (x : R) : Tendsto (a x) F (𝓝 (W x)) := (U.map (a x)).le_nhds_lim
  have hzero : W 0 = ∞ := by
    apply tendsto_nhds_unique (ht 0)
    simp [a, ENNReal.top_div, fin]
  have hone : W 1 = 0 := by
    apply tendsto_nhds_unique (ht 1)
    simp [a]
  have hmul (x y : R) : W (x*y) = W x + W y := by
    apply tendsto_nhds_unique (ht (x*y))
    simpa only [a, AddValuation.map_mul, ENNReal.add_div] using (ht x).add (ht y)
  have hadd (x y : R) : min (W x) (W y) ≤ W (x+y) := by
    apply le_of_tendsto_of_tendsto ((ht x).min (ht y)) (ht (x+y))
    exact Eventually.of_forall fun n =>
      ((v n).map_add' x y).elim (fun hxy => min_le_of_left_le (ENNReal.div_le_div_right hxy _))
        (fun hxy => min_le_of_right_le (ENNReal.div_le_div_right hxy _))
  refine ⟨AddValuation.of W hzero hone hadd hmul, ?_, ?_⟩
  · apply tendsto_nhds_unique (ht h)
    have eq : a h = fun _ => 1 := funext fun n => ENNReal.div_self (pos n) (fin n)
    rw [eq]
    exact tendsto_const_nhds
  · intro i x
    have err := ENNReal.tendsto_inv_nat_nhds_zero.mono_left (Ultrafilter.of_le atTop)
    suffices W x ≤ W (D i x) + 0 by simpa only [add_zero, AddValuation.of_apply] using this
    apply le_of_tendsto_of_tendsto (ht x) ((ht (D i x)).add err)
    refine Eventually.of_forall fun n => ?_
    have hb := ENNReal.div_le_div_right ((hv n).2.2 i x) (v n h)
    rw [ENNReal.add_div, one_div] at hb
    exact hb.trans (add_le_add le_rfl (ENNReal.inv_le_inv.mpr
      ((Nat.cast_le.mpr (Nat.le_succ n)).trans (hv n).1)))

/-- Units have zero value for a nonnegative additive valuation. -/
theorem unit_value (v : AddValuation R ℝ≥0∞) {x : R} (hx : IsUnit x) : v x = 0 := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  apply le_antisymm _ (show 0 ≤ v x from bot_le)
  exact le_self_add.trans_eq ((v.map_mul x y).symm.trans (by rw [hy, v.map_one]))

/-- The infinite and positive loci are stable primes. The distinguished element
separates them, and every element of the positive locus is a nonunit. -/
theorem differential_centers [IsLocalRing R] (D : ι → R → R) (h : R)
    (w : AddValuation R ℝ≥0∞) (hw : w h = 1) (hd : ∀ i x, w x ≤ w (D i x)) :
    ∃ P Q : Ideal R, P.IsPrime ∧ Q.IsPrime ∧ P < Q ∧ Q ≤ IsLocalRing.maximalIdeal R ∧
      h ∉ P ∧ h ∈ Q ∧ (∀ x, x ∈ P ↔ w x = ∞) ∧ (∀ x, x ∈ Q ↔ 0 < w x) ∧
      (∀ i x, x ∈ P → D i x ∈ P) ∧ (∀ i x, x ∈ Q → D i x ∈ Q) := by
  let Q : Ideal R := {
    carrier := {x | 0 < w x}
    zero_mem' := by simp
    add_mem' := fun ha hb => w.map_lt_add ha hb
    smul_mem' := by
      intro a x hx
      change 0 < w (a * x)
      rw [w.map_mul]
      exact lt_of_lt_of_le hx le_add_self }
  have hQ : Q.IsPrime := by
    refine ⟨fun he => ?_, ?_⟩
    · have h1 : (1 : R) ∈ Q := by rw [he]; trivial
      exact (show 0 < w 1 from h1).ne' w.map_one
    · intro x y hxy
      change 0 < w (x*y) at hxy
      change 0 < w x ∨ 0 < w y
      simpa [w.map_mul] using hxy
  have hph : h ∉ w.supp := by simp [AddValuation.mem_supp_iff, hw]
  have hqh : h ∈ Q := by change 0 < w h; simp [hw]
  have hP : w.supp.IsPrime := by
    refine ⟨fun he => hph (by rw [he]; trivial), ?_⟩
    intro x y hxy
    simpa only [AddValuation.mem_supp_iff, AddValuation.map_mul, ENNReal.add_eq_top] using hxy
  refine ⟨w.supp, Q, hP, hQ, ⟨?_, fun hle => hph (hle hqh)⟩, ?_, hph, hqh,
    w.mem_supp_iff, fun _ => Iff.rfl, ?_, ?_⟩
  · intro x hx
    change 0 < w x
    rw [(w.mem_supp_iff x).mp hx]
    exact ENNReal.zero_lt_top
  · intro x hx
    exact fun hu => (ne_of_gt (show 0 < w x from hx)) (unit_value w hu)
  · intro i x hx
    exact (w.mem_supp_iff _).mpr (top_unique (((w.mem_supp_iff _).mp hx).ge.trans (hd i x)))
  · intro i x hx
    exact lt_of_lt_of_le hx (hd i x)

end Kolchin
