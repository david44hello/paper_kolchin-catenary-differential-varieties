-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Kolchin.Proofs.RealCut
public import Kolchin.Proofs.TaylorValue

/-! Existence of a real contractive semivaluation separating the support and center. -/

public section
namespace Kolchin
open scoped ENNReal
universe u

/-- A finite set of derivative bounds gives a Taylor semivaluation with loss at
most one per derivation. Passing to the normalized limit eliminates the loss. -/
theorem lemma_3_1_proof {m : ℕ} {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℚ A]
    [CommDiffRing m A]
    (hmax : ∀ (i : Fin m) (a : A), a ∈ IsLocalRing.maximalIdeal A →
      CommDiffRing.der (m := m) i a ∈ IsLocalRing.maximalIdeal A)
    (h : A) (h0 : h ≠ 0) (hh : h ∈ IsLocalRing.maximalIdeal A) :
    ∃ w : AddValuation A ENNReal,
      (∀ (i : Fin m) (a : A), w a ≤ w (CommDiffRing.der (m := m) i a)) ∧ w h = 1 ∧
      {a | w a = ⊤} ⊂ {a | 0 < w a} ∧ {a | 0 < w a} ⊆ IsLocalRing.maximalIdeal A := by
  classical
  let D := CommDiffRing.der (m := m) (R := A)
  have hc : ∀ i j, Function.Commute (D i) (D j) := fun i j =>
    CommDiffRing.der_comm (m := m) (R := A) i j
  have approx (n : ℕ) (hn : 0 < n) : ∃ v : AddValuation A ℝ≥0∞,
      n ≤ v h ∧ v h ≠ ∞ ∧ ∀ i x, v x ≤ v (D i x) + 1 := by
    obtain ⟨v, hv, ⟨x, hx, hfin⟩, hder⟩ := taylor_approximation D hc hmax n
      (local_scale n hn) Finset.univ {h} (by simpa using hh)
      ⟨h, Finset.mem_singleton_self _, h0⟩
    rw [Finset.mem_singleton] at hx
    subst x
    exact ⟨v, hv _ (Finset.mem_singleton_self _), hfin, fun i => hder i (Finset.mem_univ i)⟩
  obtain ⟨w, hw, hd⟩ := contractive_limit (fun i => ⇑(D i)) h approx
  refine ⟨w, hd, hw, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    change w a = ∞ at ha
    change 0 < w a
    rw [ha]
    exact ENNReal.zero_lt_top
  · intro hsub
    have htop : w h = ∞ := hsub (show 0 < w h by simp [hw])
    exact ENNReal.one_ne_top (hw.symm.trans htop)
  · intro a ha
    exact fun hu => (ne_of_gt (show 0 < w a from ha)) (unit_value w hu)

end Kolchin
