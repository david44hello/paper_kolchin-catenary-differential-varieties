-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Differentiating an algebraic relation in characteristic zero. -/

public section
namespace Kolchin.Exchange
open Set Polynomial AlgebraicIndependent

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem closure_alg {X : Set F} {z : F} :
    z ∈ (matroid K F).closure X ↔ IsAlgebraic (Algebra.adjoin K X) z := by
  rw [matroid_closure_eq]
  exact Subalgebra.mem_algebraicClosure _ _

private theorem separant [CharZero F] {A : Subalgebra K F} {z : F}
    (h : IsAlgebraic A z) :
    ∃ p : Polynomial A, aeval z p = 0 ∧ aeval z (derivative p) ≠ 0 := by
  classical
  obtain ⟨p, hp, hr⟩ := h
  let B := {q : Polynomial A | q ≠ 0 ∧ aeval z q = 0}
  obtain ⟨q,⟨hq,hz⟩,hmin⟩ := (measure (fun p : Polynomial A => p.natDegree)).wf.has_min B
    ⟨p,hp,hr⟩
  refine ⟨q,hz,?_⟩
  have hdeg : q.natDegree ≠ 0 := by
    intro he
    have hc := eq_C_of_natDegree_eq_zero he
    rw [hc, aeval_C] at hz
    exact hq (hc.trans (by rw [show q.coeff 0 = 0 from Subtype.ext hz, map_zero]))
  have hd : derivative q ≠ 0 := by
    intro he
    have hc := congrArg (fun r : Polynomial A => r.coeff (q.natDegree-1)) he
    rw [coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hdeg), coeff_zero] at hc
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hdeg)] at hc
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq) (Nat.cast_ne_zero.mpr hdeg) hc
  exact fun hzero => hmin (derivative q) ⟨hd,hzero⟩ (natDegree_derivative_lt hdeg)

private theorem residual {A T : Subalgebra K F} (D : Derivation ℤ F F)
    (ha : A ≤ T) (hd : ∀ a ∈ A, D a ∈ T) {z : F} (hz : z ∈ T)
    (p : Polynomial A) :
    aeval z p ∈ T ∧ D (aeval z p) - aeval z (derivative p) * D z ∈ T := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, derivative_C, map_zero, zero_mul, sub_zero]
    exact ⟨ha a.property,hd _ a.property⟩
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
    exact ⟨T.add_mem hp.1 hq.1,T.add_mem hp.2 hq.2⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add, map_mul _ (C a * X ^ n) X,
      map_mul _ (derivative (C a * X ^ n)) X, aeval_X, D.leibniz, smul_eq_mul, smul_eq_mul]
    refine ⟨T.mul_mem ih.1 hz, ?_⟩
    convert T.mul_mem hz ih.2 using 1
    ring

/-- If D sends all generators of X into the algebraic closure of Y, then it
sends every element algebraic over X into that closure, provided X is contained
in Y and D preserves the base field. -/
theorem derivative_closure [CharZero F] {X Y : Set F} (hxy : X ⊆ Y)
    (D : Derivation ℤ F F)
    (hk : ∀ a : K, ∃ b : K, D (algebraMap K F a) = algebraMap K F b)
    (hd : ∀ a ∈ X, D a ∈ Y) {z : F} (hz : z ∈ (matroid K F).closure X) :
    D z ∈ (matroid K F).closure Y := by
  let T := (Subalgebra.algebraicClosure (Algebra.adjoin K Y) F).restrictScalars K
  have ht (a : F) : a ∈ T ↔ a ∈ (matroid K F).closure Y := by
    rw [closure_alg]
    exact Subalgebra.mem_algebraicClosure _ _
  have hyt : Y ⊆ T := fun a ha => (ht a).mpr
    ((matroid K F).subset_closure Y (by simp) ha)
  have ha : Algebra.adjoin K X ≤ T := Algebra.adjoin_le (hxy.trans hyt)
  have hd' : ∀ a ∈ Algebra.adjoin K X, D a ∈ T := by
    intro a h
    induction h using Algebra.adjoin_induction with
    | mem x hx => exact hyt (hd x hx)
    | algebraMap r =>
      obtain ⟨b,hb⟩ := hk r
      rw [hb]
      exact T.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | mul x y hx hy ihx ihy =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact T.add_mem (T.mul_mem (ha hx) ihy) (T.mul_mem (ha hy) ihx)
  obtain ⟨p,hp,hn⟩ := separant (closure_alg.mp hz)
  have aux := residual D ha hd' ((ht z).mpr ((matroid K F).closure_mono hxy hz))
  have hdv := (aux (derivative p)).1
  have hv := (aux p).2
  rw [hp, map_zero, zero_sub, neg_mem_iff] at hv
  have hinv : (aeval z (derivative p))⁻¹ ∈ T := (ht _).mpr
    (closure_alg.mpr (closure_alg.mp ((ht _).mp hdv)).inv)
  apply (ht _).mp
  simpa only [inv_mul_cancel_left₀ hn] using T.mul_mem hinv hv

end Kolchin.Exchange
