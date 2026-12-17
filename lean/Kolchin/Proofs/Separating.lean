-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Ring

/-! A triangular derivative criterion for independence modulo a prime ideal. -/

public section
namespace Kolchin.Deform
open MvPolynomial
variable {K A σ : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem partial_nonzero [CharZero K] {p : MvPolynomial σ K} {i : σ}
    (hi : i ∈ p.vars) : pderiv i p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support i).mp hi
  let e := d - Finsupp.single i 1
  have he : e + Finsupp.single i 1 = d :=
    Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hdi)
  intro h
  have hz := congrArg (fun q : MvPolynomial σ K => q.coeff e) h
  rw [coeff_pderiv, he] at hz
  simp only [AddMonoidAlgebra.coeff_zero] at hz
  have hn : (e i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e i)
  exact mul_ne_zero (mem_support_iff.mp hd) hn hz

private theorem partial_smaller [CharZero K] {p : MvPolynomial σ K} {i : σ}
    (hi : i ∈ p.vars) : (pderiv i p).totalDegree < p.totalDegree := by
  have hne : (pderiv i p).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun h => partial_nonzero hi (by
      ext d
      have hm : d ∉ (pderiv i p).support := by simp [h]
      simp only [AddMonoidAlgebra.coeff_zero]; exact not_not.mp (mt mem_support_iff.mpr hm)))
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image _ (fun e : σ →₀ ℕ => e.sum fun _ a => a) hne
  have htop : (pderiv i p).totalDegree ≤ d.sum (fun _ a => a) := Finset.sup_le hmax
  have hpd : d + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hd ⊢
    rw [coeff_pderiv] at hd
    exact left_ne_zero_of_mul hd
  have hb := le_totalDegree hpd
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hb
  simp only [Finsupp.sum_single_index] at hb
  exact lt_of_le_of_lt htop (by simpa using hb)

private theorem chain_rule (z : σ → A) (D : Derivation ℤ A A)
    (hc : ∀ a, D (algebraMap K A a) = 0) (p : MvPolynomial σ K) (i : σ)
    (h : ∀ j ∈ p.vars, j ≠ i → D (z j) = 0) :
    D (eval₂Hom (algebraMap K A) z p) = eval₂Hom (algebraMap K A) z (pderiv i p) * D (z i) := by
  classical
  let f := eval₂Hom (algebraMap K A) z
  have hs : p ∈ Algebra.adjoin K (X '' (p.vars : Set σ) : Set (MvPolynomial σ K)) := by
    rw [← supported_eq_adjoin_X]
    exact mem_supported_vars p
  change D (f p) = f (pderiv i p) * D (z i)
  generalize ht : (p.vars : Set σ) = t at hs
  have ht' : ∀ j ∈ t, j ≠ i → D (z j) = 0 := ht ▸ h
  clear h ht
  induction hs using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j,hj,rfl⟩ := hy
    by_cases he : j = i
    · subst j
      rw [pderiv_X_self, map_one, one_mul]
      exact congrArg D (eval₂Hom_X' _ _ _)
    rw [pderiv_X_of_ne he, map_zero, zero_mul]
    rw [show f (X j) = z j from eval₂Hom_X' _ _ _]
    exact ht' j hj he
  | algebraMap a =>
    rw [← C_eq_algebraMap, pderiv_C, map_zero, zero_mul]
    rw [show f (C a) = algebraMap K A a from eval₂Hom_C _ _ _]
    exact hc a
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, add_mul]
  | mul a b _ _ ha hb =>
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, ha, hb, pderiv_mul, map_add,
      map_mul, map_mul]
    ring

/-- If each finite nonempty list of generators can be differentiated in one
coordinate while keeping all the others fixed, they remain independent
modulo any prime preserved by the chosen differentiations and avoiding their pivots. -/
theorem separating_independence [CharZero K] (P : Ideal A) (hP : P.IsPrime) (z : σ → A)
    (hsep : ∀ S : Finset σ, S.Nonempty →
      ∃ i ∈ S, ∃ D : Derivation ℤ A A, (∀ a, D (algebraMap K A a) = 0) ∧
        (∀ a ∈ P, D a ∈ P) ∧ D (z i) ∉ P ∧ ∀ j ∈ S, j ≠ i → D (z j) = 0) :
    ∀ p : MvPolynomial σ K, eval₂Hom (algebraMap K A) z p ∈ P → p = 0 := by
  classical
  intro p
  induction p using (measure (fun q : MvPolynomial σ K => q.totalDegree)).wf.induction with
  | h p ih =>
    intro hp
    rcases p.vars.eq_empty_or_nonempty with hem | hne
    · have he := vars_eq_empty_iff_eq_C.mp hem
      rw [he, eval₂Hom_C] at hp
      by_cases hz : p.coeff 0 = 0
      · exact he.trans (by rw [hz, map_zero])
      have un := (isUnit_iff_ne_zero.mpr hz).map (algebraMap K A)
      exact False.elim (hP.one_notMem (P.mem_of_dvd un.dvd hp))
    obtain ⟨i,hi,D,hc,hs,hn,hh⟩ := hsep _ hne
    have hd := hs _ hp
    rw [chain_rule z D hc p i hh] at hd
    exact False.elim (partial_nonzero hi (ih _ (partial_smaller hi)
      ((hP.mem_or_mem hd).resolve_right hn)))

end Kolchin.Deform
