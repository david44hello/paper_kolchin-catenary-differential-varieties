-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Polynomial lemmas for the Ritt–Raudenbush argument

* `mem_vars_iff_degreeOf_pos`, and degree bounds for `pderiv`.
* `topCoeff p v k`, `lowPart p v k`: `p = topCoeff * X v ^ k + lowPart`, splitting off the
  monomials divisible by `v ^ k`.
* `pseudo_div`: pseudo-division by `a * X v ^ d + g₀` with respect to the variable `v`, which does
  not raise the degree in any variable absent from the divisor.
-/

@[expose] public section

namespace Kolchin

namespace RittRaudenbush

universe u

open MvPolynomial

variable {σ R : Type*} [CommRing R]

theorem mem_vars_iff_degreeOf_pos {p : MvPolynomial σ R} {y : σ} :
    y ∈ p.vars ↔ 0 < degreeOf y p := by
  rw [mem_vars_iff_mem_support, degreeOf_eq_sup, Finset.lt_sup_iff]
  simp only [Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]

theorem degreeOf_eq_zero_of_notMem {p : MvPolynomial σ R} {y : σ} (h : y ∉ p.vars) :
    degreeOf y p = 0 := by
  by_contra h'
  exact h (mem_vars_iff_degreeOf_pos.2 (Nat.pos_of_ne_zero h'))

theorem mem_vars_of_degreeOf_le {p q : MvPolynomial σ R} {y : σ}
    (hle : degreeOf y q ≤ degreeOf y p) (h : y ∈ q.vars) : y ∈ p.vars :=
  mem_vars_iff_degreeOf_pos.2 (lt_of_lt_of_le (mem_vars_iff_degreeOf_pos.1 h) hle)

/-! ## Partial derivatives -/

theorem degreeOf_pderiv_le (v y : σ) (p : MvPolynomial σ R) :
    degreeOf y (pderiv v p) ≤ degreeOf y p := by
  classical
  rw [degreeOf_le_iff]
  intro t ht
  rw [mem_support_iff, coeff_pderiv] at ht
  have hne : p.coeff (t + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul ht
  refine le_trans ?_ (monomial_le_degreeOf y (mem_support_iff.2 hne))
  simp [Finsupp.add_apply]

theorem vars_pderiv_subset (v : σ) (p : MvPolynomial σ R) : (pderiv v p).vars ⊆ p.vars :=
  fun y hy => mem_vars_of_degreeOf_le (degreeOf_pderiv_le v y p) hy

theorem degreeOf_pderiv_lt (v : σ) (p : MvPolynomial σ R) (hv : v ∈ p.vars) :
    degreeOf v (pderiv v p) < degreeOf v p := by
  classical
  rw [degreeOf_lt_iff (mem_vars_iff_degreeOf_pos.1 hv)]
  intro t ht
  rw [mem_support_iff, coeff_pderiv] at ht
  have hne : p.coeff (t + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul ht
  have := monomial_le_degreeOf v (mem_support_iff.2 hne)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

theorem exists_support_degreeOf (v : σ) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ t ∈ p.support, t v = degreeOf v p := by
  obtain ⟨t, ht, hteq⟩ :=
    Finset.exists_mem_eq_sup p.support (support_nonempty.2 hp) (fun t => t v)
  exact ⟨t, ht, by rw [degreeOf_eq_sup, hteq]⟩

theorem pderiv_ne_zero [IsDomain R] [CharZero R] (v : σ) (p : MvPolynomial σ R)
    (hv : v ∈ p.vars) : pderiv v p ≠ 0 := by
  classical
  have hp : p ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨t, ht, htv⟩ := exists_support_degreeOf v hp
  have hpos : 1 ≤ t v := by rw [htv]; exact mem_vars_iff_degreeOf_pos.1 hv
  intro h0
  have hc := coeff_pderiv (i := v) p (t - Finsupp.single v 1)
  rw [h0, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hpos)] at hc
  have h00 : (0 : MvPolynomial σ R).coeff (t - Finsupp.single v 1) = 0 := by simp
  rw [h00] at hc
  have hnum : (((t - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : R) + 1 ≠ 0 := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    exact_mod_cast Nat.succ_ne_zero (t v - 1)
  exact mul_ne_zero (mem_support_iff.1 ht) hnum hc.symm

/-! ## Splitting off the top power of a variable -/

/-- The quotient of `p` by `v ^ k`, monomial by monomial. -/
noncomputable def topCoeff (p : MvPolynomial σ R) (v : σ) (k : ℕ) : MvPolynomial σ R :=
  p.divMonomial (Finsupp.single v k)

/-- The monomials of `p` not divisible by `v ^ k`. -/
noncomputable def lowPart (p : MvPolynomial σ R) (v : σ) (k : ℕ) : MvPolynomial σ R :=
  p.modMonomial (Finsupp.single v k)

theorem topCoeff_mul_add_lowPart (p : MvPolynomial σ R) (v : σ) (k : ℕ) :
    p = topCoeff p v k * X v ^ k + lowPart p v k := by
  rw [X_pow_eq_monomial, mul_comm, topCoeff, lowPart, divMonomial_add_modMonomial]

theorem degreeOf_topCoeff_le (p : MvPolynomial σ R) (v : σ) (k : ℕ) (y : σ) :
    degreeOf y (topCoeff p v k) ≤ degreeOf y p := by
  rw [degreeOf_le_iff]
  intro t ht
  rw [mem_support_iff, topCoeff, coeff_divMonomial] at ht
  refine le_trans ?_ (monomial_le_degreeOf y (mem_support_iff.2 ht))
  simp [Finsupp.add_apply]

theorem vars_topCoeff_subset (p : MvPolynomial σ R) (v : σ) (k : ℕ) :
    (topCoeff p v k).vars ⊆ p.vars :=
  fun y hy => mem_vars_of_degreeOf_le (degreeOf_topCoeff_le p v k y) hy

theorem notMem_vars_topCoeff (p : MvPolynomial σ R) (v : σ) :
    v ∉ (topCoeff p v (degreeOf v p)).vars := by
  intro hv
  rw [mem_vars_iff_degreeOf_pos] at hv
  have h0 : degreeOf v (topCoeff p v (degreeOf v p)) ≤ 0 := by
    rw [degreeOf_le_iff]
    intro t ht
    rw [mem_support_iff, topCoeff, coeff_divMonomial] at ht
    have := monomial_le_degreeOf v (mem_support_iff.2 ht)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  omega

theorem topCoeff_ne_zero (p : MvPolynomial σ R) (v : σ) (hv : v ∈ p.vars) :
    topCoeff p v (degreeOf v p) ≠ 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨t, ht, htv⟩ := exists_support_degreeOf v hp
  intro h0
  have hc : (topCoeff p v (degreeOf v p)).coeff (t - Finsupp.single v (degreeOf v p)) =
      p.coeff t := by
    rw [topCoeff, coeff_divMonomial, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 htv.ge)]
  have h00 : (0 : MvPolynomial σ R).coeff (t - Finsupp.single v (degreeOf v p)) = 0 := by simp
  rw [h0, h00] at hc
  exact mem_support_iff.1 ht hc.symm

theorem degreeOf_lowPart_le (p : MvPolynomial σ R) (v : σ) (k : ℕ) (y : σ) :
    degreeOf y (lowPart p v k) ≤ degreeOf y p := by
  rw [degreeOf_le_iff]
  intro t ht
  rw [mem_support_iff, lowPart] at ht
  by_cases h : Finsupp.single v k ≤ t
  · rw [coeff_modMonomial_of_le _ h] at ht
    exact absurd rfl ht
  · rw [coeff_modMonomial_of_not_le _ h] at ht
    exact monomial_le_degreeOf y (mem_support_iff.2 ht)

theorem vars_lowPart_subset (p : MvPolynomial σ R) (v : σ) (k : ℕ) :
    (lowPart p v k).vars ⊆ p.vars :=
  fun y hy => mem_vars_of_degreeOf_le (degreeOf_lowPart_le p v k y) hy

theorem degreeOf_lowPart_lt (p : MvPolynomial σ R) (v : σ) {k : ℕ} (hk : 0 < k) :
    degreeOf v (lowPart p v k) < k := by
  rw [degreeOf_lt_iff hk]
  intro t ht
  rw [mem_support_iff, lowPart] at ht
  by_contra h
  push Not at h
  rw [coeff_modMonomial_of_le _ (Finsupp.single_le_iff.2 h)] at ht
  exact ht rfl

/-! ## Pseudo-division -/

private theorem pseudo_div_aux [Nontrivial R] (a g₀ : MvPolynomial σ R) (v : σ) (d : ℕ)
    (hav : v ∉ a.vars) (hg₀ : degreeOf v g₀ < d) (N : ℕ) :
    ∀ p : MvPolynomial σ R, degreeOf v p ≤ N →
      ∃ (e : ℕ) (Q r : MvPolynomial σ R), a ^ e * p = Q * (a * X v ^ d + g₀) + r ∧
        degreeOf v r < d ∧
        ∀ y, y ≠ v → y ∉ a.vars → y ∉ g₀.vars → degreeOf y r ≤ degreeOf y p := by
  induction N with
  | zero =>
    intro p hp
    exact ⟨0, 0, p, by simp, by omega, fun _ _ _ _ => le_rfl⟩
  | succ N ih =>
    intro p hp
    by_cases hlt : degreeOf v p < d
    · exact ⟨0, 0, p, by simp, hlt, fun _ _ _ _ => le_rfl⟩
    push Not at hlt
    rcases Nat.lt_or_ge (degreeOf v p) (N + 1) with hN | hN
    · exact ih p (by omega)
    obtain ⟨k, hk⟩ : ∃ k, degreeOf v p = k := ⟨_, rfl⟩
    obtain ⟨b, p₀, hsplit, hbv, hp₀, hb, hpl⟩ : ∃ b p₀ : MvPolynomial σ R,
        p = b * X v ^ k + p₀ ∧ degreeOf v b = 0 ∧ degreeOf v p₀ < k ∧
        (∀ y, degreeOf y b ≤ degreeOf y p) ∧ (∀ y, degreeOf y p₀ ≤ degreeOf y p) := by
      refine ⟨topCoeff p v k, lowPart p v k, topCoeff_mul_add_lowPart p v k, ?_,
        degreeOf_lowPart_lt p v (by omega), degreeOf_topCoeff_le p v k,
        degreeOf_lowPart_le p v k⟩
      rw [← hk]
      exact degreeOf_eq_zero_of_notMem (notMem_vars_topCoeff p v)
    have hav0 : degreeOf v a = 0 := degreeOf_eq_zero_of_notMem hav
    obtain ⟨p', hp'⟩ : ∃ p', p' = a * p₀ - b * X v ^ (k - d) * g₀ := ⟨_, rfl⟩
    have hkey : a * p = b * X v ^ (k - d) * (a * X v ^ d + g₀) + p' := by
      have hpow : (X v : MvPolynomial σ R) ^ k = X v ^ (k - d) * X v ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (hk ▸ hlt)]
      rw [hp']
      conv_lhs => rw [hsplit, hpow]
      ring
    have hdeg : degreeOf v p' ≤ N := by
      have h1 : degreeOf v (a * p₀) < k :=
        lt_of_le_of_lt (degreeOf_mul_le _ _ _) (by omega)
      have h2 : degreeOf v (b * X v ^ (k - d) * g₀) < k := by
        have e1 := degreeOf_mul_le v (b * X v ^ (k - d)) g₀
        have e2 := degreeOf_mul_le v b (X v ^ (k - d))
        rw [degreeOf_X_self_pow] at e2
        omega
      have e3 := degreeOf_sub_le v (a * p₀) (b * X v ^ (k - d) * g₀)
      rw [← hp'] at e3
      have := max_lt h1 h2
      omega
    obtain ⟨e, Q, r, h1, h2, h3⟩ := ih p' hdeg
    refine ⟨e + 1, Q + a ^ e * (b * X v ^ (k - d)), r, ?_, h2, ?_⟩
    · rw [pow_succ, mul_assoc, hkey, mul_add, h1]
      ring
    · intro y hyv hya hyg
      refine (h3 y hyv hya hyg).trans ?_
      have hya0 := degreeOf_eq_zero_of_notMem hya
      have hyg0 := degreeOf_eq_zero_of_notMem hyg
      have hX : degreeOf y ((X v : MvPolynomial σ R) ^ (k - d)) = 0 :=
        degreeOf_X_pow_of_ne _ hyv
      have hby := hb y
      have hply := hpl y
      have e0 := degreeOf_sub_le y (a * p₀) (b * X v ^ (k - d) * g₀)
      rw [← hp'] at e0
      have e1 := degreeOf_mul_le y a p₀
      have e2 := degreeOf_mul_le y (b * X v ^ (k - d)) g₀
      have e3 := degreeOf_mul_le y b (X v ^ (k - d))
      have := max_le (show degreeOf y (a * p₀) ≤ degreeOf y p by omega)
        (show degreeOf y (b * X v ^ (k - d) * g₀) ≤ degreeOf y p by omega)
      omega

/-- Pseudo-division with respect to `v` by `a * v ^ d + g₀`, where `a` does not involve `v`. The
remainder has degree `< d` in `v`, and its degree in every variable absent from the divisor is at
most that of `p`. -/
theorem pseudo_div [Nontrivial R] (a g₀ : MvPolynomial σ R) (v : σ) (d : ℕ)
    (hav : v ∉ a.vars) (hg₀ : degreeOf v g₀ < d) (p : MvPolynomial σ R) :
    ∃ (e : ℕ) (Q r : MvPolynomial σ R), a ^ e * p = Q * (a * X v ^ d + g₀) + r ∧
      degreeOf v r < d ∧
      ∀ y, y ≠ v → y ∉ a.vars → y ∉ g₀.vars → degreeOf y r ≤ degreeOf y p :=
  pseudo_div_aux a g₀ v d hav hg₀ _ p le_rfl

end RittRaudenbush

end Kolchin
