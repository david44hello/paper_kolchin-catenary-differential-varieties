-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.AtPrime
public import Kolchin.Proofs.TaylorFamily
public import Kolchin.Proofs.Variation

/-! Deforming the specialization so that no nonzero element has infinite value. -/

public section
namespace Kolchin
open CommDiffRing Deform
open scoped ENNReal
universe u

/-- The coefficient derivations of the integral variations act on the
coordinate domain. A directed family of Taylor deformations makes their
common stable support trivial while leaving the positive ideal unchanged. -/
theorem lemma_4_2_proof {m d : ℕ} {K A : Type u} [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [CommDiffRing m A]
    (x : Fin d → A) (Q : Ideal A) (hQ : Q.IsPrime) (hne : Q ≠ ⊥)
    (hd : ∀ i a, a ∈ Q → CommDiffRing.der (m := m) i a ∈ Q)
    (hmin : ∀ P : Ideal A, P.IsPrime → P < Q →
      (∀ i a, a ∈ P → CommDiffRing.der (m := m) i a ∈ P) →
      (∀ p : DiffPoly m d K, evalJetAlong (algebraMap K A) x p ∈ P → p = 0) → P = ⊥)
    (hvar : ∀ k : Fin d, ∃ E : (Fin m → ℕ) → Derivation ℤ A A,
      (∀ I a, E I (algebraMap K A a) = 0) ∧
      (∀ I i a, E I (CommDiffRing.der (m := m) i a) =
        CommDiffRing.der (m := m) i (E I a) +
        if I i = 0 then 0 else E (Function.update I i (I i - 1)) a) ∧
      (∀ I j, j ≠ k → E I (x j) = 0) ∧
      {I | E I (x k) ≠ 0}.Finite ∧ ∃ I, E I (x k) ≠ 0) :
    ∃ w : AddValuation A ENNReal,
      (∀ a, w a = ⊤ ↔ a = 0) ∧
      (∀ i a, w a ≤ w (CommDiffRing.der (m := m) i a)) ∧
      (∀ a : K, a ≠ 0 → w (algebraMap K A a) = 0) ∧
      (∀ a, 0 < w a → a ∈ Q) ∧ (∃ a, a ≠ 0 ∧ 0 < w a) := by
  classical
  let := ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra
  choose V hv using hvar
  have hs (k : Fin d) : ShiftRule (V k) := (hv k).2.1
  have lead (k : Fin d) : ∃ I, V k I (x k) ≠ 0 ∧
      ∀ L, toLex I < toLex L → V k L (x k) = 0 := by
    let s := (hv k).2.2.2.1
    obtain ⟨a,ha⟩ := (hv k).2.2.2.2
    obtain ⟨I, hi, hmax⟩ := s.toFinset.exists_max_image toLex
      ⟨a, s.mem_toFinset.mpr ha⟩
    refine ⟨I,s.mem_toFinset.mp hi,fun L hlt => ?_⟩
    exact by_contra fun h => hlt.not_ge (hmax L (s.mem_toFinset.mpr h))
  choose top ht using lead
  obtain ⟨b,hb,hb0⟩ := Set.exists_of_ssubset (show ((⊥ : Ideal A) : Set A) ⊂ (Q : Set A) from
    ⟨(bot_le : (⊥ : Ideal A) ≤ Q), fun h => hne (le_bot_iff.mp h)⟩)
  let c (k : Fin d) := V k (top k) (x k)
  let z := b * ∏ k, c k
  have hz : z ≠ 0 := mul_ne_zero (fun h => hb0 (Ideal.mem_bot.mpr h))
    (Finset.prod_ne_zero_iff.mpr (fun k _ => (ht k).1))
  have hzQ : z ∈ Q := Q.mul_mem_right _ hb
  obtain ⟨v,hdv,hvz,hm⟩ := specialization Q hd z hz hzQ
  let E (p : Fin d × (Fin m → ℕ)) := V p.1 p.2
  have hc (i : Fin m) (p : Fin d × (Fin m → ℕ)) :
      (∀ a, E p (der (m := m) i a) = der (m := m) i (E p a)) ∨
      ∃ q, ∀ a, E p (der (m := m) i a) = der (m := m) i (E p a) + E q a := by
    by_cases he : p.2 i = 0
    · exact Or.inl fun a => by simpa only [he, ↓reduceIte, add_zero] using hs p.1 p.2 i a
    exact Or.inr ⟨(p.1, Function.update p.2 i (p.2 i - 1)), fun a => by
      simpa only [he, ↓reduceIte] using hs p.1 p.2 i a⟩
  obtain ⟨w,hw,hpos,hdw,hstab⟩ := deform v E (der (m := m)) hdv hc
  have hzp : 0 < w z := (hpos z).mpr (by rw [hvz]; exact zero_lt_one)
  have hzn : z ∉ w.supp := by
    intro h
    have hl := hw z
    rw [(w.mem_supp_iff _).mp h,hvz] at hl
    exact ENNReal.one_ne_top (top_unique hl)
  have hcp (k : Fin d) : c k ∉ w.supp := by
    intro h
    exact hzn (w.supp.mul_mem_left _ (w.supp.mem_of_dvd
      (Finset.dvd_prod_of_mem c (Finset.mem_univ k)) h))
  have hp : w.supp.IsPrime := by
    refine ⟨fun he => hzn (by rw [he]; trivial), ?_⟩
    intro a b hab
    simpa only [AddValuation.mem_supp_iff, AddValuation.map_mul, ENNReal.add_eq_top] using hab
  have hq (a : A) (ha : 0 < w a) : a ∈ Q := hm a ((hpos a).mp ha)
  have hsQ : w.supp < Q := by
    refine ⟨?_, fun h => hzn (h hzQ)⟩
    intro a ha
    exact hq a (by rw [(w.mem_supp_iff _).mp ha]; exact ENNReal.zero_lt_top)
  have hzero : w.supp = ⊥ := by
    apply hmin w.supp hp hsQ
    · intro i a ha
      exact (w.mem_supp_iff _).mpr (top_unique
        (((w.mem_supp_iff _).mp ha).ge.trans (hdw i a)))
    apply variation_indep x _ hp V (fun k => (hv k).1) hs (fun k => (hv k).2.2.1)
    · exact fun k I a ha => (w.mem_supp_iff _).mpr
        (hstab (k,I) a ((w.mem_supp_iff _).mp ha))
    · exact fun k => ⟨top k,hcp k,(ht k).2⟩
  refine ⟨w, ?_, hdw, ?_, hq, z, hz, hzp⟩
  · intro a
    rw [← w.mem_supp_iff, hzero, Ideal.mem_bot]
  · exact fun a ha => unit_value w ((isUnit_iff_ne_zero.mpr ha).map (algebraMap K A))

end Kolchin
