-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.LocalValuation
public import Kolchin.Proofs.ValuationLimit

/-! Lemma 3.1 with its final clause: the support and the center are differential primes. -/

@[expose] public section

namespace Kolchin

universe u

theorem lemma_3_1_full_proof {m : ℕ} {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra ℚ A] [CommDiffRing m A]
    (hmax : ∀ (i : Fin m) (a : A), a ∈ IsLocalRing.maximalIdeal A →
      CommDiffRing.der (m := m) i a ∈ IsLocalRing.maximalIdeal A)
    (h : A) (h0 : h ≠ 0) (hh : h ∈ IsLocalRing.maximalIdeal A) :
    ∃ w : AddValuation A ENNReal,
      (∀ (i : Fin m) (a : A), w a ≤ w (CommDiffRing.der (m := m) i a)) ∧ w h = 1 ∧
      {a | w a = ⊤} ⊂ {a | 0 < w a} ∧ {a | 0 < w a} ⊆ IsLocalRing.maximalIdeal A ∧
      ∃ P Q : Ideal A, P.IsPrime ∧ Q.IsPrime ∧ (∀ x, x ∈ P ↔ w x = ⊤) ∧
        (∀ x, x ∈ Q ↔ 0 < w x) ∧
        (∀ (i : Fin m) (x : A), x ∈ P → CommDiffRing.der (m := m) i x ∈ P) ∧
        (∀ (i : Fin m) (x : A), x ∈ Q → CommDiffRing.der (m := m) i x ∈ Q) := by
  obtain ⟨w, hd, hw, hsub, hmx⟩ := lemma_3_1_proof hmax h h0 hh
  obtain ⟨P, Q, hP, hQ, -, -, -, -, hPw, hQw, hPd, hQd⟩ :=
    differential_centers (fun i => ⇑(CommDiffRing.der (m := m) (R := A) i)) h w hw hd
  exact ⟨w, hd, hw, hsub, hmx, P, Q, hP, hQ, hPw, hQw, hPd, hQd⟩

end Kolchin
