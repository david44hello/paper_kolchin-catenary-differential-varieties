-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.LocalValuation
public import Kolchin.Proofs.DifferentialField
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Apply the local semivaluation construction at a differential prime. -/

public section
namespace Kolchin.Deform
open Fiber CommDiffRing
open scoped ENNReal

variable {m : ℕ} {A : Type*} [CommRing A] (Q : Ideal A) [Q.IsPrime]
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization.AtPrime B Q]

include Q in
private theorem extend (D : Derivation ℤ A A) :
    ∃ d : Derivation ℤ B B, ∀ a, d (algebraMap A B a) = algebraMap A B (D a) := by
  let j := algebraMap A B
  have hunit (a : Q.primeCompl) : IsUnit (tangent j D a) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, tangent_fst]
    exact IsLocalization.map_units B a
  let f : B →+* TrivSqZeroExt B B := IsLocalization.lift hunit
  have hf (a : A) : f (j a) = tangent j D a := IsLocalization.lift_eq hunit _
  have eq : (TrivSqZeroExt.fstHom B B B).toRingHom.comp f = RingHom.id B := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    ext a
    change (f (j a)).fst = j a
    rw [hf, tangent_fst]
  refine ⟨sectionDer f (fun x => DFunLike.congr_fun eq x), fun a => ?_⟩
  change (f (j a)).snd = j (D a)
  rw [hf, tangent_snd]

variable [CommDiffRing m A]
include Q in
private theorem extend_all :
    ∃ _ : CommDiffRing m B, Preserves m (algebraMap A B) := by
  choose D hD using fun i => extend Q B (der (m := m) (R := A) i)
  suffices hc : ∀ i j x, D i (D j x) = D j (D i x) from ⟨⟨D,hc⟩,hD⟩
  intro i j x
  let C := ⁅D i, D j⁆
  have hC (a : A) : C (algebraMap A B a) = 0 := by
    unfold C
    rw [Derivation.commutator_apply, hD, hD, hD, hD, der_comm i j, sub_self]
  obtain ⟨⟨a,s⟩, hs⟩ := IsLocalization.surj Q.primeCompl x
  have he := congrArg C hs
  rw [C.leibniz, hC, hC, smul_zero, zero_add, smul_eq_mul] at he
  apply sub_eq_zero.mp
  exact (IsLocalization.map_units B s).mul_right_inj.mp (he.trans (mul_zero _).symm)

private theorem localize_bounds [IsDomain B] [IsLocalRing B] [Algebra ℚ B]
    (hj : Function.Injective (algebraMap A B))
    (hd : ∀ i a, a ∈ Q → der (m := m) i a ∈ Q) (h : A) (h0 : h ≠ 0) (hh : h ∈ Q) :
    ∃ v : AddValuation A ℝ≥0∞, (∀ i a, v a ≤ v (der (m := m) i a)) ∧
      v h = 1 ∧ ∀ a, 0 < v a → a ∈ Q := by
  obtain ⟨db,hdb⟩ := extend_all Q B (m := m)
  have iffmem := fun a => IsLocalization.AtPrime.to_map_mem_maximal_iff B Q a
    (inferInstance : IsLocalRing B)
  have hmax (i : Fin m) (x : B) (hx : x ∈ IsLocalRing.maximalIdeal B) :
      der (m := m) i x ∈ IsLocalRing.maximalIdeal B := by
    let M := IsLocalRing.maximalIdeal B
    obtain ⟨⟨a,s⟩, hs⟩ := IsLocalization.surj Q.primeCompl x
    change x * algebraMap A B s = algebraMap A B a at hs
    have ha : a ∈ Q := (iffmem a).mp (hs ▸ M.mul_mem_right _ hx)
    have he := congrArg (der (m := m) i) hs
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdb i a] at he
    have hp : algebraMap A B s * der (m := m) i x ∈ M := by
      rw [eq_sub_of_add_eq' he]
      exact M.sub_mem ((iffmem _).mpr (hd i a ha)) (M.mul_mem_right _ hx)
    exact ((show M.IsPrime by infer_instance).mem_or_mem hp).resolve_left
      (IsLocalRing.notMem_maximalIdeal.mpr (IsLocalization.map_units B s))
  obtain ⟨w,hw,hwh,_,hc⟩ := lemma_3_1_proof hmax (algebraMap A B h)
    ((map_ne_zero_iff _ hj).mpr h0) ((iffmem _).mpr hh)
  exact ⟨w.comap (algebraMap A B), fun i a => (hw i _).trans_eq (congrArg w (hdb i a)), hwh,
    fun a ha => (iffmem _).mp (hc ha)⟩

/-- Pull back the semivaluation from the localization at the chosen prime. -/
theorem specialization [IsDomain A] [Algebra ℚ A]
    (hd : ∀ i a, a ∈ Q → der (m := m) i a ∈ Q) (h : A) (h0 : h ≠ 0) (hh : h ∈ Q) :
    ∃ v : AddValuation A ℝ≥0∞, (∀ i a, v a ≤ v (der (m := m) i a)) ∧
      v h = 1 ∧ ∀ a, 0 < v a → a ∈ Q := by
  let B := Localization.AtPrime Q
  let := ((algebraMap A B).comp (algebraMap ℚ A)).toAlgebra
  exact localize_bounds Q B (IsLocalization.injective B Q.primeCompl_le_nonZeroDivisors)
    hd h h0 hh

end Kolchin.Deform
