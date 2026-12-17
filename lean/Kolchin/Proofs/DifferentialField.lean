-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Kolchin.Proofs.DifferentialPrimes
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Module.LinearMap.Rat

/-! Differential maps to fields detecting a prescribed non-nilpotent element. -/

@[expose] public section
namespace Kolchin.Fiber
universe u v
variable {m : ℕ} {R : Type u} [CommRing R] {S : Type v} [CommRing S]

open CommDiffRing

/-- Compatibility with a family of derivations. -/
def Preserves (m : ℕ) [CommDiffRing m R] [CommDiffRing m S] (f : R →+* S) : Prop :=
  ∀ i x, der (m := m) i (f x) = f (der (m := m) i x)

/-- The graph of a derivation, with values mapped to a common target. -/
def tangent (f : R →+* S) (D : Derivation ℤ R R) : R →+* TrivSqZeroExt S S where
  toFun x := (f x, f (D x))
  map_one' := TrivSqZeroExt.ext (map_one f) (by change f (D 1) = 0; simp)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (by change f (D 0) = 0; simp)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (by
    change f (D (x + y)) = f (D x) + f (D y)
    simp)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) (by
    change f (D (x * y)) = f x * f (D y) + f (D x) * f y
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mul_comm (f y)])

@[simp] theorem tangent_fst (f : R →+* S) (D : Derivation ℤ R R) (x : R) :
    (tangent f D x).fst = f x := rfl
@[simp] theorem tangent_snd (f : R →+* S) (D : Derivation ℤ R R) (x : R) :
    (tangent f D x).snd = f (D x) := rfl

/-- A section of the projection from dual numbers gives a derivation. -/
def sectionDer (f : S →+* TrivSqZeroExt S S) (h : ∀ x, (f x).fst = x) :
    Derivation ℤ S S :=
  Derivation.mk' (((TrivSqZeroExt.sndHom S S).toAddMonoidHom.comp f.toAddMonoidHom).toIntLinearMap)
    (by
      intro x y
      change (f (x*y)).snd = x * (f y).snd + y * (f x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, h x, h y]
      change x * (f y).snd + (f x).snd * y = _
      rw [mul_comm _ y])

theorem sectionDer_apply (f : S →+* TrivSqZeroExt S S) (h : ∀ x, (f x).fst = x) (x : S) :
    sectionDer f h x = (f x).snd := rfl

section
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

private theorem extend_fraction [IsDomain R] (D : Derivation ℤ R R) :
    ∃ d : Derivation ℤ K K,
      ∀ x, d (algebraMap R K x) = algebraMap R K (D x) := by
  let j := algebraMap R K
  have hunit (a : nonZeroDivisors R) : IsUnit (tangent j D a) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, tangent_fst]
    exact IsLocalization.map_units K a
  let f : K →+* TrivSqZeroExt K K := IsLocalization.lift hunit
  have hf (x : R) : f (j x) = tangent j D x := IsLocalization.lift_eq hunit _
  have eq : (TrivSqZeroExt.fstHom K K K).toRingHom.comp f = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext x
    change (f (j x)).fst = j x
    rw [hf, tangent_fst]
  refine ⟨sectionDer f (fun x => DFunLike.congr_fun eq x), fun x => ?_⟩
  change (f (j x)).snd = j (D x)
  rw [hf, tangent_snd]

private theorem fraction_derivations [IsDomain R] [CommDiffRing m R] :
    ∃ _ : CommDiffRing m K, Preserves m (algebraMap R K) := by
  choose D hD using fun i => extend_fraction K (der (m := m) (R := R) i)
  suffices hc : ∀ i j x, D i (D j x) = D j (D i x) from ⟨⟨D, hc⟩, hD⟩
  intro i j x
  let B := ⁅D i, D j⁆
  have hb (a : R) : B (algebraMap R K a) = 0 := by
    unfold B
    rw [Derivation.commutator_apply, hD, hD, hD, hD, der_comm i j, sub_self]
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  rw [← sub_eq_zero, ← Derivation.commutator_apply]
  change B _ = 0
  rw [B.leibniz_div, hb, hb, smul_zero, smul_zero, sub_zero, smul_zero]

end

private theorem quotient_derivations [Algebra ℚ R] [CommDiffRing m R] {p : Ideal R}
    (hp : p ∈ minimalPrimes R) :
    ∃ _ : CommDiffRing m (R ⧸ p), Preserves m (Ideal.Quotient.mk p) := by
  let f := (Ideal.Quotient.mk p).toIntAlgHom
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hstable (d : Derivation ℤ R R) (x : R) (h : f x = 0) : f (d x) = 0 := by
    let d' : Derivation ℚ R R := Derivation.mk' d.toLinearMap.toAddMonoidHom.toRatLinearMap d.leibniz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact differential_minimal_prime d' (fun a ha => by
      rw [Ideal.mem_bot.mp ha, map_zero]; exact Ideal.zero_mem _) hp x
      (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let D := fun i => Derivation.liftOfSurjective hf (hstable (der (m := m) i))
  have hD (i : Fin m) (x : R) : D i (f x) = f (der (m := m) i x) :=
    Derivation.liftOfSurjective_apply hf _ x
  suffices hc : ∀ i j x, D i (D j x) = D j (D i x) from ⟨⟨D, hc⟩, hD⟩
  intro i j x
  obtain ⟨a, rfl⟩ := hf x
  rw [hD, hD, hD, hD, der_comm i j]

/-- A non-nilpotent element survives in a differential field of the same universe. -/
theorem field_point [Algebra ℚ R] [CommDiffRing m R] (b : R) (hb : ¬IsNilpotent b) :
    ∃ (L : Type u) (_ : Field L) (_ : CommDiffRing m L) (f : R →+* L),
      Preserves m f ∧ f b ≠ 0 := by
  have hn : b ∉ sInf (minimalPrimes R) := by
    rw [minimalPrimes, Ideal.sInf_minimalPrimes]
    exact fun ⟨n, hn⟩ => hb ⟨n, Ideal.mem_bot.mp hn⟩
  rw [Ideal.mem_sInf] at hn
  push Not at hn
  obtain ⟨p, hp, hbp⟩ := hn
  have := hp.isPrime
  obtain ⟨dp, hdp⟩ := quotient_derivations (m := m) hp
  obtain ⟨df, hdf⟩ := fraction_derivations (FractionRing (R ⧸ p)) (R := R ⧸ p) (m := m)
  let j := algebraMap (R ⧸ p) (FractionRing (R ⧸ p))
  refine ⟨FractionRing (R ⧸ p), inferInstance, df, j.comp (Ideal.Quotient.mk p), ?_, ?_⟩
  · intro i x
    rw [RingHom.comp_apply, RingHom.comp_apply, hdf i, hdp i]
  · intro he
    exact hbp (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (R ⧸ p) (FractionRing (R ⧸ p)) (he.trans (map_zero j).symm)))

end Kolchin.Fiber
