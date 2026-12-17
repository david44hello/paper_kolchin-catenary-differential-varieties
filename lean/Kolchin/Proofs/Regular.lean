-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.DifferentialTensor
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Independent coordinates after a scalar extension. -/

public section
namespace Kolchin.Block
open scoped TensorProduct
open Algebra.TensorProduct MvPolynomial

variable {A B R U K : Type*} [CommRing A] [CommRing B] [CommRing R] [Field U] [Field K]
  {σ : Type*}

private theorem regular_back (f : R →+* B) (hf : Function.Injective f) {x : R}
    (h : IsLeftRegular (f x)) : IsLeftRegular x := by
  intro a b hab
  apply hf
  apply h
  exact (map_mul f x a).symm.trans ((congrArg f hab).trans (map_mul f x b))

private theorem regular_over [Algebra A B] [Algebra A K] [Algebra A U]
    [Algebra B K] [IsScalarTower A B K] [Module.Flat B K] [IsDomain (B ⊗[A] U)]
    (f : B ⊗[A] U →+* K ⊗[A] U)
    (hf : ∀ b u, f (b ⊗ₜ[A] u) = algebraMap B K b ⊗ₜ[A] u)
    (p : B ⊗[A] U) (hp : p ≠ 0) : IsLeftRegular (f p) := by
  let g := (Algebra.TensorProduct.cancelBaseChange A B B K U).symm
  let e := g.trans (Algebra.TensorProduct.comm B K (B ⊗[A] U))
  have he : ∀ t : B ⊗[A] U, e (f t) = t ⊗ₜ[B] (1 : K) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.add_tmul]
    | tmul b u =>
      rw [hf]
      change (1 ⊗ₜ[A] u) ⊗ₜ[B] algebraMap B K b = _
      rw [Algebra.algebraMap_eq_smul_one b, TensorProduct.tmul_smul]
      simp [TensorProduct.smul_tmul']
  apply regular_back e.toRingHom e.injective
  change IsLeftRegular (e (f p))
  rw [he]
  exact Fiber.regular_left hp

private theorem regular_field [Algebra A K] [Algebra A U] [IsDomain A]
    (r : σ → K) (hr : AlgebraicIndependent A r)
    (p : MvPolynomial σ U) (hp : p ≠ 0) :
    IsLeftRegular (eval₂Hom (includeRight : U →ₐ[A] K ⊗[A] U).toRingHom
      (fun i => r i ⊗ₜ[A] (1 : U)) p) := by
  let B := MvPolynomial σ A
  let φ : B →ₐ[A] K := aeval r
  let := φ.toRingHom.toAlgebra
  have ht : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  have hf : Module.Flat B K := Fiber.flat_field B K
    (algebraicIndependent_iff_injective_aeval.mp hr)
  let e : B ⊗[A] U ≃+* MvPolynomial σ U :=
    (Algebra.TensorProduct.comm A B U).toRingEquiv.trans (algebraTensorAlgEquiv A U).toRingEquiv
  have hdom : IsDomain (B ⊗[A] U) := e.injective.isDomain e
  let f := (Algebra.TensorProduct.map φ (AlgHom.id A U)).toRingHom
  have hft (b : B) (u : U) : f (b ⊗ₜ[A] u) = algebraMap B K b ⊗ₜ[A] u := rfl
  have eq : eval₂Hom (includeRight : U →ₐ[A] K ⊗[A] U).toRingHom
      (fun i => r i ⊗ₜ[A] (1 : U)) = f.comp e.symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro u
      have hc : e ((1 : B) ⊗ₜ[A] u) = C u := by
        change algebraTensorAlgEquiv A U (u ⊗ₜ[A] (1 : MvPolynomial σ A)) = _
        rw [algebraTensorAlgEquiv_tmul, map_one, Algebra.smul_def, mul_one]
        rfl
      rw [eval₂Hom_C, RingHom.comp_apply]
      change _ = f (e.symm (C u))
      rw [← hc, RingEquiv.symm_apply_apply, hft, map_one]
      rfl
    · intro i
      have hx : e ((X i : B) ⊗ₜ[A] (1 : U)) = X i := by
        change algebraTensorAlgEquiv A U (1 ⊗ₜ[A] (X i : MvPolynomial σ A)) = _
        rw [algebraTensorAlgEquiv_tmul, map_X, one_smul]
      rw [eval₂Hom_X', RingHom.comp_apply]
      change _ = f (e.symm (X i))
      rw [← hx, RingEquiv.symm_apply_apply, hft]
      change _ = φ (X i) ⊗ₜ[A] (1 : U)
      rw [show φ (X i) = r i from aeval_X _ _]
  rw [eq]
  exact regular_over f hft (e.symm p) ((map_ne_zero_iff e.symm e.symm.injective).mpr hp)

/-- A polynomial in independent coordinates with arbitrary new scalar
coefficients is regular in the tensor product, even if the product splits. -/
theorem regular_polynomial [Algebra A R] [Algebra A U] [IsDomain A] [IsDomain R]
    [Module.Flat A U] (r : σ → R) (hr : AlgebraicIndependent A r)
    (p : MvPolynomial σ U) (hp : p ≠ 0) :
    IsLeftRegular (eval₂Hom (includeRight : U →ₐ[A] R ⊗[A] U).toRingHom
      (fun i => r i ⊗ₜ[A] (1 : U)) p) := by
  let F := FractionRing R
  let j : R →ₐ[A] F := IsScalarTower.toAlgHom A R F
  have hj : Function.Injective j := IsFractionRing.injective R F
  let f : R ⊗[A] U →ₐ[A] F ⊗[A] U := Algebra.TensorProduct.map j (AlgHom.id A U)
  have hi : Function.Injective f := by
    have he : ⇑f = ⇑(j.toLinearMap.rTensor U) := by
      funext z
      induction z using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    rw [he]
    exact Module.Flat.rTensor_preserves_injective_linearMap _ hj
  apply regular_back f.toRingHom hi
  rw [map_eval₂Hom]
  have eq : f.toRingHom.comp includeRight.toRingHom =
      (includeRight : U →ₐ[A] F ⊗[A] U).toRingHom := by
    apply RingHom.ext
    intro u
    change f (1 ⊗ₜ[A] u) = 1 ⊗ₜ[A] u
    change j 1 ⊗ₜ[A] u = _
    rw [map_one]
  rw [eq]
  exact regular_field (j ∘ r) (hr.map' hj) p hp

end Kolchin.Block
