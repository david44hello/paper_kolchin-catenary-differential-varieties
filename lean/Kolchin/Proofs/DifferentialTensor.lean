-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.DifferentialField
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.TensorProduct.Basic

/-! Differential base change along a common ring of parameters. -/

public section
namespace Kolchin.Fiber
open scoped TensorProduct
open Algebra.TensorProduct CommDiffRing
variable {B R S : Type*} [CommRing B] [CommRing R] [CommRing S] [Algebra B R] [Algebra B S]

/-- The universal property in terms of ring maps agreeing on the parameters. -/
theorem glue {C : Type*} [CommRing C] (f : R →+* C) (g : S →+* C)
    (h : ∀ b : B, f (algebraMap B R b) = g (algebraMap B S b)) :
    ∃ q : R ⊗[B] S →+* C, ∀ r s, q (r ⊗ₜ[B] s) = f r * g s := by
  let := (f.comp (algebraMap B R)).toAlgebra
  let F : R →ₐ[B] C := { f with commutes' := fun _ => rfl }
  let G : S →ₐ[B] C := { g with commutes' := fun b => (h b).symm }
  refine ⟨(Algebra.TensorProduct.lift F G (fun _ _ => Commute.all _ _)).toRingHom, ?_⟩
  exact fun r s => Algebra.TensorProduct.lift_tmul _ _ _ r s

private theorem extend_tensor (d : Derivation ℤ R R) (e : Derivation ℤ S S)
    (h : ∀ b : B, d (algebraMap B R b) ⊗ₜ[B] (1 : S) = (1 : R) ⊗ₜ[B] e (algebraMap B S b)) :
    ∃ D : Derivation ℤ (R ⊗[B] S) (R ⊗[B] S),
      ∀ a b, D (a ⊗ₜ[B] b) = d a ⊗ₜ[B] b + a ⊗ₜ[B] e b := by
  let i : R →+* R ⊗[B] S := includeLeftRingHom
  let j : S →+* R ⊗[B] S := includeRight.toRingHom
  have hi (a : R) : i a = a ⊗ₜ[B] 1 := rfl
  have hj (b : S) : j b = 1 ⊗ₜ[B] b := rfl
  obtain ⟨q, hq⟩ := glue (B := B) (tangent i d) (tangent j e) (by
    intro b
    apply TrivSqZeroExt.ext
    · exact DFunLike.congr_fun (includeLeftRingHom_comp_algebraMap (R := B) (A := R) (B := S)) b
    · exact h b)
  have hfst (x : R ⊗[B] S) : (q x).fst = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, TrivSqZeroExt.fst_add, hx, hy]
    | tmul a b => simp only [hq, TrivSqZeroExt.fst_mul, tangent_fst, hi, hj, tmul_mul_tmul,
        one_mul, mul_one]
  refine ⟨sectionDer q hfst, fun a b => ?_⟩
  change (q (a ⊗ₜ[B] b)).snd = _
  rw [hq, TrivSqZeroExt.snd_mul, tangent_fst, tangent_fst,
    tangent_snd, tangent_snd]
  change i a * j (e b) + i (d a) * j b = _
  simp only [hi, hj, tmul_mul_tmul, one_mul, mul_one, add_comm]

/-- Commuting derivations extend to the tensor product if they agree on the base. -/
theorem tensor_derivations (m : ℕ) [CommDiffRing m R] [CommDiffRing m S]
    (h : ∀ i (b : B), der (m := m) i (algebraMap B R b) ⊗ₜ[B] (1 : S) =
      (1 : R) ⊗ₜ[B] der (m := m) i (algebraMap B S b)) :
    ∃ _ : CommDiffRing m (R ⊗[B] S),
      Preserves m (includeLeftRingHom : R →+* R ⊗[B] S) ∧
      Preserves m (includeRight.toRingHom : S →+* R ⊗[B] S) := by
  choose D hD using fun i => extend_tensor (der (m := m) i) (der (m := m) i) (h i)
  have hc (i j : Fin m) (x : R ⊗[B] S) : D i (D j x) = D j (D i x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [hD, map_add]
      rw [der_comm i j a, der_comm i j b]
      ac_rfl
  refine ⟨⟨D, hc⟩, ?_, ?_⟩
  · intro i x
    change D i (x ⊗ₜ[B] (1 : S)) = der (m := m) i x ⊗ₜ[B] 1
    simp [hD]
  · intro i x
    change D i ((1 : R) ⊗ₜ[B] x) = 1 ⊗ₜ[B] der (m := m) i x
    simp [hD]

/-- Flat base change preserves regularity of a nonzero element of a domain. -/
theorem regular_left [IsDomain R] [Module.Flat B S] {x : R} (hx : x ≠ 0) :
    Function.Injective (fun z : R ⊗[B] S => (x ⊗ₜ[B] (1 : S)) * z) := by
  let f := LinearMap.mulLeft B x
  have h : Function.Injective f := fun _ _ hh => mul_left_cancel₀ hx hh
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := S) f h
  have he : ∀ z, f.rTensor S z = (x ⊗ₜ[B] (1 : S)) * z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, ha, hb, mul_add]
    | tmul a b => simp [f, tmul_mul_tmul]
  exact (funext he : ⇑(f.rTensor S) = _).symm ▸ hi

theorem flat_field (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    (h : Function.Injective (algebraMap A K)) : Module.Flat A K := by
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr h
  let := FractionRing.liftAlgebra A K
  have := FractionRing.isScalarTower_liftAlgebra A K
  have := IsLocalization.flat (FractionRing A) (nonZeroDivisors A)
  exact Module.Flat.trans A (FractionRing A) K

end Kolchin.Fiber
