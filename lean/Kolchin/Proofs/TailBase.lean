-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.Regular
public import Kolchin.Proofs.Locus
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! Scalar extension matching exactly a tail of the prescribed jets. -/

@[expose] public section
noncomputable section
namespace Kolchin.Block
open CommDiffRing Fiber MvPolynomial
open scoped TensorProduct

universe u
variable {m : ℕ} {U R : Type u} [Field U] [CommDiffRing m U]
  [CommRing R] [CommDiffRing m R] [Algebra U R]

/-- Separate the distinguished tail variables from the remaining variables. -/
theorem ind_over_poly {K : Type*} [Field K] [Algebra K R] {σ τ : Type*}
    (x : σ → R) (y : τ → R)
    (h : AlgebraicIndependent K (Sum.elim x y)) :
    letI := (aeval (R := K) y).toRingHom.toAlgebra
    AlgebraicIndependent (MvPolynomial τ K) x := by
  let := (aeval (R := K) y).toRingHom.toAlgebra
  have he : (aeval (R := MvPolynomial τ K) x).toRingHom.comp
      (sumRingEquiv K σ τ).toRingHom = (aeval (R := K) (Sum.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change aeval x (sumRingEquiv K σ τ (C a)) = aeval _ (C a)
      rw [sumRingEquiv_C, aeval_C, aeval_C]
      exact aeval_C _ _
    · rintro (i | j)
      · change aeval x (sumRingEquiv K σ τ (X (Sum.inl i))) = aeval _ (X _)
        rw [sumRingEquiv_X_inl, aeval_X, aeval_X]; rfl
      · change aeval x (sumRingEquiv K σ τ (X (Sum.inr j))) = aeval _ (X _)
        rw [sumRingEquiv_X_inr, aeval_C, aeval_X]
        exact aeval_X y j
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq
  obtain ⟨p, rfl⟩ := (sumRingEquiv K σ τ).surjective p
  obtain ⟨q, rfl⟩ := (sumRingEquiv K σ τ).surjective q
  apply congrArg
  apply (algebraicIndependent_iff_injective_aeval.mp h)
  exact ((DFunLike.congr_fun he p).symm.trans hpq).trans (DFunLike.congr_fun he q)

abbrev Indices (m : ℕ) := Fin m → ℕ

def Up (S : Set (Indices m)) : Prop :=
  ∀ I ∈ S, ∀ i : Fin m, Function.update I i (I i+1) ∈ S

def jets {L : Type u} [CommRing L] [CommDiffRing m L] (S : Set (Indices m))
    (x : L) (I : S) := jet I.val x

variable {K : Subfield U} {S : Set (Indices m)} {g : R} {c : U}

private theorem tail_diff (hK : IsDiffSubfield m K) (hR : IsDiffExtension m U R)
    (hS : Up S) (g : R) (c : U) (i : Fin m) (p : MvPolynomial S K) :
    ∃ q : MvPolynomial S K,
      aeval (jets S g) q = der (m := m) i (aeval (jets S g) p) ∧
      aeval (jets S c) q = der (m := m) i (aeval (jets S c) p) := by
  have hx (I : S) :
      ∃ q : MvPolynomial S K,
        aeval (jets S g) q = der (m := m) i (jets S g I) ∧
        aeval (jets S c) q = der (m := m) i (jets S c I) := by
    refine ⟨X ⟨_, hS I I.property i⟩, ?_, ?_⟩
    · rw [aeval_X, jets, jets, der_jet]
    · rw [aeval_X, jets, jets, der_jet]
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C ⟨der (m := m) i a.val, hK i _ a.property⟩, ?_, ?_⟩
    · rw [aeval_C, aeval_C]
      exact (hR i a.val).symm
    · rw [aeval_C, aeval_C]; rfl
  | add a b ha hb =>
    obtain ⟨p,hp,hp'⟩ := ha
    obtain ⟨q,hq,hq'⟩ := hb
    exact ⟨p+q, by rw [map_add,hp,hq,map_add,map_add], by rw [map_add,hp',hq',map_add,map_add]⟩
  | mul_X a I ha =>
    obtain ⟨p,hp,hp'⟩ := ha
    obtain ⟨q,hq,hq'⟩ := hx I
    refine ⟨a*q + X I*p, ?_, ?_⟩
    · rw [map_add,map_mul,map_mul,hq,hp,map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    · rw [map_add,map_mul,map_mul,hq',hp',map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul]

/-- The two scalar maps in the specialization are kept separate. They agree
on the chosen coefficient field and identify the specified jets. -/
structure Tail (K : Subfield U) (S : Set (Indices m)) (g : R) (c : U) where
  T : Type u
  [ring : CommRing T]
  [diff : CommDiffRing m T]
  left : R →+* T
  right : U →+* T
  dl : Preserves m left
  dr : Preserves m right
  coef : ∀ a : K, left (algebraMap U R a) = right a
  tie : ∀ I ∈ S, left (jet I g) = right (jet I c)
  factor : ∀ {C : Type u} [CommRing C] (f : R →+* C) (h : U →+* C),
    (∀ a : K, f (algebraMap U R a) = h a) →
    (∀ I ∈ S, f (jet I g) = h (jet I c)) →
    ∃ q : T →+* C, q.comp left = f ∧ q.comp right = h
  reg : ∀ r : R, r ≠ 0 → IsLeftRegular (left r)
  free : ∀ {σ : Type} (r : σ → R), AlgebraicIndependent U (Sum.elim r (jets S g)) →
    ∀ p : MvPolynomial σ U, p ≠ 0 → IsLeftRegular (eval₂Hom right (left ∘ r) p)

attribute [instance] Tail.ring Tail.diff

open Algebra.TensorProduct in
/-- The tensor product over the tail polynomial ring realizes these properties. -/
theorem tail_exists [IsDomain R] (hK : IsDiffSubfield m K)
    (hR : IsDiffExtension m U R) (hS : Up S) (g : R)
    (hc : AlgebraicIndependent K (fun I : Indices m => jet I c)) :
    Nonempty (Tail K S g c) := by
  let A := MvPolynomial S K
  let a : A →+* R := (aeval (jets S g)).toRingHom
  let b : A →+* U := (aeval (jets S c)).toRingHom
  let := a.toAlgebra
  let := b.toAlgebra
  have hflat : Module.Flat A U := flat_field A U
    (algebraicIndependent_iff_injective_aeval.mp (hc.comp Subtype.val Subtype.val_injective))
  let i : R →+* R ⊗[A] U := includeLeftRingHom
  let j : U →+* R ⊗[A] U := includeRight.toRingHom
  have eq (t) : i (a t) = j (b t) :=
    DFunLike.congr_fun (includeLeftRingHom_comp_algebraMap (R := A) (A := R) (B := U)) t
  obtain ⟨dT,di,dj⟩ := tensor_derivations (R := R) (S := U) (B := A) m (by
    intro k t
    change i (der (m := m) k (aeval (jets S g) t)) =
      j (der (m := m) k (aeval (jets S c) t))
    obtain ⟨t',h₁,h₂⟩ := tail_diff hK hR hS g c k t
    rw [← h₁, ← h₂]
    exact eq t')
  refine ⟨⟨R ⊗[A] U, i, j, di, dj, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    have e := eq (C x)
    change i (aeval (jets S g) (C x)) = j (aeval (jets S c) (C x)) at e
    rw [aeval_C, aeval_C] at e
    exact e
  · intro I hI
    have e := eq (X ⟨I,hI⟩)
    change i (aeval (jets S g) (X ⟨I,hI⟩)) = j (aeval (jets S c) (X ⟨I,hI⟩)) at e
    rw [aeval_X, aeval_X] at e
    exact e
  · intro C' _ f h hf hh
    have he : f.comp a = h.comp b := by
      apply MvPolynomial.ringHom_ext
      · intro x
        change f (aeval (jets S g) (C x)) = h (aeval (jets S c) (C x))
        rw [aeval_C, aeval_C]
        exact hf x
      · intro I
        change f (aeval (jets S g) (X I)) = h (aeval (jets S c) (X I))
        rw [aeval_X, aeval_X]
        exact hh _ I.property
    obtain ⟨q,hq⟩ := glue (B := A) f h (fun t => DFunLike.congr_fun he t)
    refine ⟨q, RingHom.ext fun x => ?_, RingHom.ext fun x => ?_⟩
    · change q (x ⊗ₜ[A] 1) = f x
      rw [hq, map_one, mul_one]
    · change q (1 ⊗ₜ[A] x) = h x
      rw [hq, map_one, one_mul]
  · exact fun _ hr => regular_left hr
  · intro σ r hr p hp
    have hres := AlgebraicIndependent.restrictScalars (R := K)
      (algebraMap K U).injective hr
    have hind : AlgebraicIndependent A r := ind_over_poly r (jets S g) hres
    exact regular_polynomial r hind p hp

end Kolchin.Block
