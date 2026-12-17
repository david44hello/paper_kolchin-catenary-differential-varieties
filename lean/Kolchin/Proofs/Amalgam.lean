-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.DifferentialTensor

/-! A parameter specialization with a prescribed nonvanishing condition.
The condition may involve coefficients from the whole ambient field. -/

public section
namespace Kolchin.Fiber
universe u
open scoped TensorProduct
open Algebra.TensorProduct CommDiffRing MvPolynomial
variable {m : ℕ} {R B U : Type u} [CommRing R] [CommRing B] [Field U]
    [CommDiffRing m R] [CommDiffRing m U]

/-- A nonzero element of the coordinate domain remains regular in the tensor
product. A polynomial nonvanishing at any one specialization remains non-nilpotent
there, and remains so after multiplication by this regular element. -/
private theorem survive [IsDomain R] [Algebra B R] [Algebra B U] [Module.Flat B U]
    (ha : Function.Injective (algebraMap B R)) {σ : Type*}
    (r : σ → R) (p : MvPolynomial σ U)
    (hp : p = 1 ∨ ∃ v : R →+* U, (∀ b : B, v (algebraMap B R b) = algebraMap B U b) ∧
      eval₂Hom (RingHom.id U) (v ∘ r) p ≠ 0)
    (s : R) (hs : s ≠ 0) :
    ¬IsNilpotent ((includeLeftRingHom : R →+* R ⊗[B] U) s *
      eval₂Hom includeRight.toRingHom (includeLeftRingHom ∘ r) p) := by
  let i : R →+* R ⊗[B] U := includeLeftRingHom
  let j : U →+* R ⊗[B] U := includeRight.toRingHom
  let q := eval₂Hom j (i ∘ r) p
  rintro ⟨n, hn⟩
  change (i s * q) ^ n = 0 at hn
  rw [mul_pow, ← map_pow] at hn
  have hq : q ^ n = 0 := by
    apply regular_left (B := B) (S := U) (pow_ne_zero n hs)
    exact hn.trans (mul_zero _).symm
  rcases hp with rfl | ⟨v,hv,hne⟩
  · have inj : Function.Injective j := includeRight_injective ha
    apply one_ne_zero (α := U)
    apply inj
    simpa [q] using hq
  obtain ⟨g,hg⟩ := glue (B := B) v (RingHom.id U) hv
  have hi : g.comp i = v := RingHom.ext fun x => by
    change g (x ⊗ₜ[B] 1) = v x
    simpa using hg x 1
  have hj : g.comp j = RingHom.id U := RingHom.ext fun x => by
    change g (1 ⊗ₜ[B] x) = x
    simpa using hg 1 x
  have he : g q = eval₂Hom (RingHom.id U) (v ∘ r) p := by
    dsimp only [q]
    rw [map_eval₂Hom, hj]
    have heq : (fun t => g ((i ∘ r) t)) = v ∘ r := funext fun t => DFunLike.congr_fun hi (r t)
    rw [heq]
  exact pow_ne_zero n (he.trans_ne hne) ((map_pow g q n).symm.trans (by rw [hq, map_zero]))

/-- Amalgamate the ambient field and a differential coordinate ring over a free
parameter ring. The resulting point avoids both of the specified zero loci. -/
theorem amalgam [CharZero U] [IsDomain R] [IsDomain B] {σ : Type*}
    (a : B →+* R) (b : B →+* U) (ha : Function.Injective a) (hb : Function.Injective b)
    (hd : ∀ i : Fin m, ∀ t, ∃ t', a t' = der (m := m) i (a t) ∧ b t' = der (m := m) i (b t))
    (r : σ → R) (p : MvPolynomial σ U)
    (hp : p = 1 ∨ ∃ v : R →+* U, (∀ t, v (a t) = b t) ∧ eval₂Hom (RingHom.id U) (v ∘ r) p ≠ 0)
    (s : R) (hs : s ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : CommDiffRing m L) (f : R →+* L) (g : U →+* L),
      Preserves m f ∧ Preserves m g ∧ (∀ t, f (a t) = g (b t)) ∧
      f s ≠ 0 ∧ eval₂Hom g (f ∘ r) p ≠ 0 := by
  let := a.toAlgebra
  let := b.toAlgebra
  have := flat_field B U hb
  let i : R →+* R ⊗[B] U := includeLeftRingHom
  let j : U →+* R ⊗[B] U := includeRight.toRingHom
  have eq (t) : i (a t) = j (b t) :=
    DFunLike.congr_fun (includeLeftRingHom_comp_algebraMap (R := B) (A := R) (B := U)) t
  obtain ⟨dt,di,dj⟩ := tensor_derivations (R := R) (S := U) (B := B) m (by
    intro k t
    change i (der (m := m) k (a t)) = j (der (m := m) k (b t))
    obtain ⟨t',h₁,h₂⟩ := hd k t
    rw [← h₁, ← h₂, eq])
  let := (j.comp (algebraMap ℚ U)).toAlgebra
  obtain ⟨L, fieldL, dL, q, hq, hne⟩ := field_point (m := m) _
    (survive (R := R) (B := B) (U := U) ha r p hp s hs)
  change q (i s * eval₂Hom j (i ∘ r) p) ≠ 0 at hne
  rw [map_mul, map_eval₂Hom] at hne
  refine ⟨L, fieldL, dL, q.comp i, q.comp j, ?_, ?_, fun t => congrArg q (eq t),
    left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
  · exact fun k x => (hq k (i x)).trans (congrArg q (di k x))
  · exact fun k x => (hq k (j x)).trans (congrArg q (dj k x))

end Kolchin.Fiber
