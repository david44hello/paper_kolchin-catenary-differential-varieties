-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.TailBase

/-! Loci of the tail specializations. -/

@[expose] public section
noncomputable section
namespace Kolchin.Block
open Fiber MvPolynomial TopologicalSpace
universe u
variable {m n : ℕ} {U R : Type u} [Field U] [CommDiffRing m U]
  [CommRing R] [CommDiffRing m R] [Algebra U R]
  {K : Subfield U} {S S' : Set (Indices m)} {g : R} {c : U}

/-- The jet family of a tuple, restricted to a subtuple. -/
def subjets (x : Fin n → R) (J : Finset (Fin n)) (w : J × Indices m) : R := jet w.2 (x w.1.val)

def Over (K : Subfield U) (p : DiffPoly m n U) : Prop :=
  ∃ q : DiffPoly m n K, MvPolynomial.map K.subtype q = p

namespace Tail
variable (τ : Tail K S g c) (x : Fin n → R)

def evalAt : DiffPoly m n U →+* τ.T := evalJetAlong τ.right (τ.left ∘ x)

def family : Set (ks m n U) := locus (τ.evalAt x)

theorem closed : IsClosed (τ.family x) := locus_closed _

theorem eval_formula (p : DiffPoly m n U) :
    τ.evalAt x p = eval₂Hom τ.right (fun w => τ.left (jet w.2 (x w.1))) p := by
  unfold evalAt evalJetAlong
  exact eval₂Hom_congr rfl (funext fun w => (map_jet τ.dl w.2 (x w.1)).symm) rfl

theorem eval_over {p : DiffPoly m n U} (hp : Over K p) :
    τ.evalAt x p = τ.left (evalJetAlong (algebraMap U R) x p) := by
  obtain ⟨q,rfl⟩ := hp
  have eq : (τ.evalAt x).comp (MvPolynomial.map K.subtype) =
      (τ.left.comp (evalJetAlong (m := m) (algebraMap U R) x)).comp (MvPolynomial.map K.subtype) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, map_C, eval_formula,
        eval₂Hom_C]
      unfold evalJetAlong
      rw [eval₂Hom_C]
      exact (τ.coef a).symm
    · intro w
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, map_X, eval_formula,
        eval₂Hom_X']
      unfold evalJetAlong
      rw [eval₂Hom_X']
  exact DFunLike.congr_fun eq q

theorem nested (υ : Tail K S' g c) (h : S' ⊆ S) : τ.family x ⊆ υ.family x := by
  obtain ⟨q,hq,hq'⟩ := υ.factor τ.left τ.right τ.coef (fun I hi => τ.tie I (h hi))
  have he (p : DiffPoly m n U) : q (υ.evalAt x p) = τ.evalAt x p := by
    rw [eval_formula, eval_formula, map_eval₂Hom, hq']
    exact eval₂Hom_congr rfl (funext fun w => DFunLike.congr_fun hq _) rfl
  intro z hz p hp
  exact hz p ((he p).symm.trans (by rw [hp, map_zero]))

theorem includes (w : ks m n U)
    (hf : ∃ f : R →ₐ[U] U,
      (∀ j (I : Indices m), f (jet I (x j)) = jet I (w j)) ∧
      ∀ I : Indices m, f (jet I g) = jet I c) : w ∈ τ.family x := by
  obtain ⟨f,hf,hg⟩ := hf
  obtain ⟨q,hq,hq'⟩ := τ.factor f.toRingHom (RingHom.id U) (fun a => f.commutes a)
    (fun I _ => hg I)
  intro p hp
  have he := congrArg q hp
  rw [eval_formula, map_eval₂Hom, hq', map_zero] at he
  have hvars : (fun w : Fin n × Indices m => q (τ.left (jet w.2 (x w.1)))) =
      (fun a => jet a.2 (w a.1)) :=
    funext fun a => (DFunLike.congr_fun hq _).trans (hf a.1 a.2)
  rw [hvars] at he
  exact he

theorem within {V : Set (ks m n U)} (E : Finset (DiffPoly m n U))
    (hE : ∀ z : ks m n U, z ∈ V ↔ ∀ p ∈ E, ev z p = 0)
    (hk : ∀ p ∈ E, Over K p)
    (hv : ∀ p : DiffPoly m n U, (∀ y ∈ V, ev y p = 0) →
      evalJetAlong (algebraMap U R) x p = 0) : τ.family x ⊆ V := by
  intro z hz
  apply (hE z).mpr
  intro p hp
  apply hz p
  rw [eval_over τ x (hk _ hp), hv p (fun y hy => (hE y).mp hy p hp), map_zero]

variable [CharZero U]

/-- Every component retains all the independent coordinates except the free parameter. -/
theorem dimension_bound (hU : IsDiffClosed m U) (hN : NoetherianSpace (ks m n U))
    {J : Finset (Fin n)} (hind : AlgebraicIndependent U
      (Sum.elim (fun I : Indices m => jet I g) (subjets (m := m) x J)))
    {Y : Set (ks m n U)} (hy : Piece (τ.family x) Y) : J.card ≤ kdim Y := by
  have hfree : AlgebraicIndependent U (Sum.elim (subjets (m := m) x J) (jets S g)) := by
    let k : (J × Indices m) ⊕ S → Indices m ⊕ (J × Indices m) :=
      Sum.elim Sum.inr (fun I => Sum.inl I.val)
    have hinj : Function.Injective k := by
      rintro (a|a) (b|b) h <;> simp [k] at h ⊢
      · exact h
      · exact Subtype.ext h
    have h := hind.comp k hinj
    have eq : Sum.elim (fun I : Indices m => jet I g) (subjets (m := m) x J) ∘ k =
        Sum.elim (subjets (m := m) x J) (jets S g) := by funext w; cases w <;> rfl
    exact eq ▸ h
  have hi : DiffIndepOn Y J := by
    apply piece_indep hU hN τ.dr (τ.left ∘ x) hy J
    intro p hp
    have he : (fun w : J × Indices m => jet w.2 ((τ.left ∘ x) w.1.val)) =
        τ.left ∘ subjets (m := m) x J := funext fun w => (map_jet τ.dl _ _).symm
    rw [he]
    exact τ.free _ hfree p hp
  apply le_csSup _ (show J.card ∈ {r | ∃ L : Finset (Fin n), L.card = r ∧ DiffIndepOn Y L}
    from ⟨J,rfl,hi⟩)
  refine ⟨n, ?_⟩
  rintro _ ⟨L,rfl,_⟩
  simpa using L.card_le_univ

omit [CharZero U] in
/-- A jet absent from the tail is still an independent scalar indeterminate. -/
private theorem omitted_regular {I : Indices m} (hI : I ∉ S)
    (hg : AlgebraicIndependent U (fun I : Indices m => jet I g)) :
    IsLeftRegular (τ.left (jet I g) - τ.right (jet I c)) := by
  let r := fun _ : Unit => jet I g
  let k : Unit ⊕ S → Indices m := Sum.elim (fun _ => I) Subtype.val
  have hinj : Function.Injective k := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact False.elim (hI ((show I = b.val from h).symm ▸ b.property))
    · exact False.elim (hI ((show a.val = I from h) ▸ a.property))
    · exact congrArg Sum.inr (Subtype.ext h)
  have hfree : AlgebraicIndependent U (Sum.elim r (jets S g)) := by
    have he : (fun I : Indices m => jet I g) ∘ k = Sum.elim r (jets S g) := by
      funext a; cases a <;> rfl
    exact he ▸ hg.comp k hinj
  have hn : (X () - C (jet I c) : MvPolynomial Unit U) ≠ 0 := by
    intro h
    have he := congrArg (eval₂Hom (RingHom.id U) (fun _ : Unit => jet I c + 1)) h
    simp at he
  have hr := τ.free r hfree _ hn
  rw [map_sub, eval₂Hom_X', eval₂Hom_C] at hr
  exact hr

omit [CharZero U] in
private theorem separator_value {I : Indices m} {p q : DiffPoly m n U}
    (hp : Over K p) (hq : Over K q)
    (he : evalJetAlong (algebraMap U R) x q * jet I g = evalJetAlong (algebraMap U R) x p) :
    τ.evalAt x (p - q * C (jet I c)) =
      τ.left (evalJetAlong (algebraMap U R) x q) * (τ.left (jet I g) - τ.right (jet I c)) := by
  rw [map_sub, map_mul, eval_over τ x hp, eval_over τ x hq, ← he, map_mul, mul_sub]
  rw [eval_formula, eval₂Hom_C]

/-- The cleared rational equation for one removed jet vanishes on the earlier
locus but does not vanish identically on any component of the later locus. -/
theorem separates (υ : Tail K S' g c)
    (hU : IsDiffClosed m U) (hN : NoetherianSpace (ks m n U))
    (hg : AlgebraicIndependent U (fun I : Indices m => jet I g))
    {I : Indices m} (hin : I ∈ S) (hout : I ∉ S')
    {p q : DiffPoly m n U} (hp : Over K p) (hq : Over K q)
    (hne : evalJetAlong (algebraMap U R) x q ≠ 0)
    (he : evalJetAlong (algebraMap U R) x q * jet I g = evalJetAlong (algebraMap U R) x p)
    {Y : Set (ks m n U)} (hy : Piece (υ.family x) Y) :
    ¬ Y ⊆ τ.family x := by
  let t := p - q * C (jet I c)
  have hr : IsLeftRegular (υ.evalAt x t) := by
    rw [show t = p - q * C (jet I c) from rfl, separator_value υ x hp hq he]
    exact (υ.reg _ hne).mul (υ.omitted_regular hout hg)
  have hz : τ.evalAt x t = 0 := by
    unfold t
    rw [separator_value τ x hp hq he, τ.tie I hin, sub_self, mul_zero]
  obtain ⟨z,hyz,hzt⟩ := piece_avoid hU hN υ.dr (υ.left ∘ x) hy t hr
  exact fun h => hzt (h hyz t hz)

end Tail
end Kolchin.Block
