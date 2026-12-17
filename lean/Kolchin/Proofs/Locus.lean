-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.Components
public import Kolchin.Proofs.Slice

/-! The closed locus over the ground field of a point in a differential algebra.
Regular values force nonvanishing somewhere on every component of the locus. -/

public section
namespace Kolchin.Block
open Fiber TopologicalSpace MvPolynomial
universe u
variable {m n : ℕ} {U T : Type u} [Field U] [CommDiffRing m U] [CommRing T]

/-- The zero set of all equations satisfied by a ring-valued point. -/
@[expose] def locus (e : DiffPoly m n U →+* T) : Set (ks m n U) :=
  {z | ∀ p, e p = 0 → ev z p = 0}

theorem locus_closed (e : DiffPoly m n U →+* T) : IsClosed (locus e) := by
  have he : locus e = ⋂ p : RingHom.ker e, {z : ks m n U | ev z p.val = 0} := by
    ext z
    simp only [locus, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, RingHom.mem_ker]
  rw [he]
  exact isClosed_iInter fun p => isOpen_compl_iff.mp (basic_open p.val)

private theorem kernel_equations [NoetherianSpace (ks m n U)] (e : DiffPoly m n U →+* T) :
    ∃ E : Finset (DiffPoly m n U), (∀ p ∈ E, e p = 0) ∧
      ∀ z : ks m n U, (∀ p ∈ E, ev z p = 0) → z ∈ locus e := by
  classical
  let P := RingHom.ker e
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact (locus e)ᶜ).elim_finite_subcover
    (fun p : P => {z : ks m n U | ev z p.val ≠ 0}) (fun p => basic_open p.val)
    (by
      intro z hz
      change ¬ ∀ p, e p = 0 → ev z p = 0 at hz
      push Not at hz
      obtain ⟨p, hp, hn⟩ := hz
      exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hn⟩)
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact a.property
  · intro z h
    by_contra hn
    obtain ⟨a,ha,he⟩ := Set.mem_iUnion₂.mp (hs hn)
    exact he (h _ (Finset.mem_image_of_mem _ ha))

variable [CommDiffRing m T] [CharZero U]

/-- A polynomial whose value is not nilpotent can be avoided on the ground-field locus. -/
theorem locus_avoid (hU : IsDiffClosed m U) (hN : NoetherianSpace (ks m n U))
    {j : U →+* T} (hj : Preserves m j) (a : Fin n → T)
    (p : DiffPoly m n U) (hp : ¬IsNilpotent (evalJetAlong j a p)) :
    ∃ z ∈ locus (evalJetAlong j a), ev z p ≠ 0 := by
  let := (j.comp (algebraMap ℚ U)).toAlgebra
  obtain ⟨E,hE,hz⟩ := kernel_equations (evalJetAlong (m := m) j a)
  obtain ⟨L,fL,dL,q,hq,hne⟩ := field_point (m := m) _ hp
  let := (q.comp j).toAlgebra
  have hg : IsDiffExtension m U L := fun i u =>
    (hq i (j u)).trans (congrArg q (hj i u))
  have eq (r : DiffPoly m n U) :
      evalJetAlong (algebraMap U L) (q ∘ a) r = q (evalJetAlong j a r) := by
    unfold evalJetAlong
    rw [map_eval₂Hom]
    exact eval₂Hom_congr rfl (funext fun w => (map_jet hq w.2 (a w.1)).symm) rfl
  obtain ⟨x,hx,hn⟩ := hU L hg n E p
    ⟨q ∘ a, fun r hr => (eq r).trans (by rw [hE r hr, map_zero]), (eq p).trans_ne hne⟩
  exact ⟨x, hz x hx, hn⟩

/-- A point distinguishing a component from all others can also avoid any equation
whose value at the ring-valued point is a non-zero-divisor. -/
theorem piece_avoid (hU : IsDiffClosed m U) (hN : NoetherianSpace (ks m n U))
    {j : U →+* T} (hj : Preserves m j) (a : Fin n → T)
    {Y : Set (ks m n U)} (hy : Piece (locus (evalJetAlong j a)) Y)
    (p : DiffPoly m n U) (hp : IsLeftRegular (evalJetAlong j a p)) :
    ∃ z ∈ Y, ev z p ≠ 0 := by
  obtain ⟨O,ho,⟨x,hxo,hx⟩,hin⟩ := hy.2.2.2
  obtain ⟨r,hr,hr'⟩ := principal ho x hxo
  have hn : ¬IsNilpotent (evalJetAlong j a (p*r)) := by
    rintro ⟨k,hk⟩
    rw [map_mul, mul_pow, (hp.pow k).mul_left_eq_zero_iff, ← map_pow] at hk
    exact pow_ne_zero k hr ((map_pow (ev x) r k).symm.trans (hx _ hk))
  obtain ⟨z,hz,hne⟩ := locus_avoid hU hN hj a (p*r) hn
  rw [map_mul] at hne
  exact ⟨z, hin ⟨hr' z (right_ne_zero_of_mul hne),hz⟩, left_ne_zero_of_mul hne⟩

/-- Independence on a component can be tested on its own jet variables. -/
theorem piece_indep (hU : IsDiffClosed m U) (hN : NoetherianSpace (ks m n U))
    {j : U →+* T} (hj : Preserves m j) (a : Fin n → T)
    {Y : Set (ks m n U)} (hy : Piece (locus (evalJetAlong j a)) Y)
    (J : Finset (Fin n))
    (hr : ∀ p : MvPolynomial (J × (Fin m → ℕ)) U, p ≠ 0 →
      IsLeftRegular (eval₂Hom j (fun w => jet w.2 (a w.1.val)) p)) : DiffIndepOn Y J := by
  intro p hp he
  by_contra hn
  rw [supported_eq_range_rename, AlgHom.mem_range] at hp
  obtain ⟨q, rfl⟩ := hp
  let S : Set (Fin n × (Fin m → ℕ)) := {w | w.1 ∈ J}
  let f : S → J × (Fin m → ℕ) := fun w => (⟨w.val.1,w.property⟩, w.val.2)
  have hf : Function.Injective f := fun a b h => Subtype.ext
    (Prod.ext (congrArg (fun w => w.1.val) h) (congrArg (fun w : J × (Fin m → ℕ) => w.2) h))
  have hq : rename f q ≠ 0 := fun h => hn (by
    rw [show q = 0 from rename_injective f hf (h.trans (map_zero _).symm), map_zero])
  have hreg := hr _ hq
  rw [eval₂Hom_rename] at hreg
  have hreg' : IsLeftRegular (evalJetAlong j a (rename Subtype.val q)) := by
    unfold evalJetAlong
    rw [eval₂Hom_rename]
    exact hreg
  obtain ⟨z,hz,hne⟩ := piece_avoid hU hN hj a hy _ hreg'
  exact hne (he z hz)

end Kolchin.Block
