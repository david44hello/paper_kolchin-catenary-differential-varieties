-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic

/-! Finding equal-dimensional specializations directly from the chain construction. -/

public section
namespace Kolchin
open TopologicalSpace Ordinal
universe u
/-- The equal-dimension witness of the proof of Theorem B (paper §10, second and third paragraphs
of the proof): a constructible set that is not closed holds generically on some irreducible closed
`Z` and fails generically on some irreducible closed `Z' ⊂ Z` of the same dimension. -/
@[expose] def EqualDimWitness (m n : ℕ) (U : Type u) [Field U] [CommDiffRing m U] : Prop :=
  ∀ S : Set (KolchinSpace m n U), IsKConstructible S → ¬ IsClosed S →
    ∃ Z Z' : Set (KolchinSpace m n U), IsClosed Z ∧ IsIrreducible Z ∧ IsClosed Z' ∧
      IsIrreducible Z' ∧ Z' ⊂ Z ∧ kdim Z' = kdim Z ∧ GenericallyIn S Z ∧ GenericallyIn Sᶜ Z'


section Topology
variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X]

/-- An irreducible component of a closed set through a prescribed point.
Use a maximal member through the point in a finite irreducible cover. -/
private theorem component_through {T : Set X} (hc : IsClosed T) {x : X} (hx : x ∈ T) :
    ∃ W : Set X, IsClosed W ∧ IsIrreducible W ∧ x ∈ W ∧ W ⊆ T ∧
      ∀ Y, IsIrreducible Y → W ⊆ Y → Y ⊆ T → Y ⊆ W := by
  classical
  obtain ⟨C, hf, hcl, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  have hne : {W ∈ C | x ∈ W}.Nonempty := Set.mem_sUnion.mp (he ▸ hx)
  obtain ⟨W, hW⟩ := (hf.sep (fun W => x ∈ W)).exists_maximal hne
  obtain ⟨hw, hxw⟩ := hW.1
  refine ⟨W, hcl _ hw, hir _ hw, hxw, he.symm ▸ Set.subset_sUnion_of_mem hw, ?_⟩
  intro Y hY hwy hyt
  obtain ⟨Z, hz, hyz⟩ := isIrreducible_iff_sUnion_isClosed.mp hY hf.toFinset
    (fun z hz => hcl z (hf.mem_toFinset.mp hz)) (by rw [hf.coe_toFinset, ← he]; exact hyt)
  exact hyz.trans (hW.le_of_ge ⟨hf.mem_toFinset.mp hz, hyz (hwy hxw)⟩ (hwy.trans hyz))

/-- On a minimal closed set with nonclosed trace, the trace has to be dense
and the closed set cannot be a union of two proper closed subsets. -/
private theorem minimal_trace {S : Set X} (hn : ¬ IsClosed S) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ ¬ IsClosed (S ∩ Z) ∧
      ∀ T, IsClosed T → T ⊂ Z → IsClosed (S ∩ T) := by
  let bad : Set (Closeds X) := {Z | ¬IsClosed (S ∩ (Z : Set X))}
  have hne : bad.Nonempty := ⟨⟨Set.univ, isClosed_univ⟩, by
    change ¬ IsClosed (S ∩ Set.univ)
    simpa using hn⟩
  obtain ⟨A, ha, hmin⟩ := wellFounded_lt.has_min bad hne
  let Z := (A : Set X)
  have hbad : ¬ IsClosed (S ∩ Z) := ha
  have proper (T : Set X) (hc : IsClosed T) (ht : T ⊂ Z) : IsClosed (S ∩ T) := by
    by_contra h
    exact hmin ⟨T, hc⟩ h ht
  refine ⟨Z, A.isClosed, ⟨?_, ?_⟩, hbad, proper⟩
  · by_contra h
    apply hbad
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.inter_empty]
    exact isClosed_empty
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro B C hb hc hcov
    by_contra! h
    have cut (T : Set X) (hT : IsClosed T) (hmiss : ¬ Z ⊆ T) : IsClosed (S ∩ (Z ∩ T)) :=
      proper _ (A.isClosed.inter hT) ⟨Set.inter_subset_left, fun he => hmiss (he.trans Set.inter_subset_right)⟩
    have e : Z = (Z ∩ B) ∪ (Z ∩ C) := by
      rw [← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left hcov]
    apply hbad
    rw [e, Set.inter_union_distrib_left]
    exact (cut B hb h.1).union (cut C hc h.2)

end Topology

variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]

/-- A coordinate family independent on a subset remains independent on the larger set. -/
theorem kdim_mono {W V : Set (KolchinSpace m n U)} (hwv : W ⊆ V) : kdim W ≤ kdim V := by
  apply csSup_le_csSup'
  · refine ⟨n, ?_⟩
    rintro _ ⟨J, rfl, _⟩
    simpa using J.card_le_univ
  · rintro _ ⟨J, rfl, hind⟩
    exact ⟨J, rfl, fun p hp he => hind p hp fun x hx => he x (hwv hx)⟩

/-- If no locally closed piece contributes a relative open in the minimal set,
the trace is covered by finitely many of its own closed traces on proper subsets. -/
private theorem generic_trace {S Z : Set (KolchinSpace m n U)}
    (hs : IsKConstructible S) (hz : IsClosed Z) (hn : ¬ IsClosed (S ∩ Z))
    (proper : ∀ T, IsClosed T → T ⊂ Z → IsClosed (S ∩ T)) : GenericallyIn S Z := by
  obtain ⟨l, hcl, he⟩ := hs
  let active := {p ∈ {p | p ∈ l} | ¬ Z ⊆ p.2}
  have hf : active.Finite := l.finite_toSet.sep _
  have eq : S ∩ Z = ⋃ p ∈ active, S ∩ (Z ∩ p.1) := by
    ext x
    constructor
    · rintro ⟨hxs, hxz⟩
      obtain ⟨p, hp, hxp, hxq⟩ := Set.mem_iUnion₂.mp (he ▸ hxs)
      exact Set.mem_iUnion₂.mpr ⟨p, ⟨hp, fun h => hxq (h hxz)⟩, hxs, hxz, hxp⟩
    · intro hx
      obtain ⟨_, _, hsx, hzx, _⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨hsx, hzx⟩
  by_contra h
  apply hn
  rw [eq]
  apply hf.isClosed_biUnion
  rintro p ⟨hp, hmiss⟩
  apply proper _ (hz.inter (hcl p hp).1)
  refine ⟨Set.inter_subset_left, fun hall => ?_⟩
  obtain ⟨x, hxz, hx⟩ := Set.not_subset.mp hmiss
  apply h
  refine ⟨p.2ᶜ, (hcl p hp).2.isOpen_compl, ⟨x, hx, hxz⟩, ?_⟩
  intro y hy
  rw [he]
  exact Set.mem_iUnion₂.mpr ⟨p, hp, (hall hy.2).2, hy.1⟩

/-- Choose a smallest closed set with nonclosed trace. A component of its
boundary through a missing point has no intermediate irreducible closed set.
Thus the chain construction rules out a drop in differential dimension. -/
theorem minimal_witness (hm : 0 < m)
    (hN : NoetherianSpace (KolchinSpace m n U)) (hstep : OneBlockStep m n U)
    (S : Set (KolchinSpace m n U)) (hs : IsKConstructible S) (hn : ¬IsClosed S) :
    ∃ Z W : Set (KolchinSpace m n U), IsClosed Z ∧ IsIrreducible Z ∧ IsClosed W ∧
      IsIrreducible W ∧ W ⊂ Z ∧ kdim W = kdim Z ∧ GenericallyIn S Z ∧ GenericallyIn Sᶜ W ∧
      ∀ T, IsClosed T → T ⊂ Z → IsClosed (S ∩ T) := by
  obtain ⟨Z, hzc, hzi, hbad, proper⟩ := minimal_trace hn
  have generic := generic_trace hs hzc hbad proper
  obtain ⟨O, ho, ⟨y, hyo, hyz⟩, hin⟩ := generic
  have hmiss : ¬ Z ⊆ S := by
    intro e
    apply hbad
    rw [Set.inter_comm, Set.inter_eq_self_of_subset_left e]
    exact hzc
  obtain ⟨x, hxz, hxs⟩ := Set.not_subset.mp hmiss
  obtain ⟨W, hwc, hwi, hxw, hwsub, maximal⟩ :=
    component_through (hzc.sdiff ho) (x := x) ⟨hxz, fun h => hxs (hin ⟨h, hxz⟩)⟩
  have hwz : W ⊂ Z := ⟨hwsub.trans Set.sdiff_subset, fun h => (hwsub (h hyz)).2 hyo⟩
  have noMiddle (T : Set (KolchinSpace m n U)) (htc : IsClosed T) (hti : IsIrreducible T)
      (hwt : W ⊆ T) (htz : T ⊂ Z) : T ⊆ W := by
    apply maximal T hti hwt
    intro a ha
    refine ⟨htz.1 ha, ?_⟩
    intro hao
    have hdense := subset_closure_inter_of_isPreirreducible_of_isOpen hti.2 ho ⟨a, ha, hao⟩
    have hsub : T ∩ O ⊆ S ∩ T := fun _ h => ⟨hin ⟨h.2, htz.1 h.1⟩, h.1⟩
    exact hxs (closure_minimal hsub (proper T htc htz) (hdense (hwt hxw))).1
  have hdim : kdim W = kdim Z := by
    apply le_antisymm (kdim_mono hwz.1)
    by_contra! hd
    obtain ⟨Y, hi, _⟩ := hstep W Z hwc hwi hzc hzi hwz.1 hd (by
      intro T htc hti hwt htz hdim
      apply Set.Subset.antisymm htz
      by_contra hnz
      have he := Set.Subset.antisymm (noMiddle T htc hti hwt ⟨htz, hnz⟩) hwt
      exact hd.ne ((congrArg kdim he.symm).trans hdim))
    have hlong : (1 : Ordinal.{0}) < ω ^ m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [pow_succ]
      exact one_lt_omega0.trans_le (Ordinal.le_mul_right _ (pow_pos omega0_pos _))
    obtain ⟨hyc, hyi, _, hwy, hyz'⟩ := hi 1 zero_lt_one hlong
    exact hwy.2 (noMiddle _ hyc hyi hwy.1 hyz')
  refine ⟨Z, W, hzc, hzi, hwc, hwi, hwz, hdim, ⟨O, ho, ⟨y, hyo, hyz⟩, hin⟩, ?_, proper⟩
  refine ⟨(S ∩ W)ᶜ, (proper W hwc hwz).isOpen_compl, ⟨x, fun h => hxs h.1, hxw⟩, ?_⟩
  exact fun _ h hsx => h.1 ⟨hsx, h.2⟩

theorem equalDimWitness_of_oneBlockStep (hm : 0 < m)
    (hN : NoetherianSpace (KolchinSpace m n U)) (hstep : OneBlockStep m n U) :
    EqualDimWitness m n U := by
  intro S hs hn
  obtain ⟨Z,W,hz,hzi,hw,hwi,hwz,hd,hg,hb,_⟩ := minimal_witness hm hN hstep S hs hn
  exact ⟨Z,W,hz,hzi,hw,hwi,hwz,hd,hg,hb⟩

end Kolchin
