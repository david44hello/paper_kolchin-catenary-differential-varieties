-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.Witness
public import Kolchin.Proofs.Slice

/-! A minimal nonclosed trace has differential dimension zero. -/

public section
namespace Kolchin
open Fiber TopologicalSpace
universe u
variable {m n : ℕ} {U : Type u} [Field U] [CharZero U] [CommDiffRing m U]

/-- If the smaller variety has an independent coordinate, cut by one free
value of that coordinate. The two open conditions on the two varieties are
defined over one countable field. An additional equation testing closedness
of the trace on the fiber can have arbitrary coefficients. -/
theorem minimal_trace_zero (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U)
    (hN : NoetherianSpace (KolchinSpace m n U))
    {Z W S : Set (KolchinSpace m n U)} (hzc : IsClosed Z) (hzi : IsIrreducible Z)
    (hwc : IsClosed W) (hwi : IsIrreducible W) (hwz : W ⊆ Z)
    (hg : GenericallyIn S Z) (hb : GenericallyIn Sᶜ W)
    (proper : ∀ T, IsClosed T → T ⊂ Z → IsClosed (S ∩ T)) : kdim W = 0 := by
  classical
  by_contra hn
  obtain ⟨j,hj⟩ := free_coordinate (Nat.pos_of_ne_zero hn)
  have hjz : DiffIndepOn Z {j} := fun p hp he => hj p hp (fun x hx => he x (hwz hx))
  obtain ⟨E,hE⟩ := finite_equations hzc
  obtain ⟨F,hF⟩ := finite_equations hwc
  obtain ⟨O,ho,⟨y,hyo,hyz⟩,hin⟩ := hg
  obtain ⟨P,hp,⟨x,hxp,hxw⟩,hout⟩ := hb
  obtain ⟨o, hyo', ho'⟩ := principal ho y hyo
  obtain ⟨p, hxp', hp'⟩ := principal hp x hxp
  obtain ⟨K,hK,hcount,hcoef⟩ := parameters (insert o E ∪ insert p F)
  obtain ⟨c,hc⟩ := hUniv K hK hcount
  obtain ⟨b,hbw,hbj,hbp,_⟩ := slice_meets hU hwi hj hK hc F hF p ⟨x,hxw,hxp'⟩
    (fun q hq => hcoef q (Finset.mem_union_right _ hq)) 1 (Or.inl rfl)
  let T := Z ∩ {a : ks m n U | a j = c}
  have ht : IsClosed (S ∩ T) := proper T (hzc.inter (closed_slice j c))
    ⟨Set.inter_subset_left, fun h => proper_slice hjz c (h.trans Set.inter_subset_right)⟩
  have hbn : b ∈ (S ∩ T)ᶜ := fun h => hout ⟨hp' b hbp, hbw⟩ h.1
  obtain ⟨q,hbq,hq⟩ := principal ht.isOpen_compl b hbn
  obtain ⟨a,haz,haj,hao,haq⟩ := slice_meets hU hzi hjz hK hc E hE o ⟨y,hyz,hyo'⟩
    (fun r hr => hcoef r (Finset.mem_union_left _ hr)) q (Or.inr ⟨b,hwz hbw,hbj,hbq⟩)
  exact hq a haq ⟨hin ⟨ho' a hao,haz⟩, haz,haj⟩

/-- A constructible set which is not closed has a witness with both members
of differential dimension zero. -/
theorem zeroDimWitness_of_oneBlockStep (hm : 0 < m)
    (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U)
    (hN : NoetherianSpace (KolchinSpace m n U)) (hstep : OneBlockStep m n U)
    (S : Set (KolchinSpace m n U)) (hs : IsKConstructible S) (hn : ¬IsClosed S) :
    ∃ Z W : Set (KolchinSpace m n U), IsClosed Z ∧ IsIrreducible Z ∧ IsClosed W ∧
      IsIrreducible W ∧ W ⊂ Z ∧ kdim W = 0 ∧ kdim Z = 0 ∧ GenericallyIn S Z ∧
      GenericallyIn Sᶜ W := by
  obtain ⟨Z,W,hz,hzi,hw,hwi,hwz,hd,hg,hb,hmin⟩ := minimal_witness hm hN hstep S hs hn
  have he := minimal_trace_zero hU hUniv hN hz hzi hw hwi hwz.1 hg hb hmin
  exact ⟨Z,W,hz,hzi,hw,hwi,hwz,he,hd.symm.trans he,hg,hb⟩

end Kolchin
