-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.ZeroDimension

/-! From equal-dimensional specializations to the affine closedness test and
the zero-dimensional witness meeting both sides of a proper closed subset. -/

public section
namespace Kolchin
universe u

private theorem generic_subset {X : Type*} [TopologicalSpace X] {Z S T : Set X}
    (hz : IsIrreducible Z) (hg : GenericallyIn S Z) (ht : IsClosed T)
    (hsub : S ∩ Z ⊆ T) : Z ⊆ T := by
  obtain ⟨O, ho, ⟨x, hx, hxz⟩, hin⟩ := hg
  apply Set.Subset.trans (subset_closure_inter_of_isPreirreducible_of_isOpen
    hz.2 ho ⟨x, hxz, hx⟩)
  exact closure_minimal (fun _ hy => hsub ⟨hin ⟨hy.2, hy.1⟩, hy.1⟩) ht

/-- Both applications use the same irreducible zero-dimensional witness.
The open piece is retained so its containment in a closed ambient set passes
to the entire witness. -/
private theorem trace_witness {m n : ℕ} {U : Type u} [Field U] [CharZero U] [CommDiffRing m U]
    (hm : 0 < m) (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U)
    (hN : TopologicalSpace.NoetherianSpace (KolchinSpace m n U)) (hstep : OneBlockStep m n U)
    (S : Set (KolchinSpace m n U)) (hS : IsKConstructible S) (hn : ¬ IsClosed S) :
    ∃ Z : Set (KolchinSpace m n U), IsClosed Z ∧ IsIrreducible Z ∧ kdim Z = 0 ∧
      GenericallyIn S Z ∧ ∃ x ∈ Z, x ∉ S := by
  obtain ⟨Z, Z', hc, hi, _, _, hz, _, hzero, hg, _, _, ⟨x, ho, hx⟩, hout⟩ :=
    zeroDimWitness_of_oneBlockStep hm hU hUniv hN hstep S hS hn
  exact ⟨Z, hc, hi, hzero, hg, x, hz.1 hx, hout ⟨ho, hx⟩⟩

/-- Closedness detected by irreducible traces of dimension zero. -/
theorem thmB_proof {m : ℕ} {U : Type u} [Field U] [CharZero U] [CommDiffRing m U]
    (hm : 0 < m) (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U) {n : ℕ}
    (hN : TopologicalSpace.NoetherianSpace (KolchinSpace m n U)) (hstep : OneBlockStep m n U)
    (S : Set (KolchinSpace m n U)) (hS : IsKConstructible S) :
    IsClosed S ↔ ∀ Z : Set (KolchinSpace m n U), IsClosed Z → IsIrreducible Z → kdim Z = 0 →
      IsClosed (S ∩ Z) := by
  refine ⟨fun hc _ hz _ _ => hc.inter hz, ?_⟩
  intro htest
  by_contra hn
  obtain ⟨Z, hc, hi, hd, hg, x, hx, hbad⟩ := trace_witness hm hU hUniv hN hstep S hS hn
  have hsub := generic_subset hi hg (htest Z hc hi hd) Set.Subset.rfl
  exact hbad (hsub hx).1

/-- The generic piece in the complement is dense in the witness. Hence this
witness lies in the original variety and its exceptional point belongs to the closed subset. -/
theorem fls_conj_5_2_proof {m : ℕ} {U : Type u} [Field U] [CharZero U] [CommDiffRing m U]
    (hm : 0 < m) (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U) {n : ℕ}
    (hN : TopologicalSpace.NoetherianSpace (KolchinSpace m n U)) (hstep : OneBlockStep m n U)
    (V W : Set (KolchinSpace m n U)) (hVc : IsClosed V) (hVi : IsIrreducible V)
    (hVd : 0 < kdim V) (hWc : IsClosed W) (hWne : W.Nonempty) (hWV : W ⊆ V) (hWd : kdim W = 0) :
    ∃ Z : Set (KolchinSpace m n U), IsClosed Z ∧ IsIrreducible Z ∧ Z ⊆ V ∧ Z ≠ V ∧ kdim Z = 0 ∧
      (Z ∩ W).Nonempty ∧ (Z \ W).Nonempty := by
  have hne : W ≠ V := fun e => hVd.ne (hWd.symm.trans (congrArg kdim e))
  obtain ⟨y, hyv, hyw⟩ := Set.exists_of_ssubset (show W ⊂ V from
    ⟨hWV, fun h => hne (Set.Subset.antisymm hWV h)⟩)
  have hopen : GenericallyIn (V \ W) V :=
    ⟨Wᶜ, hWc.isOpen_compl, ⟨y, hyw, hyv⟩, fun _ ha => ⟨ha.2, ha.1⟩⟩
  have hn : ¬ IsClosed (V \ W) := by
    intro hc
    have hsub := generic_subset hVi hopen hc Set.inter_subset_left
    obtain ⟨w, hw⟩ := hWne
    exact (hsub (hWV hw)).2 hw
  have hs : IsKConstructible (V \ W) := by
    exact ⟨[(V, W)], by simp [hVc, hWc], by simp⟩
  obtain ⟨Z, hc, hi, hd, hg, x, hx, hbad⟩ := trace_witness hm hU hUniv hN hstep _ hs hn
  have hzv := generic_subset hi hg hVc (fun _ h => h.1.1)
  have hxw : x ∈ W := by
    by_contra h
    exact hbad ⟨hzv hx, h⟩
  obtain ⟨O, _, ⟨z, ho, hz⟩, hin⟩ := hg
  exact ⟨Z, hc, hi, hzv, fun e => hVd.ne (hd.symm.trans (congrArg kdim e)), hd,
    ⟨x, hx, hxw⟩, ⟨z, hz, (hin ⟨ho, hz⟩).2⟩⟩

end Kolchin
