-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Circuit

/-! A rank bound for a family of spanning sets lying in a common independent set. -/

public section
namespace Kolchin.Exchange
open Set Matroid
open scoped ENat

variable {α ι : Type*} (M : Matroid α) (Y : Set α)

private def Bound (X : Set α) (r : ℕ∞) :=
  ∃ A ⊆ X, A.Finite ∧ M.eRk (A ∪ Y) ≤ A.encard + r

private theorem intersect {X Z : Set α} (h : M.Indep (X ∪ Z))
    {r s : ℕ∞} (hX : Bound M Y X r) (hZ : Bound M Y Z s) :
    Bound M Y (X ∩ Z) (r+s) := by
  obtain ⟨A,ha,hfa,hra⟩ := hX
  obtain ⟨B,hb,hfb,hrb⟩ := hZ
  have hi := h.subset (union_subset_union ha hb)
  refine ⟨A ∩ B, inter_subset_inter ha hb, hfa.inter_of_left _, ?_⟩
  apply (ENat.add_le_add_iff_right (hfa.union hfb).encard_lt_top.ne).mp
  calc
    M.eRk (A ∩ B ∪ Y) + (A ∪ B).encard ≤
        M.eRk ((A ∪ Y) ∩ (B ∪ Y)) + M.eRk ((A ∪ Y) ∪ (B ∪ Y)) := by
      rw [← hi.eRk_eq_encard]
      exact add_le_add (M.eRk_mono (by grind)) (M.eRk_mono (by grind))
    _ ≤ M.eRk (A ∪ Y) + M.eRk (B ∪ Y) := M.eRk_inter_add_eRk_union_le _ _
    _ ≤ (A.encard + r) + (B.encard + s) := add_le_add hra hrb
    _ = (A ∩ B).encard + (r+s) + (A ∪ B).encard := by
      rw [add_add_add_comm, ← encard_union_add_encard_inter]
      ac_rfl

private theorem from_span [M.Finitary] (hY : Y.Finite) {X W : Set α} (hx : X ⊆ M.E)
    (hs : Y ⊆ M.closure (X ∪ W)) {r : ℕ∞} (hr : W.encard ≤ r) :
    Bound M Y X r := by
  obtain ⟨B,hb,hbf,_,h⟩ := exists_subset_finite_closure_of_subset_closure hY hs
  let A := B ∩ X
  have ha : A ⊆ X := inter_subset_right
  have hsub : Y ⊆ M.closure (A ∪ W) := h.trans (M.closure_mono (by unfold A; grind))
  refine ⟨A,ha,hbf.subset inter_subset_left, ?_⟩
  calc
    M.eRk (A ∪ Y) ≤ M.eRk (M.closure (A ∪ W)) := M.eRk_mono (union_subset
      ((M.subset_closure A (ha.trans hx)).trans (M.closure_mono subset_union_left)) hsub)
    _ = M.eRk (A ∪ W) := M.eRk_closure_eq _
    _ ≤ (A ∪ W).encard := M.eRk_le_encard _
    _ ≤ A.encard + r := (encard_union_le A W).trans (add_le_add le_rfl hr)

/-- Each member of a family with empty intersection spans the same finite
independent set after adding at most r elements. Its size is at most r times
the number of members, provided their union is independent. -/
theorem rank_bound [M.Finitary] [Fintype ι] [Nonempty ι]
    {X : Set α} (hx : M.Indep X) (hy : M.Indep Y) (hfin : Y.Finite)
    (C : ι → Set α) (hc : ∀ i, C i ⊆ X) (hem : ∀ a, (∀ i, a ∈ C i) → False)
    (r : ℕ) (hspan : ∀ i, ∃ W : Set α, W.encard ≤ r ∧ Y ⊆ M.closure (C i ∪ W)) :
    Y.encard ≤ ↑(Fintype.card ι * r) := by
  classical
  have each (i : ι) : Bound M Y (C i) r := by
    obtain ⟨W,hw,hs⟩ := hspan i
    exact from_span M Y hfin ((hc i).trans hx.subset_ground) hs hw
  let Z (s : Finset ι) := {a ∈ X | ∀ i ∈ s, a ∈ C i}
  have aux (s : Finset ι) (hs : s.Nonempty) : Bound M Y (Z s) ↑(s.card * r) := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert i s hi ih =>
      by_cases hn : s.Nonempty
      · have he : Z (insert i s) = Z s ∩ C i := by
          ext a
          simp only [Z, Set.mem_ofPred_eq, Finset.forall_mem_insert, Set.mem_inter_iff]
          exact ⟨fun h => ⟨⟨h.1,h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
        rw [he, Finset.card_insert_of_notMem hi, add_mul, one_mul, Nat.cast_add]
        exact intersect M Y (hx.subset (union_subset (fun _ h => h.1) (hc i))) (ih hn) (each i)
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      have he : Z {i} = C i := by ext a; simp [Z]; exact fun h => hc i h
      simpa [he] using each i
  have hz : Z Finset.univ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun a ha => hem a fun i => ha.2 i (Finset.mem_univ i))
  obtain ⟨A, ha, _, h⟩ := aux Finset.univ Finset.univ_nonempty
  rw [hz, subset_empty_iff] at ha
  simpa [ha, hy.eRk_eq_encard] using h

end Kolchin.Exchange
