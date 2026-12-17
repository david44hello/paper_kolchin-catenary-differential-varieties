-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.DifferentialPrimes
public import Mathlib.Topology.NoetherianSpace

/-! Compatible irreducible components of a well-ordered increasing family. -/

@[expose] public section
namespace Kolchin.Block
open TopologicalSpace Set

variable {X : Type*} [TopologicalSpace X]

/-- A component equipped with a relatively open set avoiding the other components. -/
def Piece (T Y : Set X) : Prop :=
  IsClosed Y ∧ IsIrreducible Y ∧ Y ⊆ T ∧
    ∃ O : Set X, IsOpen O ∧ (O ∩ T).Nonempty ∧ O ∩ T ⊆ Y

theorem piece_through [NoetherianSpace X] {T W : Set X} (hc : IsClosed T)
    (hw : IsIrreducible W) (hwt : W ⊆ T) :
    ∃ Y, Piece T Y ∧ W ⊆ Y := by
  classical
  obtain ⟨C, hf, hcl, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  have hne : {Y ∈ C | W ⊆ Y}.Nonempty := by
    obtain ⟨Y,hy,hwy⟩ := isIrreducible_iff_sUnion_isClosed.mp hw hf.toFinset
      (fun z hz => hcl z (hf.mem_toFinset.mp hz)) (by rw [hf.coe_toFinset, ← he]; exact hwt)
    exact ⟨Y,hf.mem_toFinset.mp hy,hwy⟩
  obtain ⟨Y, hY⟩ := (hf.sep (fun Y => W ⊆ Y)).exists_maximal hne
  obtain ⟨hy,hwy⟩ := hY.1
  have hyt : Y ⊆ T := he.symm ▸ subset_sUnion_of_mem hy
  let D := C \ {Y}
  have hd : D.Finite := hf.sdiff
  have hdc (Z) (hz : Z ∈ D) : IsClosed Z := hcl _ hz.1
  have hn : ¬ Y ⊆ ⋃₀ D := by
    intro h
    obtain ⟨Z,hz,hyz⟩ := isIrreducible_iff_sUnion_isClosed.mp (hir Y hy) hd.toFinset
      (fun z hz => hdc z (hd.mem_toFinset.mp hz)) (by rw [hd.coe_toFinset]; exact h)
    have hm := hd.mem_toFinset.mp hz
    exact hm.2 (Set.Subset.antisymm (hY.le_of_ge ⟨hm.1,hwy.trans hyz⟩ hyz) hyz)
  obtain ⟨x,hxy,hx⟩ := Set.not_subset.mp hn
  refine ⟨Y, ⟨hcl _ hy, hir _ hy, hyt, (⋃₀ D)ᶜ, (hd.isClosed_sUnion hdc).isOpen_compl,
    ⟨x,hx,hyt hxy⟩, ?_⟩, hwy⟩
  rintro z ⟨hzd,hzt⟩
  obtain ⟨Z,hz,hz'⟩ := mem_sUnion.mp (he ▸ hzt)
  by_cases h : Z = Y
  · exact h ▸ hz'
  exact False.elim (hzd (mem_sUnion.mpr ⟨Z,⟨hz,h⟩,hz'⟩))

private theorem chain_irreducible {ι : Type*} [LinearOrder ι] (Y : ι → Set X)
    (hmono : Monotone Y) (W : Set X) (hw : IsIrreducible W)
    (hy : ∀ i, IsIrreducible (Y i) ∧ W ⊆ Y i) :
    IsIrreducible (W ∪ ⋃ i, Y i) := by
  refine ⟨hw.1.mono subset_union_left, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro A B ha hb hcover
  have hcase (i) : Y i ⊆ A ∨ Y i ⊆ B :=
    isPreirreducible_iff_isClosed_union_isClosed.mp (hy i).1.2 A B ha hb
      (((subset_iUnion Y i).trans subset_union_right).trans hcover)
  have hwcase := isPreirreducible_iff_isClosed_union_isClosed.mp hw.2 A B ha hb
    (subset_union_left.trans hcover)
  simp only [union_subset_iff, iUnion_subset_iff]
  by_cases h : ∀ i, Y i ⊆ A
  · rcases hwcase with hwA | hwB
    · exact Or.inl ⟨hwA,h⟩
    by_cases hi : Nonempty ι
    · exact Or.inl ⟨(hy hi.some).2.trans (h hi.some), h⟩
    exact Or.inr ⟨hwB,fun i => False.elim (hi ⟨i⟩)⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hib := (hcase i).resolve_left hi
  refine Or.inr ⟨(hy i).2.trans hib, fun j => ?_⟩
  rcases le_total j i with hji | hij
  · exact (hmono hji).trans hib
  exact (hcase j).resolve_left (fun hj => hi ((hmono hij).trans hj))

/-- At a limit stage choose a component through the entire union constructed so far. -/
theorem choose_pieces [NoetherianSpace X] {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (T : ι → Set X) (hc : ∀ i, IsClosed (T i)) (hmono : Monotone T)
    {W : Set X} (hw : IsIrreducible W) (hwt : ∀ i, W ⊆ T i) :
    ∃ Y : ι → Set X, Monotone Y ∧ ∀ i, Piece (T i) (Y i) ∧ W ⊆ Y i := by
  let good (i : ι) (Y : (Set X)ᵒᵈ) := Piece (T i) (OrderDual.ofDual Y) ∧ W ⊆ OrderDual.ofDual Y
  suffices h : ∃ Y : ι → (Set X)ᵒᵈ, (∀ i, good i (Y i)) ∧ Antitone Y by
    obtain ⟨Y,hgood,hanti⟩ := h
    exact ⟨fun i => OrderDual.ofDual (Y i), fun _ _ hij => hanti hij, hgood⟩
  apply Kolchin.descending_selection (OrderDual.toDual W) good
  intro i prev hprev hanti
  let Y := fun j : Iio i => OrderDual.ofDual (prev j)
  have hm : Monotone Y := fun _ _ h => hanti h
  have hir := chain_irreducible Y hm W hw (fun j => ⟨(hprev j).1.2.1, (hprev j).2⟩)
  have hsub : W ∪ (⋃ j, Y j) ⊆ T i :=
    union_subset (hwt i) (iUnion_subset fun j => (hprev j).1.2.2.1.trans (hmono j.property.le))
  obtain ⟨Z,hz,hz'⟩ := piece_through (hc i) hir hsub
  exact ⟨OrderDual.toDual Z, ⟨hz, subset_union_left.trans hz'⟩,
    fun j => (subset_iUnion Y j).trans (subset_union_right.trans hz')⟩

end Kolchin.Block
