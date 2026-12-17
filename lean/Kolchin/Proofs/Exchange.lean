-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.ExchangeLeader
public import Kolchin.Proofs.ExchangeBoxes

/-! Differential exchange for a finite independent coordinate tuple. -/

public section
namespace Kolchin
open Exchange AlgebraicIndependent Set CommDiffRing
universe u

private theorem uniform_box_bound {d m : ℕ} (I : Fin d → Idx m)
    (s : Fin d → Set (Idx m)) (hs : ∀ i, (s i).Finite) :
    ∃ C : ℕ, ∀ i, (∀ k, I i k ≤ C) ∧ ∀ a ∈ s i, ∀ k, a k ≤ C := by
  let T := ⋃ i, insert (I i) (s i)
  have hf : T.Finite := Set.finite_iUnion fun i => (hs i).insert _
  have hf' : (⋃ a ∈ T, range a).Finite := hf.biUnion (fun a _ => finite_range a)
  obtain ⟨C, hC⟩ := hf'.bddAbove
  have bound (a : Idx m) (ha : a ∈ T) (k : Fin m) : a k ≤ C :=
    hC (Set.mem_iUnion₂.mpr ⟨a,ha,k,rfl⟩)
  exact ⟨C, fun i => ⟨bound (I i) (mem_iUnion.mpr ⟨i,mem_insert _ _⟩),
    fun a ha => bound a (mem_iUnion.mpr ⟨i,mem_insert_of_mem _ ha⟩)⟩⟩

/-- Adjoin a differentially transcendental element to all but one of
the given coordinates, keeping differential independence. -/
theorem exchange_proof {m d : ℕ} {K F : Type u} [Field K] [Field F] [CharZero K] [CharZero F]
    [CommDiffRing m K] [CommDiffRing m F] [Algebra K F]
    (hK : IsDiffExtension m K F) (hd : 0 < d) (x : Fin d → F) (g : F)
    (hx : AlgebraicIndependent K
      (fun w : Fin d × (Fin m → ℕ) => jet w.2 (x w.1)))
    (hg : AlgebraicIndependent K (fun I : Fin m → ℕ => jet I g)) :
    ∃ J : Finset (Fin d), J.card + 1 = d ∧
      AlgebraicIndependent K
        (Sum.elim (fun I : Fin m → ℕ => jet I g)
          (fun w : J × (Fin m → ℕ) => jet w.2 (x w.1.val))) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let J := fun i : Fin d => Finset.univ.erase i
  let z := fun w : Fin d × Idx m => jet w.2 (x w.1)
  let y := fun I : Idx m => jet I g
  let k := fun i (w : J i × Idx m) => (w.1.val,w.2)
  let C := fun i => range (z ∘ k i)
  have hc (i) : C i ⊆ range z := Set.range_comp_subset_range _ _
  have hi (i) : AlgebraicIndependent K (z ∘ k i) := by
    apply hx.comp
    exact fun a b h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (congrArg (fun w : Fin d × Idx m => w.2) h)
  have hm (a : F) (ha : ∀ i, a ∈ C i) : False := by
    obtain ⟨⟨j,I⟩,he⟩ := ha ⟨0,hd⟩
    obtain ⟨⟨j',I'⟩,he'⟩ := ha j.val
    have eq : (j'.val,I') = (j.val,I) := hx.injective (he'.trans he.symm)
    exact (Finset.mem_erase.mp j'.property).1 (congrArg Prod.fst eq)
  have hder (i) (l : Fin m) (a) (ha : a ∈ C i) : der (m := m) l a ∈ C i := by
    obtain ⟨⟨j,I⟩,rfl⟩ := ha
    exact ⟨(j,Function.update I l (I l + 1)),(Fiber.der_jet l I (x j.val)).symm⟩
  by_contra hn
  have bad (i) : ¬ AlgebraicIndependent K (Sum.elim y (z ∘ k i)) := by
    intro h
    exact hn ⟨J i, by simp [J,Finset.card_erase_of_mem, Nat.sub_add_cancel hd], h⟩
  choose I S hlead using fun i => leader (hi i) toLex toLex.injective (bad i)
  obtain ⟨L,hl⟩ := uniform_box_bound I S (fun i => (hlead i).1)
  obtain ⟨N,hN⟩ := large_box m d L
  let Y := y '' box m (N+L)
  have hf : Y.Finite := (box_size _ _).1.image _
  have hmat : (matroid K F).Indep (range z) := hx.to_subtype_range
  have hy : (matroid K F).Indep Y :=
    (show (matroid K F).Indep (range y) from hg.to_subtype_range).subset (Set.image_subset_range _ _)
  have bound : Y.encard ≤ ↑(Fintype.card (Fin d) * ((N+L)^m - N^m)) := by
    apply rank_bound _ _ hmat hy hf C hc hm
    intro i
    refine ⟨y '' (box m (N+L) \ ((I i + ·) '' box m N)), ?_,
      span_box hK (hder i) g (hlead i).2.1 (hlead i).2.2 (hl i).2 N⟩
    exact (encard_image_le _ _).trans_eq (complement_size N _ (hl i).1)
  unfold Y at bound
  rw [(show Function.Injective y from hg.injective).encard_image,
    ← (box_size m (N+L)).1.cast_ncard_eq, (box_size _ _).2, Fintype.card_fin] at bound
  exact hN.not_ge (by exact_mod_cast bound)

end Kolchin
