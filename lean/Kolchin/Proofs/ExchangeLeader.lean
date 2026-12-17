-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.ExchangeClosure
public import Kolchin.Proofs.ExchangeRank

/-! A dependence modulo an independent family has a highest new variable. -/

public section
namespace Kolchin.Exchange
open Set AlgebraicIndependent

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ι σ L : Type*} [LinearOrder L] {x : ι → F} {y : σ → F}

theorem leader (hx : AlgebraicIndependent K x)
    (ord : σ → L) (ho : Function.Injective ord)
    (h : ¬ AlgebraicIndependent K (Sum.elim y x)) :
    ∃ i : σ, ∃ s : Set σ, s.Finite ∧ (∀ j ∈ s, ord j < ord i) ∧
      y i ∈ (matroid K F).closure (Set.range x ∪ y '' s) := by
  classical
  by_contra hn
  apply h
  have aux (s : Finset (σ ⊕ ι)) : AlgebraicIndepOn K (Sum.elim y x) (s : Set (σ ⊕ ι)) := by
    induction s using Finset.strongInductionOn
    rename_i s ih
    ·
      let t := s.preimage (Sum.inl : σ → σ ⊕ ι) Sum.inl_injective.injOn
      by_cases ht : t.Nonempty
      · obtain ⟨i,hi,hmax⟩ := t.exists_max_image ord ht
        have hmem : Sum.inl i ∈ s := Finset.mem_preimage.mp hi
        let u := s.erase (Sum.inl i)
        have hiu := ih u (Finset.erase_ssubset hmem)
        have he : (s : Set (σ ⊕ ι)) = insert (Sum.inl i) (u : Set (σ ⊕ ι)) := by
          simp only [u, ← Finset.coe_insert, Finset.insert_erase hmem]
        rw [he]
        apply hiu.insert
        intro halg
        let A := (↑(t.erase i) : Set σ)
        have hlt : ∀ j ∈ A, ord j < ord i := by
          intro j hj
          obtain ⟨hne,hjt⟩ := Finset.mem_erase.mp hj
          exact lt_of_le_of_ne (hmax _ hjt) (fun h => hne (ho h))
        have hsub : Sum.elim y x '' (u : Set (σ ⊕ ι)) ⊆ Set.range x ∪ y '' A := by
          rintro _ ⟨(j|j), hj, rfl⟩
          · obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hj
            exact Or.inr ⟨j, Finset.mem_erase.mpr ⟨fun e => hne (congrArg _ e),
              Finset.mem_preimage.mpr hs⟩, rfl⟩
          · exact Or.inl ⟨j,rfl⟩
        exact hn ⟨i,A,Finset.finite_toSet _,hlt,
          (matroid K F).closure_mono hsub (closure_alg.mpr halg)⟩
      · have exists_pre (a : (s : Set (σ ⊕ ι))) : ∃ i : ι, Sum.inr i = a.val := by
          obtain ⟨(j|i),hm⟩ := a
          · exact False.elim (ht ⟨j,Finset.mem_preimage.mpr hm⟩)
          · exact ⟨i,rfl⟩
        choose k hk using exists_pre
        have hi : Function.Injective k := fun a b he =>
          Subtype.ext ((hk a).symm.trans ((congrArg _ he).trans (hk b)))
        have he : (fun a : (s : Set (σ ⊕ ι)) => Sum.elim y x a.val) = x ∘ k := by
          funext a
          rw [← hk a]; rfl
        change AlgebraicIndependent K (fun a : (s : Set (σ ⊕ ι)) => Sum.elim y x a.val)
        exact he.symm ▸ hx.comp k hi
  apply algebraicIndependent_of_finite_type
  intro S hS
  have he : AlgebraicIndepOn K (Sum.elim y x) S := hS.coe_toFinset ▸ aux hS.toFinset
  exact he

end Kolchin.Exchange
