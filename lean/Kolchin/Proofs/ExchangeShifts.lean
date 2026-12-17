-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.Variation
public import Kolchin.Proofs.ExchangeClosure

/-! A single jet dependence controls all its translates. -/

public section
namespace Kolchin.Exchange
open Set AlgebraicIndependent CommDiffRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [CharZero F]
    {m : ℕ} [CommDiffRing m K] [CommDiffRing m F]

abbrev Idx (m : ℕ) := Fin m → ℕ

private def shifts (s : Set (Idx m)) (J : Idx m) : Set (Idx m) :=
  {u | ∃ i ∈ s, ∃ t ≤ J, u = i + t}

@[expose] def box (m N : ℕ) : Set (Idx m) := {u | ∀ k, u k < N}

private theorem translate (hK : IsDiffExtension m K F) {X : Set F}
    (hX : ∀ i a, a ∈ X → der (m := m) i a ∈ X) (g : F)
    {I : Idx m} {s : Set (Idx m)}
    (hi : jet I g ∈ (matroid K F).closure (X ∪ (fun i : Idx m => jet i g) '' s))
    (J : Idx m) :
    jet (I+J) g ∈ (matroid K F).closure (X ∪ (fun i : Idx m => jet i g) '' shifts s J) := by
  induction J using Deform.jet_induction with
  | hz =>
    rw [add_zero]
    have hsub : s ⊆ shifts s 0 := fun i h => ⟨i,h,0,le_rfl,(add_zero _).symm⟩
    exact (matroid K F).closure_mono (union_subset_union_right X (image_mono hsub)) hi
  | hs J i ih =>
    have eq (a : Idx m) : Function.update a i (a i + 1) = a + Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    rw [← add_assoc, ← eq (I+J), ← Fiber.der_jet]
    apply derivative_closure _ (der (m := m) i) (fun a => ⟨_, hK i a⟩) _ ih
    · refine union_subset_union_right X (image_mono ?_)
      rintro u ⟨a,ha,t,ht,he⟩
      exact ⟨a,ha,t,ht.trans (fun k => Nat.le_add_right _ _),he⟩
    · rintro a (ha | ⟨u,⟨a,ha,t,ht,rfl⟩,rfl⟩)
      · exact Or.inl (hX i a ha)
      refine Or.inr ⟨(a+t) + Pi.single i 1, ⟨a,ha,t + Pi.single i 1,
        add_le_add ht le_rfl, add_assoc _ _ _⟩, ?_⟩
      dsimp only
      rw [Fiber.der_jet, eq]

/-- In a translated box, the jets outside the translated leading cone span
all jets over the earlier coefficient field. -/
theorem span_box (hK : IsDiffExtension m K F) {X : Set F}
    (hX : ∀ i a, a ∈ X → der (m := m) i a ∈ X) (g : F)
    {I : Idx m} {s : Set (Idx m)}
    (ho : ∀ i ∈ s, toLex i < toLex I)
    (hi : jet I g ∈ (matroid K F).closure (X ∪ (fun i : Idx m => jet i g) '' s))
    {C : ℕ} (hs : ∀ i ∈ s, ∀ k, i k ≤ C) (N : ℕ) :
    (fun i : Idx m => jet i g) '' box m (N+C) ⊆ (matroid K F).closure
      (X ∪ (fun i : Idx m => jet i g) '' (box m (N+C) \ ((I + ·) '' box m N))) := by
  let y := fun i : Idx m => jet i g
  let Y := X ∪ y '' (box m (N+C) \ ((I + ·) '' box m N))
  have hab : Y ⊆ (matroid K F).closure Y := (matroid K F).subset_closure _ (by simp)
  rintro _ ⟨u,hu,rfl⟩
  change y u ∈ (matroid K F).closure Y
  have hwf : WellFounded (fun a b : Idx m => toLex a < toLex b) := InvImage.wf toLex wellFounded_lt
  induction u using hwf.induction with
  | h u ih =>
    by_cases hm : u ∈ (I + ·) '' box m N
    · obtain ⟨J,hJ,rfl⟩ := hm
      have htr := translate hK hX g hi J
      have hsub : X ∪ y '' shifts s J ⊆ (matroid K F).closure Y := by
        rintro _ (h | ⟨v,⟨i,hsi,t,ht,rfl⟩,rfl⟩)
        · exact hab (Or.inl h)
        apply ih (i+t)
        · have tle : toLex t ≤ toLex J := Pi.toLex_monotone ht
          change toLex (i+t) < toLex (I+J)
          rw [toLex_add, toLex_add]
          exact add_lt_add_of_lt_of_le (ho _ hsi) tle
        · intro k
          change i k + t k < N+C
          rw [add_comm]
          exact Nat.add_lt_add_of_lt_of_le (lt_of_le_of_lt (ht k) (hJ k)) (hs _ hsi k)
      have he := (matroid K F).closure_mono hsub htr
      rwa [Matroid.closure_closure] at he
    · exact hab (Or.inr ⟨u,⟨hu,hm⟩,rfl⟩)

end Kolchin.Exchange
