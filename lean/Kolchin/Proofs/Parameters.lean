-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.Coordinates
import Mathlib.SetTheory.Cardinal.Subfield

/-! Finite defining equations, countable parameters and the free jet ring. -/

@[expose] public section
noncomputable section
namespace Kolchin.Fiber
open CommDiffRing MvPolynomial TopologicalSpace
universe u
variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]

/-- Find a principal open inside the given open neighborhood. -/
theorem principal {O : Set (ks m n U)} (ho : IsOpen O) :
    ∀ x ∈ O, ∃ p : DiffPoly m n U, ev x p ≠ 0 ∧ ∀ y : ks m n U, ev y p ≠ 0 → y ∈ O := by
  change GenerateOpen {V | ∃ p : DiffPoly m n U, V = {x : ks m n U | ev x p ≠ 0}} O at ho
  induction ho with
  | basic V hv =>
    obtain ⟨p, rfl⟩ := hv
    exact fun _ hx => ⟨p, hx, fun _ hy => hy⟩
  | univ => exact fun x _ => ⟨1, by simp, fun _ _ => trivial⟩
  | inter A B _ _ ha hb =>
    intro x hx
    obtain ⟨p,hp,ha'⟩ := ha x hx.1
    obtain ⟨q,hq,hb'⟩ := hb x hx.2
    refine ⟨p*q, by rw [map_mul]; exact mul_ne_zero hp hq, ?_⟩
    intro y hy
    rw [map_mul] at hy
    exact ⟨ha' y (left_ne_zero_of_mul hy), hb' y (right_ne_zero_of_mul hy)⟩
  | sUnion V _ ih =>
    intro x hx
    obtain ⟨O,ho,hxo⟩ := Set.mem_sUnion.mp hx
    obtain ⟨p,hp,h⟩ := ih O ho x hxo
    exact ⟨p,hp, fun y hy => Set.mem_sUnion.mpr ⟨O,ho,h y hy⟩⟩

theorem finite_equations [NoetherianSpace (ks m n U)] {Z : Set (ks m n U)}
    (hz : IsClosed Z) :
    ∃ E : Finset (DiffPoly m n U), ∀ x : ks m n U, x ∈ Z ↔ ∀ p ∈ E, ev x p = 0 := by
  classical
  choose p hp using fun x : (Zᶜ : Set (ks m n U)) => principal hz.isOpen_compl x.val x.property
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact Zᶜ).elim_finite_subcover
    (fun x => {z : ks m n U | ev z (p x) ≠ 0}) (fun x => basic_open (p x))
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, (hp ⟨x,hx⟩).1⟩)
  refine ⟨s.image p, fun x => ⟨?_, ?_⟩⟩
  · intro hx q hq
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
    exact by_contra fun hn => (hp y).2 x hn hx
  · intro hx
    by_contra h
    obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (hs h)
    exact he (hx _ (Finset.mem_image_of_mem p hy))

theorem countable_diff_field (m : ℕ) [CommDiffRing m U] {s : Set U} (hs : s.Countable) :
    ∃ K : Subfield U, IsDiffSubfield m K ∧ (K : Set U).Countable ∧ s ⊆ K := by
  let t := ⋃ a ∈ s, Set.range fun I : Fin m → ℕ => jet I a
  have ht : t.Countable := hs.biUnion fun a _ => Set.countable_range _
  let K := Subfield.closure t
  refine ⟨K, ?_, Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max t).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr ht) le_rfl)), ?_⟩
  · intro i x hx
    induction hx using Subfield.closure_induction with
    | mem a ha =>
      obtain ⟨y,hy,I,rfl⟩ := Set.mem_iUnion₂.mp ha
      rw [der_jet]
      exact Subfield.subset_closure (Set.mem_iUnion₂.mpr ⟨y,hy,_,rfl⟩)
    | one => simp
    | add x y _ _ hx hy => rw [map_add]; exact K.add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact K.neg_mem hx
    | inv x hx ih =>
      rw [Derivation.leibniz_inv, smul_eq_mul]
      exact K.mul_mem (K.neg_mem (K.pow_mem (K.inv_mem hx) _)) ih
    | mul x y hx hy ihx ihy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact K.add_mem (K.mul_mem hx ihy) (K.mul_mem hy ihx)
  · exact fun x hx => Subfield.subset_closure
      (Set.mem_iUnion₂.mpr ⟨x, hx, 0, jet_base x⟩)

omit [CommDiffRing m U] in
/-- A polynomial comes from any subfield containing a finite list of coefficients. -/
theorem coeff_set (p : DiffPoly m n U) :
    ∃ s : Set U, s.Finite ∧ ∀ K : Subfield U, s ⊆ K →
      ∃ q : DiffPoly m n K, MvPolynomial.map K.subtype q = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨{a}, Set.finite_singleton _, fun K h => ⟨C ⟨a,h rfl⟩, map_C _ _⟩⟩
  | add p q hp hq =>
    obtain ⟨s,hs,hp⟩ := hp
    obtain ⟨t,ht,hq⟩ := hq
    refine ⟨s ∪ t, hs.union ht, fun K h => ?_⟩
    obtain ⟨a,ha⟩ := hp K (Set.union_subset_iff.mp h).1
    obtain ⟨b,hb⟩ := hq K (Set.union_subset_iff.mp h).2
    exact ⟨a+b, by rw [map_add, ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨s,hs,hp⟩ := hp
    refine ⟨s,hs, fun K h => ?_⟩
    obtain ⟨a,ha⟩ := hp K h
    exact ⟨a * X i, by rw [map_mul, ha, map_X]⟩

theorem parameters (E : Finset (DiffPoly m n U)) :
    ∃ K : Subfield U, IsDiffSubfield m K ∧ (K : Set U).Countable ∧
      ∀ p ∈ E, ∃ q : DiffPoly m n K, MvPolynomial.map K.subtype q = p := by
  choose s hs using fun p : DiffPoly m n U => coeff_set p
  have hf : (⋃ p ∈ (E : Set _), s p).Finite := E.finite_toSet.biUnion fun p _ => (hs p).1
  obtain ⟨K,hd,hc,h⟩ := countable_diff_field m hf.countable
  exact ⟨K,hd,hc, fun p hp => (hs p).2 K fun a ha => h (Set.mem_iUnion₂.mpr ⟨p,hp,ha⟩)⟩

/-- A positive-dimensional closed set has a differentially independent coordinate. -/
theorem free_coordinate {W : Set (ks m n U)} (h : 0 < kdim W) :
    ∃ j : Fin n, DiffIndepOn W {j} := by
  classical
  by_contra hn
  apply h.not_ge
  apply csSup_le'
  rintro _ ⟨J, rfl, hi⟩
  suffices J = ∅ by simp [this]
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  apply hn
  refine ⟨j, fun p hp he => hi p ?_ he⟩
  rw [mem_supported] at hp ⊢
  intro w hw
  have hmem : w.1 ∈ ({j} : Finset _) := hp hw
  exact (Finset.singleton_subset_iff.mpr hj) hmem

end Kolchin.Fiber
