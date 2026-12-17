-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Kolchin.Proofs.Concat

/-! Affine chains through arbitrary irreducible subvarieties and points. -/

public section
namespace Kolchin
open TopologicalSpace Ordinal MvPolynomial
universe u
variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]

private theorem jet_zero (a : U) : jet (m := m) 0 a = a := by
  unfold jet
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => exact ih

private noncomputable def pointEquation (x : KolchinSpace m n U) (j : Fin n) : DiffPoly m n U :=
  X (j, 0) - C (x j)

private theorem point_value (x y : KolchinSpace m n U) (j : Fin n) :
    evalJet (R := U) (n := n) y (pointEquation x j) = y j - x j := by
  unfold pointEquation evalJet evalJetAlong
  simp only [map_sub, eval₂Hom_X', eval₂Hom_C, RingHom.id_apply]
  exact congrArg (· - x j) (jet_zero (m := m) (y j))

/-- The coordinate equations cut out a single point, including in zero variables. -/
theorem closed_point (x : KolchinSpace m n U) : IsClosed ({x} : Set (KolchinSpace m n U)) := by
  have he : ({x} : Set (KolchinSpace m n U)) =
      ⋂ j, {y : KolchinSpace m n U | evalJet (R := U) (n := n) y (pointEquation x j) = 0} := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, point_value, sub_eq_zero]
    exact funext_iff
  rw [he]
  apply isClosed_iInter
  intro j
  apply isOpen_compl_iff.mp
  exact isOpen_generateFrom_of_mem ⟨pointEquation x j, rfl⟩

/-- Any nonempty coordinate family satisfies a nontrivial differential equation at a point. -/
theorem kdim_point (x : KolchinSpace m n U) : kdim {x} = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨J, rfl, hJ⟩
  suffices J = ∅ by simp [this]
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  have hm : pointEquation x j ∈ supported U {w | w.1 ∈ J} := by
    apply Subalgebra.sub_mem
    · exact X_mem_supported.mpr hj
    · rw [C_eq_algebraMap]
      exact Subalgebra.algebraMap_mem _ _
  have he := hJ _ hm (by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, point_value]
    exact sub_self _)
  have ht := congrArg (eval₂Hom (RingHom.id U) (fun _ : Fin n × (Fin m → ℕ) => x j + 1)) he
  simp [pointEquation] at ht


/-- Choose a minimal closed ambient member at fixed dimension, then concatenate blocks. -/
theorem thmA_proof {m : ℕ} {U : Type u} [Field U] [CharZero U] [CommDiffRing m U]
    (hm : 0 < m) (_hU : IsDiffClosed m U) (_hUniv : HasDiffTranscendentals m U) {n : ℕ}
    (hN : TopologicalSpace.NoetherianSpace (KolchinSpace m n U)) (hstep : OneBlockStep m n U)
    (W V : Set (KolchinSpace m n U)) (hWc : IsClosed W) (hWi : IsIrreducible W)
    (hVc : IsClosed V) (hVi : IsIrreducible V) (hWV : W ⊆ V) (hd : kdim W < kdim V) :
    ∃ C : Ordinal.{0} → Set (KolchinSpace m n U),
      C 0 = W ∧ C (ω ^ m * ↑(kdim V - kdim W)) = V ∧
      (∀ a ≤ ω ^ m * ↑(kdim V - kdim W), IsClosed (C a) ∧ IsIrreducible (C a)) ∧
      (∀ a b, a < b → b ≤ ω ^ m * ↑(kdim V - kdim W) → C a ⊂ C b) := by
  let good : Set (KolchinSpace m n U) → Prop := fun Z => IsClosed Z ∧ IsIrreducible Z
  have hlt : W < V := lt_of_le_of_ne hWV (fun e => hd.ne (congrArg kdim e))
  refine concat good kdim m hm ?_ W V ⟨hWc, hWi⟩ ⟨hVc, hVi⟩ hlt hd
  intro A B hA hB hAB hdim
  let candidates : Set (Closeds (KolchinSpace m n U)) :=
    {Z | IsIrreducible (Z : Set (KolchinSpace m n U)) ∧ A ⊆ Z ∧ (Z : Set (KolchinSpace m n U)) ⊆ B ∧ kdim (Z : Set (KolchinSpace m n U)) = kdim B}
  have hne : candidates.Nonempty := ⟨⟨B, hB.1⟩, hB.2, hAB.le, Set.Subset.rfl, rfl⟩
  obtain ⟨Z, ⟨hZi, hAZ, hZB, hdimZ⟩, hmin⟩ := wellFounded_lt.has_min candidates hne
  have hdZ : kdim A < kdim (Z : Set (KolchinSpace m n U)) := hdim.trans_eq hdimZ.symm
  obtain ⟨Y, hi, hs⟩ := hstep A (Z : Set (KolchinSpace m n U)) hA.1 hA.2 Z.isClosed hZi hAZ hdZ (by
    intro T hTc hTi hAT hTZ hdT
    apply Set.Subset.antisymm hTZ
    by_contra hn
    exact hmin ⟨T, hTc⟩ ⟨hTi, hAT, hTZ.trans hZB, hdT.trans hdimZ⟩ ⟨hTZ, hn⟩)
  refine ⟨Y, ?_, hs⟩
  intro β hp hl
  obtain ⟨hc, hir, he, ha, hb⟩ := hi β hp hl
  exact ⟨⟨hc, hir⟩, he.trans hdimZ, ha, Set.ssubset_of_ssubset_of_subset hb hZB⟩

/-- Specialization of the chain construction to a prescribed point. -/
theorem thmA_point_proof {m : ℕ} {U : Type u} [Field U] [CharZero U] [CommDiffRing m U]
    (hm : 0 < m) (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U)
    {n : ℕ} (hN : TopologicalSpace.NoetherianSpace (KolchinSpace m n U))
    (hstep : OneBlockStep m n U) (V : Set (KolchinSpace m n U)) (hVc : IsClosed V)
    (hVi : IsIrreducible V) (hd : 0 < kdim V) (x : KolchinSpace m n U) (hx : x ∈ V) :
    ∃ C : Ordinal.{0} → Set (KolchinSpace m n U),
      C 0 = {x} ∧ C (ω ^ m * ↑(kdim V)) = V ∧
      (∀ a ≤ ω ^ m * ↑(kdim V), IsClosed (C a) ∧ IsIrreducible (C a)) ∧
      (∀ a b, a < b → b ≤ ω ^ m * ↑(kdim V) → C a ⊂ C b) := by
  have hpt := kdim_point x
  have he := thmA_proof hm hU hUniv hN hstep {x} V (closed_point x)
    isIrreducible_singleton hVc hVi (Set.singleton_subset_iff.mpr hx) (hpt.trans_lt hd)
  simpa only [hpt, Nat.sub_zero] using he

end Kolchin
