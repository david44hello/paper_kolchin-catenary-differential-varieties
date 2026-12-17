-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.TaylorValue

/-! A directed infimum of finite Taylor deformations. No commutation of the
coefficient derivations with one another is needed. -/

public section
namespace Kolchin.Deform
open scoped ENNReal

variable {A ι : Type*} [CommRing A] [Algebra ℚ A]
    (v : AddValuation A ℝ≥0∞) (E : ι → Derivation ℤ A A)

private noncomputable def stage : List ι → AddValuation A ℝ≥0∞
  | [] => v
  | i :: L => taylor (stage L) (E i)

private theorem lower (i : ι) (L : List ι) (a : A) (n : ℕ) :
    stage v E (i :: L) a ≤ stage v E L ((E i)^[n] a) + n := by
  rw [stage, taylor_value]
  exact iInf_le _ n

private theorem decreases (L : List ι) (a : A) : stage v E L a ≤ v a := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih => exact (lower v E i L a 0).trans (by simpa using ih)

private theorem directed (L M : List ι) (a : A) :
    stage v E (L ++ M) a ≤ stage v E L a ∧ stage v E (L ++ M) a ≤ stage v E M a := by
  induction L generalizing a with
  | nil => exact ⟨decreases v E M a, le_rfl⟩
  | cons i L ih =>
    rw [List.cons_append]
    constructor
    · simp only [stage, taylor_value]
      exact iInf_mono fun n => add_le_add (ih _).1 le_rfl
    · exact (lower v E i (L ++ M) a 0).trans (by simpa using (ih a).2)

private noncomputable def infValue (a : A) : ℝ≥0∞ := ⨅ L, stage v E L a

private theorem below (L : List ι) (a : A) : infValue v E a ≤ stage v E L a := iInf_le _ L

private theorem inf_mul (a b : A) :
    infValue v E (a*b) = infValue v E a + infValue v E b := by
  unfold infValue
  simp only [AddValuation.map_mul]
  exact (ENNReal.iInf_add_iInf (f := fun L => stage v E L a) (g := fun L => stage v E L b) (fun L M =>
    ⟨L ++ M, add_le_add (directed v E L M a).1 (directed v E L M b).2⟩)).symm

private theorem inf_add (a b : A) :
    min (infValue v E a) (infValue v E b) ≤ infValue v E (a+b) := by
  refine le_iInf fun L => ?_
  exact (min_le_min (below v E L a) (below v E L b)).trans ((stage v E L).map_add a b)

private theorem shift (i : ι) (a : A) :
    infValue v E a ≤ infValue v E (E i a) + 1 := by
  unfold infValue
  rw [ENNReal.iInf_add]
  refine le_iInf fun L => (below v E (i :: L) a).trans ?_
  simpa using (lower v E i L a 1)

omit [Algebra ℚ A] in
private def act : List ι → A →+ A
  | [] => AddMonoidHom.id _
  | i :: L => (act L).comp (E i).toLinearMap.toAddMonoidHom

private theorem word_bound (L : List ι) (a : A) :
    infValue v E a ≤ v (act E L a) + L.length := by
  induction L generalizing a with
  | nil => simpa [act] using (show infValue v E a ≤ v a from below v E [] a)
  | cons i L ih =>
    refine (shift v E i a).trans ((add_le_add (ih (E i a)) le_rfl).trans ?_)
    change v (act E L (E i a)) + _ + 1 ≤ v (act E L (E i a)) + _
    rw [List.length_cons, Nat.cast_succ, add_assoc]

private theorem words (a : A) (r : ℝ≥0∞)
    (h : ∀ M : List ι, r ≤ v (act E M a) + M.length) :
    r ≤ infValue v E a := by
  refine le_iInf fun L => ?_
  suffices ∀ c : A, ∀ t : ℝ≥0∞, (∀ M : List ι, r ≤ v (act E M c) + M.length + t) →
      r ≤ stage v E L c + t by
    simpa using this a 0 (fun M => by simpa using h M)
  induction L with
  | nil =>
    intro c t hc
    simpa [act, stage] using hc []
  | cons i L ih =>
    intro c t hc
    rw [stage, taylor_value, ENNReal.iInf_add]
    refine le_iInf fun n => ?_
    rw [add_assoc]
    apply ih
    intro M
    have rep (k : ℕ) (x : A) :
        act E (List.replicate k i ++ M) x = act E M ((E i)^[k] x) := by
      induction k generalizing x with
      | zero => rfl
      | succ k hk =>
        rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
        exact hk _
    have hn := hc (List.replicate n i ++ M)
    rw [rep, List.length_append, List.length_replicate, Nat.add_comm, Nat.cast_add,
      ← add_assoc, add_assoc _ (n : ℝ≥0∞) t] at hn
    exact hn

private theorem contract (D : Derivation ℤ A A)
    (hd : ∀ a, v a ≤ v (D a))
    (hc : ∀ i, (∀ a, E i (D a) = D (E i a)) ∨
      ∃ j, ∀ a, E i (D a) = D (E i a) + E j a)
    (a : A) : infValue v E a ≤ infValue v E (D a) := by
  apply words
  intro L
  induction L generalizing a with
  | nil => simpa [act] using (show infValue v E a ≤ v (D a) from (below v E [] a).trans (hd a))
  | cons i L ih =>
    change infValue v E a ≤ v (act E L (E i (D a))) + _
    rw [List.length_cons, Nat.cast_succ, ← add_assoc]
    have hi := (shift v E i a).trans (add_le_add (ih (E i a)) le_rfl)
    rcases hc i with he | ⟨j,he⟩
    · rwa [he]
    rw [he, map_add]
    have hj := (shift v E j a).trans (add_le_add (word_bound v E L (E j a)) le_rfl)
    rcases v.map_add' (act E L (D (E i a))) (act E L (E j a)) with h | h
    · exact hi.trans (add_le_add (add_le_add h le_rfl) le_rfl)
    · exact hj.trans (add_le_add (add_le_add h le_rfl) le_rfl)

/-- Deform without changing the center. The new support is stable under every
coefficient derivation, and contractivity is preserved under the shift rule. -/
theorem deform {κ : Type*} (D : κ → Derivation ℤ A A)
    (hd : ∀ k a, v a ≤ v (D k a))
    (hc : ∀ k i, (∀ a, E i (D k a) = D k (E i a)) ∨
      ∃ j, ∀ a, E i (D k a) = D k (E i a) + E j a) :
    ∃ w : AddValuation A ℝ≥0∞, (∀ a, w a ≤ v a) ∧ (∀ a, 0 < w a ↔ 0 < v a) ∧
      (∀ k a, w a ≤ w (D k a)) ∧ (∀ i a, w a = ∞ → w (E i a) = ∞) := by
  have hz : infValue v E 0 = ∞ := by simp [infValue]
  have ho : infValue v E 1 = 0 := by simp [infValue]
  refine ⟨AddValuation.of _ hz ho (inf_add v E) (inf_mul v E), fun a => below v E [] a, ?_,
    fun k => contract v E _ (hd k) (hc k), ?_⟩
  · intro a
    refine ⟨fun h => h.trans_le (below v E [] a), fun h => ?_⟩
    refine (lt_min h zero_lt_one).trans_le (words v E a _ ?_)
    intro L
    cases L with
    | nil => simp [act]
    | cons i L =>
      exact min_le_of_right_le (le_trans (by simp : (1 : ℝ≥0∞) ≤ ((i::L).length : ℝ≥0∞)) le_add_self)
  · intro i a ha
    have h := shift v E i a
    change infValue v E a = ∞ at ha
    rw [ha, top_le_iff, ENNReal.add_eq_top] at h
    exact h.resolve_right ENNReal.one_ne_top

end Kolchin.Deform
