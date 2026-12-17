-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.JetOrder
public import Kolchin.Proofs.Coordinates
public import Kolchin.Proofs.Separating
public import Mathlib.Algebra.Order.Group.PiLex

/-! The highest input jet in each variation detects independence of the basis jets. -/

public section
namespace Kolchin.Deform
open CommDiffRing Fiber

variable {m d : ℕ} {A K : Type*} [CommRing A] [CommDiffRing m A]
    (E : (Fin m → ℕ) → Derivation ℤ A A)

@[expose] def ShiftRule : Prop :=
  ∀ I i a, E I (der (m := m) i a) = der (m := m) i (E I a) +
    if I i = 0 then 0 else E (Function.update I i (I i - 1)) a

private theorem raise (I : Fin m → ℕ) (i : Fin m) :
    Function.update I i (I i + 1) = I + Pi.single i 1 := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

private theorem lowerIndex (I : Fin m → ℕ) (i : Fin m) (hi : I i ≠ 0) :
    Function.update I i (I i - 1) + Pi.single i 1 = I := by
  funext j
  by_cases hj : j = i
  · subst j; simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

private theorem single_pos (i : Fin m) :
    (0 : Lex (Fin m → ℕ)) < toLex (Pi.single i 1) := by
  apply Pi.toLex_strictMono (β := fun _ : Fin m => ℕ)
  exact lt_of_le_of_ne (show (0 : Fin m → ℕ) ≤ _ from fun _ => Nat.zero_le _) (fun h => by
    have hv := congrFun h i
    simp at hv)

private theorem next (hs : ShiftRule E) (a : A) (I : Fin m → ℕ)
    (h : ∀ L, toLex I < toLex L → E L a = 0) (i : Fin m) :
    E (I + Pi.single i 1) (der (m := m) i a) = E I a ∧
    ∀ L, toLex (I + Pi.single i 1) < toLex L → E L (der (m := m) i a) = 0 := by
  have hlt : toLex I < toLex (I + Pi.single i 1) := by
    rw [toLex_add]
    exact lt_add_of_pos_right _ (single_pos i)
  constructor
  · rw [hs, h _ hlt, map_zero, zero_add]
    have he : Function.update (I + Pi.single i 1) i ((I + Pi.single i 1 : Fin m → ℕ) i - 1) = I := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    rw [he]
    simp
  · intro L hl
    rw [hs, h L (hlt.trans hl), map_zero, zero_add]
    split
    · rfl
    next hL =>
      apply h
      rw [← add_lt_add_iff_right (toLex (Pi.single i 1 : Fin m → ℕ)),
        ← toLex_add, ← toLex_add, lowerIndex L i hL]
      exact hl

theorem jet_induction {P : (Fin m → ℕ) → Prop} (hz : P 0)
    (hs : ∀ J (i : Fin m), P J → P (J + Pi.single i 1)) (J : Fin m → ℕ) : P J := by
  have wf : WellFounded (fun a b : Fin m → ℕ => toLex a < toLex b) :=
    InvImage.wf toLex wellFounded_lt
  induction J using wf.induction with
  | h J ih =>
    by_cases h : J = 0
    · rwa [h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    let L := Function.update J i (J i - 1)
    have he : L + Pi.single i 1 = J := lowerIndex J i hi
    have hl : toLex L < toLex J := by
      calc
        toLex L < toLex (L + Pi.single i 1) := by
          rw [toLex_add]; exact lt_add_of_pos_right _ (single_pos i)
        _ = toLex J := congrArg toLex he
    exact he ▸ hs L i (ih L hl)

theorem jet_leader (hs : ShiftRule E) (a : A) (I : Fin m → ℕ)
    (h : ∀ L, toLex I < toLex L → E L a = 0) (J : Fin m → ℕ) :
    E (I + J) (jet J a) = E I a ∧
    ∀ L, toLex (I + J) < toLex L → E L (jet J a) = 0 := by
  induction J using jet_induction with
  | hz => rw [jet_base, add_zero]; exact ⟨rfl,h⟩
  | hs J i ih =>
    have he : jet (J + Pi.single i 1) a = der (m := m) i (jet J a) := by
      rw [der_jet, raise]
    rw [he, ← add_assoc]
    obtain ⟨e,h'⟩ := next E hs (jet J a) (I+J) ih.2 i
    exact ⟨e.trans ih.1,h'⟩

private theorem kills_jets (hs : ShiftRule E) (a : A) (h : ∀ I, E I a = 0)
    (J : Fin m → ℕ) : ∀ I, E I (jet J a) = 0 := by
  induction J using jet_induction with
  | hz => rw [jet_base]; exact h
  | hs J i ih =>
    intro I
    rw [← raise, ← der_jet, hs, ih, map_zero, zero_add]
    split <;> simp [ih]

variable [Field K] [CharZero K] [Algebra K A]

/-- The coefficient form of integral variations supplies the separating
derivations for every finite family of basis jets. -/
theorem variation_indep (x : Fin d → A) (P : Ideal A) (hP : P.IsPrime)
    (V : Fin d → (Fin m → ℕ) → Derivation ℤ A A)
    (hc : ∀ k I a, V k I (algebraMap K A a) = 0)
    (hs : ∀ k, ShiftRule (V k))
    (hk : ∀ k I j, j ≠ k → V k I (x j) = 0)
    (hp : ∀ k I a, a ∈ P → V k I a ∈ P)
    (ht : ∀ k, ∃ I, V k I (x k) ∉ P ∧ ∀ L, toLex I < toLex L → V k L (x k) = 0) :
    ∀ p : DiffPoly m d K, evalJetAlong (algebraMap K A) x p ∈ P → p = 0 := by
  classical
  apply separating_independence P hP (fun w : Fin d × (Fin m → ℕ) => jet w.2 (x w.1))
  intro S hS
  obtain ⟨⟨k,J⟩,hmem,hmax⟩ := Finset.exists_max_image S (fun w => toLex w.2) hS
  obtain ⟨I,hn,hl⟩ := ht k
  obtain ⟨he, _⟩ := jet_leader (V k) (hs k) (x k) I hl J
  refine ⟨(k,J), hmem, V k (I+J), hc _ _, hp _ _, ?_, ?_⟩
  · exact he ▸ hn
  · rintro ⟨j,L⟩ hmem' hne
    by_cases hj : j = k
    · subst j
      have hlt : toLex L < toLex J := lt_of_le_of_ne (hmax _ hmem') fun e =>
        hne (Prod.ext rfl (toLex.injective e))
      exact (jet_leader (V k) (hs k) (x k) I hl L).2 _
        (by rw [toLex_add, toLex_add]; exact add_lt_add_right hlt _)
    exact kills_jets (V k) (hs k) (x j) (fun i => hk k i j hj) L _

end Kolchin.Deform
