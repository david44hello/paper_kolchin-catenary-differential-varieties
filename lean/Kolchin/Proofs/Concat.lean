-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Joining ordinal blocks through specified endpoints. -/

public section
namespace Kolchin

open Ordinal
universe u

variable {α : Type*} [PartialOrder α] (good : α → Prop)

private def Connect (W V : α) (L : Ordinal.{u}) : Prop :=
  ∃ C : Ordinal.{u} → α, C 0 = W ∧ C L = V ∧
    (∀ a ≤ L, good (C a)) ∧ (∀ a b, a < b → b ≤ L → C a < C b)

private theorem connect_block {W V : α} {L : Ordinal.{u}} (hL : 0 < L)
    (hW : good W) (hV : good V) (hWV : W < V)
    (Y : Ordinal.{u} → α)
    (inside : ∀ β, 0 < β → β < L → good (Y β) ∧ W < Y β ∧ Y β < V)
    (inc : ∀ β γ, 0 < β → β < γ → γ < L → Y β < Y γ) :
    Connect good W V L := by
  let C := fun a => if a = 0 then W else if a < L then Y a else V
  have start : C 0 = W := ite_eq_left rfl
  have stop : C L = V := by simp [C, hL.ne']
  have mid (a) (ha : 0 < a) (haL : a < L) : C a = Y a := by simp [C, ha.ne', haL]
  refine ⟨C, start, stop, ?_, ?_⟩
  · intro a ha
    rcases ha.eq_or_lt with rfl | haL
    · rwa [stop]
    rcases (show 0 ≤ a from zero_le).eq_or_lt with he | hpos
    · rwa [← he, start]
    rw [mid a hpos haL]
    exact (inside a hpos haL).1
  · intro a b hab hb
    have haL := hab.trans_le hb
    have hpos := (show 0 ≤ a from zero_le).trans_lt hab
    rcases (show 0 ≤ a from zero_le).eq_or_lt with he | ha
    · rw [← he, start]
      rcases hb.eq_or_lt with heq | hl
      · rwa [heq, stop]
      rw [mid b hpos hl]
      exact (inside b hpos hl).2.1
    rw [mid a ha haL]
    rcases hb.eq_or_lt with heq | hl
    · rw [heq, stop]
      exact (inside a ha haL).2.2
    rw [mid b hpos hl]
    exact inc a b ha hab hl

private theorem connect_append {W U V : α} {L M : Ordinal.{u}} (hM : 0 < M)
    (left : Connect good W U L) (right : Connect good U V M) :
    Connect good W V (L + M) := by
  obtain ⟨f, hf₀, hfL, hf, hfi⟩ := left
  obtain ⟨g, hg₀, hgM, hg, hgi⟩ := right
  have hLM : L < L + M := by simpa using (add_lt_add_iff_left L).mpr hM
  let C := fun a => if a ≤ L then f a else g (a - L)
  have c₁ (a) (ha : a ≤ L) : C a = f a := ite_eq_left ha
  have c₂ (a) (ha : L < a) : C a = g (a - L) := ite_eq_right ha.not_ge
  refine ⟨C, (c₁ _ zero_le).trans hf₀, ?_, ?_, ?_⟩
  · rwa [c₂ _ hLM, Ordinal.add_sub_cancel]
  · intro a ha
    rcases le_or_gt a L with hl | hr
    · rw [c₁ _ hl]
      exact hf a hl
    rw [c₂ _ hr]
    exact hg _ (Ordinal.sub_le.mpr ha)
  · intro a b hab hb
    rcases le_or_gt b L with hbl | hlb
    · rw [c₁ _ (hab.le.trans hbl), c₁ _ hbl]
      exact hfi a b hab hbl
    rw [c₂ _ hlb]
    have hbM : b - L ≤ M := Ordinal.sub_le.mpr hb
    rcases le_or_gt a L with hal | hla
    · rw [c₁ _ hal]
      have hfU : f a ≤ U := by
        rw [← hfL]
        rcases hal.eq_or_lt with rfl | hl
        · exact le_rfl
        exact (hfi a L hl le_rfl).le
      have hpos : 0 < b - L := Ordinal.lt_sub.mpr (by simpa using hlb)
      exact hfU.trans_lt (hg₀ ▸ hgi 0 _ hpos hbM)
    rw [c₂ _ hla]
    apply hgi _ _ _ hbM
    rw [Ordinal.lt_sub, Ordinal.add_sub_cancel_of_le hla.le]
    exact hab

/-- The one-block construction between comparable members yields a chain of the
full ordinal length for every positive dimension gap. Only the strict interior
of each block is prescribed. The endpoints are the original two members. -/
theorem concat (dim : α → ℕ) (m : ℕ) (hm : 0 < m)
    (hstep : ∀ W V, good W → good V → W < V → dim W < dim V →
      ∃ Y : Ordinal.{u} → α,
        (∀ β, 0 < β → β < ω ^ m →
          good (Y β) ∧ dim (Y β) + 1 = dim V ∧ W < Y β ∧ Y β < V) ∧
        (∀ β γ, 0 < β → β < γ → γ < ω ^ m → Y β < Y γ)) :
    ∀ W V, good W → good V → W < V → dim W < dim V →
      ∃ C : Ordinal.{u} → α, C 0 = W ∧ C (ω ^ m * ↑(dim V - dim W)) = V ∧
        (∀ a ≤ ω ^ m * ↑(dim V - dim W), good (C a)) ∧
        (∀ a b, a < b → b ≤ ω ^ m * ↑(dim V - dim W) → C a < C b) := by
  have hlong : (1 : Ordinal.{u}) < ω ^ m := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]
    exact one_lt_omega0.trans_le (Ordinal.le_mul_right _ (pow_pos omega0_pos _))
  have hpos := (show (0 : Ordinal.{u}) < 1 from zero_lt_one).trans hlong
  have block (W V) (hW : good W) (hV : good V) (hWV : W < V) (hd : dim W < dim V) :
      Connect good W V (omega0.{u} ^ m) := by
    obtain ⟨Y, hy, hi⟩ := hstep W V hW hV hWV hd
    exact connect_block good hpos hW hV hWV Y
      (fun β hp hl => ⟨(hy β hp hl).1, (hy β hp hl).2.2⟩) hi
  intro W V hW hV hWV hd
  change Connect good W V (omega0.{u} ^ m * ↑(dim V - dim W))
  generalize hgap : dim V - dim W = n
  induction n generalizing V with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simpa only [Nat.zero_add, Nat.cast_one, mul_one, Nat.succ_eq_add_one] using
        block W V hW hV hWV hd
    obtain ⟨Y, hy, _⟩ := hstep W V hW hV hWV hd
    obtain ⟨hY, hdim, hWY, hYV⟩ := hy 1 zero_lt_one hlong
    have first := ih (Y 1) hY hWY (by omega) (by omega)
    have last := block (Y 1) V hY hV hYV (by omega)
    rw [Nat.cast_succ, mul_add_one]
    exact connect_append good hpos first last

end Kolchin
