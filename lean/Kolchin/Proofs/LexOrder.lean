-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.JetOrder

public section
namespace Kolchin

open Ordinal

/-- Further differentiation stays inside the same lexicographic tail. -/
theorem lex_tail_add {m : ℕ} (I J K : Fin m → ℕ) (h : toLex I ≤ toLex J) :
    toLex I ≤ toLex (J + K) :=
  h.trans (Pi.toLex_monotone (show J ≤ J + K from fun _ => Nat.le_add_right _ _))


/-- Each possible first entry indexes one copy of the order on the remaining entries. -/
theorem lex_type (m : ℕ) : typeLT (Lex (Fin m → ℕ)) = ω ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    have : Subsingleton (Lex (Fin 0 → ℕ)) := inferInstanceAs (Subsingleton (Fin 0 → ℕ))
    exact type_eq_one_of_unique _
  | succ n ih =>
    rw [type_eq.mpr ⟨(prependIso n).symm⟩, type_lt_prod_lex, pow_succ]
    exact congrArg₂ (· * ·) ih type_nat_lt

/-- The mixed derivatives have a lexicographic rank filling the entire ordinal block. -/
theorem jet_ranking (m : ℕ) :
    ∃ rank : (Fin m → ℕ) → Ordinal.{0},
      Set.range rank = Set.Iio (ω ^ m) ∧
      ∀ i j, rank i < rank j ↔ toLex i < toLex j := by
  refine ⟨fun i => typein LT.lt (toLex i), ?_, fun _ _ => typein_lt_typein _⟩
  rw [← lex_type m]
  ext β
  constructor
  · rintro ⟨i, rfl⟩
    exact typein_lt_type _ _
  · intro h
    obtain ⟨i, hi⟩ := typein_surj LT.lt h
    exact ⟨ofLex i, hi⟩

/-- Every tail is nonempty, closed under further derivatives, and decreases strictly. -/
theorem jet_tails (m : ℕ) :
    ∃ S : Ordinal.{0} → Set (Fin m → ℕ),
      (∀ β < ω ^ m, (S β).Nonempty) ∧
      (∀ β i, i ∈ S β → ∀ j, i + j ∈ S β) ∧
      (∀ β γ, β < γ → γ ≤ ω ^ m → S γ ⊂ S β) ∧
      S 0 = Set.univ ∧ S (ω ^ m) = ∅ := by
  obtain ⟨rank, hrange, hlt⟩ := jet_ranking m
  have hit : ∀ β < ω ^ m, ∃ i, rank i = β := by
    intro β hβ
    exact (show β ∈ Set.range rank by rw [hrange]; exact hβ)
  refine ⟨fun β => {i | β ≤ rank i}, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨i, hi⟩ := hit β hβ
    exact ⟨i, hi.ge⟩
  · intro β i hi j
    have hij : i ≤ i + j := fun k => Nat.le_add_right _ _
    exact le_trans hi (le_of_not_gt (fun h => (Pi.toLex_monotone hij).not_gt ((hlt _ _).mp h)))
  · intro β γ hβγ hγ
    obtain ⟨i, hi⟩ := hit β (hβγ.trans_le hγ)
    exact ⟨fun _ hj => hβγ.le.trans hj,
      fun h => hβγ.not_ge ((show γ ≤ rank i from h hi.ge).trans hi.le)⟩
  · ext i
    simp
  · ext i
    have hi : rank i ∈ Set.range rank := ⟨i, rfl⟩
    rw [hrange] at hi
    change rank i < ω ^ m at hi
    exact iff_of_false hi.not_ge (Set.notMem_empty _)

end Kolchin
