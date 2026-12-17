-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Order.Fin.Tuple
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Lexicographic tails of mixed derivatives. The first coordinate is most significant. -/

public section
namespace Kolchin

open Ordinal

def prependIso (m : ℕ) :
    (LT.lt (α := ℕ ×ₗ Lex (Fin m → ℕ))) ≃r (LT.lt (α := Lex (Fin (m+1) → ℕ))) where
  toEquiv := ofLex.trans ((Equiv.prodCongr (Equiv.refl ℕ) ofLex).trans
    ((Fin.consEquiv (fun _ : Fin (m+1) => ℕ)).trans toLex))
  map_rel_iff' := by
    intro x y
    rw [Prod.Lex.lt_iff]
    exact Fin.pi_lex_lt_cons_cons (α := fun _ : Fin (m+1) => ℕ)
      (x₀ := (ofLex x).1) (y₀ := (ofLex y).1)
      (x := ofLex (ofLex x).2) (y := ofLex (ofLex y).2) (· < ·)

instance jet_wellFounded (m : ℕ) : WellFoundedLT (Lex (Fin m → ℕ)) := by
  induction m with
  | zero =>
    have : Subsingleton (Lex (Fin 0 → ℕ)) := inferInstanceAs (Subsingleton (Fin 0 → ℕ))
    exact ⟨fun x => Acc.intro x fun y hy => False.elim (hy.ne (Subsingleton.elim _ _))⟩
  | succ n ih =>
    exact RelHomClass.wellFounded (prependIso n).symm wellFounded_lt

end Kolchin
