-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Kolchin.Proofs.NoetherianCharSet

/-!
# The Kolchin topology is Noetherian (Ritt–Raudenbush)

`kolchin_noetherian_proof`: for a differential field `U` of characteristic zero with `m` commuting
derivations, the Kolchin topology on `U^n` is Noetherian.

Route: `noetherianSpace_of_charSetProperty` (a maximal ideal without a finite basis up to zeros is
prime and differential, `Kolchin.Proofs.NoetherianBasic`) together with `charSetProperty` (greedy
characteristic sets, Dickson's lemma and pseudo-division, `Kolchin.Proofs.NoetherianCharSet`).
For `n = 0` the space is a single point.
-/

@[expose] public section

namespace Kolchin

universe u

theorem kolchin_noetherian_proof (m n : ℕ) (U : Type u) [Field U] [CharZero U] [CommDiffRing m U] :
    TopologicalSpace.NoetherianSpace (KolchinSpace m n U) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (KolchinSpace m 0 U) := inferInstanceAs (Subsingleton (Fin 0 → U))
    exact (TopologicalSpace.noetherianSpace_iff_opens _).2
      fun _ => Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
  · haveI : NeZero n := ⟨hn.ne'⟩
    exact noetherianSpace_of_charSetProperty charSetProperty

end Kolchin
