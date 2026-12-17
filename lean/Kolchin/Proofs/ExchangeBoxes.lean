-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.ExchangeShifts
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Counting mixed derivatives in boxes and the boundary lost by a fixed shift. -/

public section
namespace Kolchin.Exchange
open Set

theorem box_size (m N : ℕ) : (box m N).Finite ∧ (box m N).ncard = N ^ m := by
  let f := fun a : Fin m → Fin N => (fun i => (a i).val)
  have hi : Function.Injective f := fun _ _ h => funext fun i => Fin.ext (congrFun h i)
  have he : box m N = range f := by
    ext x
    exact ⟨fun h => ⟨fun i => ⟨x i,h i⟩,rfl⟩, fun ⟨a,ha⟩ i => ha ▸ (a i).isLt⟩
  rw [he, ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  exact ⟨finite_range _,rfl⟩

theorem complement_size {m C : ℕ} (N : ℕ) (I : Idx m) (hi : ∀ k, I k ≤ C) :
    (box m (N+C) \ ((I + ·) '' box m N)).encard = ↑((N+C)^m - N^m) := by
  have hsub : (I + ·) '' box m N ⊆ box m (N+C) := by
    rintro _ ⟨j,hj,rfl⟩ k
    change I k + j k < N + C
    rw [add_comm]
    exact Nat.add_lt_add_of_lt_of_le (hj k) (hi k)
  have hf := (box_size m (N+C)).1
  have inj : Function.Injective (I + ·) := fun _ _ h => add_left_cancel h
  rw [← hf.sdiff.cast_ncard_eq, ncard_sdiff' hsub hf,
    ncard_image_of_injective _ inj, (box_size _ _).2, (box_size _ _).2]

private theorem pow_estimate (m N C : ℕ) :
    (N+C)^(m+1) ≤ N^(m+1) + (m+1)*C*(N+C)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : N^(m+1) ≤ (N+C)^(m+1) := Nat.pow_le_pow_left (Nat.le_add_right N C) _
    calc
      (N+C)^(m+1+1) = (N+C)^(m+1) * (N+C) := pow_succ _ _
      _ ≤ (N^(m+1) + (m+1)*C*(N+C)^m) * (N+C) := Nat.mul_le_mul_right _ ih
      _ = N^(m+1+1) + (m+1)*C*(N+C)^(m+1) + C*N^(m+1) := by ring
      _ ≤ N^(m+1+1) + (m+1)*C*(N+C)^(m+1) + C*(N+C)^(m+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hpow) _
      _ = N^(m+1+1) + (m+1+1)*C*(N+C)^(m+1) := by ring

/-- A single box whose size exceeds the combined boundary bounds. -/
theorem large_box (m d C : ℕ) :
    ∃ N : ℕ, d * ((N+C)^m - N^m) < (N+C)^m := by
  cases m with
  | zero => exact ⟨1, by simp⟩
  | succ m =>
    let N := d * ((m+1)*C) + 1
    have h : d * ((m+1)*C) < N+C := by unfold N; omega
    have hp : 0 < N+C := Nat.zero_lt_of_lt h
    refine ⟨N, ?_⟩
    calc
      d * ((N+C)^(m+1) - N^(m+1)) ≤ d * ((m+1)*C*(N+C)^m) :=
        Nat.mul_le_mul_left d (Nat.sub_le_iff_le_add'.mpr (pow_estimate m N C))
      _ = d * ((m+1)*C) * (N+C)^m := (mul_assoc _ _ _).symm
      _ < (N+C) * (N+C)^m := Nat.mul_lt_mul_of_pos_right h (pow_pos hp _)
      _ = (N+C)^(m+1) := (pow_succ' _ _).symm

end Kolchin.Exchange
