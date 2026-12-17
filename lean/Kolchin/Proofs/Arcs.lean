-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# The arc examples of paper §11

* `arcs_tau1_proof`: the image of `τ₁ V → τ₁ V`, `(a₀, a₁) ↦ (a₀², 2 a₀ a₁)`, is
  `{b₀ ≠ 0} ∪ {0}`, which is not Zariski open.
* `arcs_inf_proof`: the image of `ArcLine.sq` contains the zero arc but none of the arcs
  `ArcLine.linear c`, `c ≠ 0`, so it is not open in the inverse-limit Zariski topology.

The topological input is that a Zariski-open set contains a basic open neighbourhood
`{p ≠ 0}` of each of its points, that polynomial maps are Zariski continuous, and that over an
infinite field a Zariski-open subset of the line containing a point contains another point.
-/

@[expose] public section

namespace Kolchin

universe u

open MvPolynomial

section Zariski

variable {k : Type u} [Field k]

/-- Every Zariski-open set contains a basic open neighbourhood `{p ≠ 0}` of each of its points. -/
theorem zariski_exists_basic_of_isOpen {n : ℕ} {U : Set (ZariskiSpace n k)} (hU : IsOpen U) :
    ∀ x ∈ U, ∃ p : MvPolynomial (Fin n) k,
      eval x p ≠ 0 ∧ ∀ y : ZariskiSpace n k, eval y p ≠ 0 → y ∈ U := by
  have hU' : TopologicalSpace.GenerateOpen
      {O | ∃ p : MvPolynomial (Fin n) k, O = {x : ZariskiSpace n k | eval x p ≠ 0}} U := hU
  clear hU
  induction hU' with
  | basic s hs =>
    rintro x hx
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, hx, fun y hy => hy⟩
  | univ => exact fun x _ => ⟨1, by simp, fun y _ => Set.mem_univ y⟩
  | inter s t _ _ ihs iht =>
    rintro x ⟨hxs, hxt⟩
    obtain ⟨p, hp, hps⟩ := ihs x hxs
    obtain ⟨q, hq, hqt⟩ := iht x hxt
    refine ⟨p * q, by rw [map_mul]; exact mul_ne_zero hp hq, fun y hy => ?_⟩
    rw [map_mul] at hy
    exact ⟨hps y (left_ne_zero_of_mul hy), hqt y (right_ne_zero_of_mul hy)⟩
  | sUnion S _ ih =>
    rintro x ⟨s, hs, hxs⟩
    obtain ⟨p, hp, hps⟩ := ih s hs x hxs
    exact ⟨p, hp, fun y hy => Set.mem_sUnion.2 ⟨s, hs, hps y hy⟩⟩

/-- A polynomial map `k^m → k^n` is continuous for the Zariski topologies. -/
theorem zariski_continuous_of_poly {m n : ℕ} (F : ZariskiSpace m k → ZariskiSpace n k)
    (f : Fin n → MvPolynomial (Fin m) k) (hF : ∀ (y : Fin m → k) j, F y j = eval y (f j)) :
    Continuous F := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s ⟨p, rfl⟩
  refine TopologicalSpace.GenerateOpen.basic _ ⟨bind₁ f p, ?_⟩
  refine Set.ext fun (y : Fin m → k) => ?_
  have hFy : F y = fun j => eval y (f j) := funext (hF y)
  have hev : eval y (bind₁ f p) = eval (F y) p := by
    rw [hFy]
    exact eval₂Hom_bind₁ _ _ _ _
  show eval (F y) p ≠ 0 ↔ eval y (bind₁ f p) ≠ 0
  rw [hev]

/-- Over an infinite field, a Zariski-open subset of the line containing `x` contains a point
other than `x`. -/
theorem zariski_line_exists_ne_of_isOpen [Infinite k] {U : Set (ZariskiSpace 1 k)}
    (hU : IsOpen U) {x : ZariskiSpace 1 k} (hx : x ∈ U) : ∃ y ∈ U, y 0 ≠ x 0 := by
  obtain ⟨p, hp, hpU⟩ := zariski_exists_basic_of_isOpen hU x hx
  have hq : p * (X 0 - C (x 0)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rintro rfl
      simp at hp
    · intro h
      have h1 := congrArg (eval (fun _ => x 0 + 1)) h
      simp at h1
  by_contra hcon
  apply hq
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero, map_mul]
  by_cases hy : eval y p = 0
  · rw [hy, zero_mul]
  · have hy0 : y 0 = x 0 := not_not.1 fun hne => hcon ⟨y, hpU y hy, hne⟩
    simp [hy0]

end Zariski

section Tau1

variable (k : Type u) [Field k]

/-- The image of `(a₀, a₁) ↦ (a₀², 2 a₀ a₁)` is `{b₀ ≠ 0} ∪ {0}`. -/
theorem tau1_range [CharZero k] [IsAlgClosed k] :
    Set.range (fun a : Fin 2 → k => (![a 0 ^ 2, 2 * a 0 * a 1] : ZariskiSpace 2 k)) =
      {b : ZariskiSpace 2 k | b 0 ≠ 0} ∪ {fun _ => (0 : k)} := by
  refine Set.ext fun (b : Fin 2 → k) => ?_
  show (∃ a : Fin 2 → k, (![a 0 ^ 2, 2 * a 0 * a 1] : Fin 2 → k) = b) ↔
    (b 0 ≠ 0 ∨ b = fun _ => (0 : k))
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a 0 = 0
    · right
      funext i
      fin_cases i <;> simp [ha]
    · left
      simpa using ha
  · rintro (hb | rfl)
    · obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (b 0)
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact hb (by simpa using hz)
      refine ⟨![z, b 1 / (2 * z)], ?_⟩
      funext i
      fin_cases i
      · simp [hz, sq]
      · simp
        field_simp
    · exact ⟨fun _ => 0, by funext i; fin_cases i <;> simp⟩

/-- `{b₀ ≠ 0} ∪ {0}` is not Zariski open: an open set containing the origin meets the line
`b₀ = 0` in a point other than the origin. -/
theorem tau1_not_isOpen [Infinite k] :
    ¬ IsOpen ({b : ZariskiSpace 2 k | b 0 ≠ 0} ∪ {fun _ => (0 : k)}) := by
  intro hU
  have hF : @Continuous (ZariskiSpace 1 k) (ZariskiSpace 2 k) _ _
      (fun y : Fin 1 → k => (![0, y 0] : Fin 2 → k)) :=
    zariski_continuous_of_poly _ ![0, X 0] (by intro y j; fin_cases j <;> simp)
  have h0 : (fun _ => (0 : k) : ZariskiSpace 1 k) ∈
      (fun y : Fin 1 → k => (![0, y 0] : Fin 2 → k)) ⁻¹'
        ({b : ZariskiSpace 2 k | b 0 ≠ 0} ∪ {fun _ => (0 : k)}) := by
    refine Or.inr ?_
    show (![0, 0] : Fin 2 → k) = fun _ => 0
    funext j
    fin_cases j <;> rfl
  obtain ⟨y, hyU, hy0⟩ := zariski_line_exists_ne_of_isOpen (hF.isOpen_preimage _ hU) h0
  rcases hyU with h | h
  · exact h rfl
  · have h' : (![0, y 0] : Fin 2 → k) = fun _ => 0 := h
    exact hy0 (by simpa using congrFun h' 1)

end Tau1

theorem arcs_tau1_proof (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    Set.range (fun a : Fin 2 → k => (![a 0 ^ 2, 2 * a 0 * a 1] : ZariskiSpace 2 k)) =
        {b : ZariskiSpace 2 k | b 0 ≠ 0} ∪ {fun _ => (0 : k)} ∧
      ¬ IsOpen ({b : ZariskiSpace 2 k | b 0 ≠ 0} ∪ {fun _ => (0 : k)}) :=
  ⟨tau1_range k, tau1_not_isOpen k⟩

section ArcInf

variable (k : Type u) [Field k]

/-- The zero arc is the square of the zero arc. -/
theorem arcLine_zero_mem_range_sq :
    (fun _ => (0 : k) : ArcLine k) ∈ Set.range (ArcLine.sq (k := k)) :=
  ⟨fun _ => 0, by funext j; simp [ArcLine.sq]⟩

/-- For `c ≠ 0` the arc `c t` is not a square: `a₀² = 0` forces `a₀ = 0`, and then the first
derivative `2 a₀ a₁` of the square vanishes. -/
theorem arcLine_linear_not_mem_range_sq (c : k) (hc : c ≠ 0) :
    ArcLine.linear c ∉ Set.range (ArcLine.sq (k := k)) := by
  rintro ⟨a, ha⟩
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp [ArcLine.sq, ArcLine.linear] at h0
  simp [ArcLine.sq, ArcLine.linear, Finset.sum_range_succ, h0] at h1
  exact hc h1.symm

/-- The arcs `c t` depend continuously on `c`: every truncation is a polynomial map. -/
theorem arcLine_continuous_linear :
    @Continuous (ZariskiSpace 1 k) (ArcLine k) _ _ (fun y : Fin 1 → k => ArcLine.linear (y 0)) := by
  refine continuous_iInf_rng.2 fun n => continuous_induced_rng.2 ?_
  refine zariski_continuous_of_poly _ (fun j => if (j : ℕ) = 1 then X 0 else 0) ?_
  intro y j
  show (if (j : ℕ) = 1 then y 0 else 0) = eval y (if (j : ℕ) = 1 then X 0 else 0)
  split_ifs <;> simp

/-- The image of `ArcLine.sq` is not open: pulled back along `c ↦ c t` it would be a Zariski
open subset of the line containing `0`, hence some `c ≠ 0`. -/
theorem arcLine_range_sq_not_isOpen [CharZero k] : ¬ IsOpen (Set.range (ArcLine.sq (k := k))) := by
  intro hU
  have hlin0 : ArcLine.linear (0 : k) = (fun _ => 0 : ArcLine k) := by
    funext j
    simp [ArcLine.linear]
  have h0 : (fun _ => (0 : k) : ZariskiSpace 1 k) ∈
      (fun y : Fin 1 → k => ArcLine.linear (y 0)) ⁻¹' Set.range (ArcLine.sq (k := k)) := by
    show ArcLine.linear (0 : k) ∈ Set.range (ArcLine.sq (k := k))
    rw [hlin0]
    exact arcLine_zero_mem_range_sq k
  obtain ⟨y, hy, hy0⟩ :=
    zariski_line_exists_ne_of_isOpen ((arcLine_continuous_linear k).isOpen_preimage _ hU) h0
  exact arcLine_linear_not_mem_range_sq k (y 0) hy0 hy

end ArcInf

theorem arcs_inf_proof (k : Type u) [Field k] [CharZero k] :
    (fun _ => (0 : k) : ArcLine k) ∈ Set.range (ArcLine.sq (k := k)) ∧
      (∀ c : k, c ≠ 0 → ArcLine.linear c ∉ Set.range (ArcLine.sq (k := k))) ∧
      ¬ IsOpen (Set.range (ArcLine.sq (k := k))) :=
  ⟨arcLine_zero_mem_range_sq k, arcLine_linear_not_mem_range_sq k,
    arcLine_range_sq_not_isOpen k⟩

end Kolchin
