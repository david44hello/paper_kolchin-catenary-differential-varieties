-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# `x ↦ x²` on the affine line is a finite open map (paper §11, "Ordinary arcs")

* Open: a nonempty Zariski-open subset of `k¹` has finite complement (it contains a basic open
  `{p ≠ 0}` with `p` a nonzero polynomial in one variable); the squaring map is surjective
  (`k` algebraically closed), so the complement of the image of `U` lies in the image of the
  complement of `U`, a finite set; and a subset of `k¹` with finite complement is the basic open
  `{∏ (X₀ - a) ≠ 0}`.
* Finite: `X` is integral over `k[X²]` (root of `T² - X²`), constants are, and integral
  elements form a subring; `k[X]` is of finite type over `k`, hence over `k[X²]`.
-/

@[expose] public section

namespace Kolchin

universe u

open MvPolynomial

section SqFiniteOpen

variable {k : Type u} [Field k]

/-- Every Zariski-open set contains a basic open neighbourhood `{p ≠ 0}` of each of its points
(copy of `zariski_exists_basic_of_isOpen` from `Kolchin.Proofs.Arcs`). -/
private theorem sqfo_exists_basic_of_isOpen {n : ℕ} {U : Set (ZariskiSpace n k)} (hU : IsOpen U) :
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

omit [Field k] in
/-- A point of `k¹` is determined by its coordinate. -/
private theorem sqfo_ext {x y : Fin 1 → k} (h : x 0 = y 0) : x = y :=
  funext fun i => by fin_cases i; exact h

/-- A polynomial in the single variable `X₀`, read as a univariate polynomial. -/
private theorem sqfo_eval_aeval_X (p : MvPolynomial (Fin 1) k) (y : Fin 1 → k) :
    (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) p).eval (y 0) =
      eval y p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, Polynomial.eval_X,
      MvPolynomial.eval_X]

/-- The zero set in `k¹` of a polynomial that does not vanish somewhere is finite. -/
private theorem sqfo_zeroSet_finite {p : MvPolynomial (Fin 1) k} {x : ZariskiSpace 1 k}
    (hx : eval x p ≠ 0) : {y : ZariskiSpace 1 k | eval y p = 0}.Finite := by
  set Q : Polynomial k := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) p
    with hQdef
  have hQ0 : Q ≠ 0 := by
    intro h
    apply hx
    rw [← sqfo_eval_aeval_X p x, ← hQdef, h, Polynomial.eval_zero]
  refine ((Polynomial.finite_setOfPred_isRoot hQ0).preimage
    (f := fun y : ZariskiSpace 1 k => y 0) fun a _ b _ h => sqfo_ext h).subset ?_
  intro y hy
  show Polynomial.IsRoot Q (y 0)
  rw [Polynomial.IsRoot.def, hQdef, sqfo_eval_aeval_X p y]
  exact hy

/-- A nonempty Zariski-open subset of `k¹` has finite complement. -/
private theorem sqfo_compl_finite_of_isOpen {U : Set (ZariskiSpace 1 k)} (hU : IsOpen U)
    {x : ZariskiSpace 1 k} (hx : x ∈ U) : Uᶜ.Finite := by
  obtain ⟨p, hp, hpU⟩ := sqfo_exists_basic_of_isOpen hU x hx
  refine (sqfo_zeroSet_finite hp).subset fun y hy => ?_
  by_contra h
  exact hy (hpU y h)

/-- A subset of `k¹` with finite complement is Zariski open: it is `{∏_{s ∉ V} (X₀ - s₀) ≠ 0}`. -/
private theorem sqfo_isOpen_of_compl_finite {V : Set (ZariskiSpace 1 k)} (hV : Vᶜ.Finite) :
    IsOpen V := by
  classical
  let q : MvPolynomial (Fin 1) k := ∏ s ∈ hV.toFinset, (X 0 - C (s 0))
  have hVq : V = {y : ZariskiSpace 1 k | eval y q ≠ 0} := by
    refine Set.ext fun (y : Fin 1 → k) => ?_
    show y ∈ V ↔ eval y q ≠ 0
    simp only [q, map_prod, map_sub, eval_X, eval_C, Finset.prod_ne_zero_iff,
      sub_ne_zero, Set.Finite.mem_toFinset, Set.mem_compl_iff]
    constructor
    · intro hy s hs h
      obtain rfl : y = s := sqfo_ext h
      exact hs hy
    · intro h
      by_contra hy
      exact h y hy rfl
  rw [hVq]
  exact TopologicalSpace.GenerateOpen.basic _ ⟨q, rfl⟩

/-- Over an algebraically closed field, `x ↦ x²` on `k¹` is surjective. -/
private theorem sqfo_sq_surjective [IsAlgClosed k] :
    Function.Surjective (fun x : ZariskiSpace 1 k => (![x 0 ^ 2] : ZariskiSpace 1 k)) := by
  intro z
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (z 0) (by decide : 0 < 2)
  refine ⟨![r], sqfo_ext ?_⟩
  exact hr

/-- A surjective self-map of `k¹` is Zariski open: a nonempty open set has finite complement,
and the complement of its image lies in the image of its complement. -/
private theorem sqfo_isOpenMap_of_surjective {g : ZariskiSpace 1 k → ZariskiSpace 1 k}
    (hg : Function.Surjective g) : IsOpenMap g := by
  intro U hU
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Set.image_empty]
    exact isOpen_empty
  · apply sqfo_isOpen_of_compl_finite
    refine ((sqfo_compl_finite_of_isOpen hU hx).image g).subset ?_
    intro z hz
    obtain ⟨w, rfl⟩ := hg z
    exact ⟨w, fun hw => hz ⟨w, hw, rfl⟩, rfl⟩

/-- `k[X]` is a finite `k[Y]`-algebra through `Y ↦ X²`. -/
private theorem sqfo_finite :
    (Polynomial.aeval (R := k) (Polynomial.X ^ 2 : Polynomial k)).toRingHom.Finite := by
  set f := (Polynomial.aeval (R := k) (Polynomial.X ^ 2 : Polynomial k)).toRingHom with hf
  have hfC : ∀ a : k, f (Polynomial.C a) = Polynomial.C a := by
    intro a
    simp [f]
  have hX : f.IsIntegralElem Polynomial.X := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (Polynomial.X : Polynomial k),
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [f]
  refine RingHom.IsIntegral.to_finite ?_ ?_
  · intro p
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← hfC a]
      exact f.isIntegralElem_map
    | add p q hp hq => exact RingHom.IsIntegralElem.add f hp hq
    | monomial n a hn =>
      rw [pow_succ, ← mul_assoc]
      exact RingHom.IsIntegralElem.mul f hn hX
  · have hcomp : f.comp (algebraMap k (Polynomial k)) = algebraMap k (Polynomial k) :=
      RingHom.ext fun a => (Polynomial.aeval (R := k) (Polynomial.X ^ 2 : Polynomial k)).commutes a
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (Polynomial k))
    rw [hcomp, RingHom.finiteType_algebraMap]
    infer_instance

end SqFiniteOpen

/-- §11, "Ordinary arcs": `x ↦ x²` on the affine line is a finite open map: it is open for the
Zariski topology, and `k[x]` is a finite module over `k[y]` through `y ↦ x²`. -/
theorem arcs_sq_finite_open_proof (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    IsOpenMap (X := ZariskiSpace 1 k) (Y := ZariskiSpace 1 k) (fun x => ![x 0 ^ 2]) ∧
      (Polynomial.aeval (R := k) (Polynomial.X ^ 2 : Polynomial k)).toRingHom.Finite :=
  ⟨sqfo_isOpenMap_of_surjective sqfo_sq_surjective, sqfo_finite⟩

end Kolchin
