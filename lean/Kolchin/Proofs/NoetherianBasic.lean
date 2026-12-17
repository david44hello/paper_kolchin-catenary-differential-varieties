-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Order.Zorn
public import Mathlib.Order.OrderIsoNat

/-!
# Noetherianity of the Kolchin topology: the semantic reduction

* `jet_add_single`: `∂^{I + eᵢ} a = ∂ᵢ (∂^I a)`.
* `dpoly i`: the `i`-th derivation of `DiffPoly m n U` (on coefficients by `∂ᵢ`, on the jet
  variable `(j, I)` by `(j, I) ↦ (j, I + eᵢ)`), with `evalJet x (dpoly i p) = ∂ᵢ (evalJet x p)`.
* `CharSetProperty`: every prime ideal stable under the `dpoly i` has a finite subset `C` and an
  element `H ∉ P` such that every common zero of `C` where `H` does not vanish is a zero of `P`
  (the conclusion of the theory of characteristic sets, proved in `Kolchin.Proofs.NoetherianCharSet`).
* `noetherianSpace_of_charSetProperty`: the characteristic-set property implies that the Kolchin
  topology is Noetherian (a maximal "bad" ideal is prime and differential; Ritt–Raudenbush).
-/

@[expose] public section

namespace Kolchin

universe u

open MvPolynomial

/-! ## Jets -/

section Jet

variable {m : ℕ} {R : Type u} [CommRing R] [CommDiffRing m R]

private theorem foldr_iterate_add_single (I : Fin m → ℕ) (i : Fin m) (a : R) :
    ∀ L : List (Fin m), L.Nodup →
      L.foldr (fun k b => (⇑(CommDiffRing.der (m := m) (R := R) k))^[(I + Pi.single i 1 : Fin m → ℕ) k] b) a =
        if i ∈ L then CommDiffRing.der (m := m) i
          (L.foldr (fun k b => (⇑(CommDiffRing.der (m := m) (R := R) k))^[I k] b) a)
        else L.foldr (fun k b => (⇑(CommDiffRing.der (m := m) (R := R) k))^[I k] b) a
  | [], _ => by simp
  | k :: L, hL => by
    rw [List.nodup_cons] at hL
    have ih := foldr_iterate_add_single I i a L hL.2
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hk : i = k
    · subst hk
      rw [if_neg hL.1] at ih
      rw [if_pos (Or.inl rfl), ih]
      simp only [Pi.add_apply, Pi.single_eq_same]
      rw [Function.iterate_succ_apply']
    · have hne : (I + Pi.single i 1 : Fin m → ℕ) k = I k := by
        simp [Pi.single_apply, Ne.symm hk]
      rw [hne, ih]
      by_cases hi : i ∈ L
      · rw [if_pos hi, if_pos (Or.inr hi)]
        exact (Function.Commute.iterate_left
          (fun y => CommDiffRing.der_comm (m := m) (R := R) k i y) (I k)) _
      · rw [if_neg hi, if_neg (by tauto)]

/-- `∂^{I + eᵢ} a = ∂ᵢ (∂^I a)`. -/
theorem jet_add_single (I : Fin m → ℕ) (i : Fin m) (a : R) :
    jet (I + Pi.single i 1) a = CommDiffRing.der (m := m) i (jet I a) := by
  unfold jet
  simp only [foldr_iterate_add_single I i a _ (List.nodup_finRange m), List.mem_finRange,
    ↓reduceIte]

end Jet

/-! ## The derivations of `DiffPoly m n U` -/

section Dpoly

variable {m n : ℕ} {U : Type u} [CommRing U] [CommDiffRing m U]

/-- The jet variable `∂ᵢ (∂^I X_j) = ∂^{I + eᵢ} X_j`. -/
def dvar (i : Fin m) (w : Fin n × (Fin m → ℕ)) : Fin n × (Fin m → ℕ) :=
  (w.1, w.2 + Pi.single i 1)

/-- Apply `∂ᵢ` to every coefficient. -/
noncomputable def coeffDer (i : Fin m) (p : DiffPoly m n U) : DiffPoly m n U :=
  ∑ t ∈ p.support, monomial t (CommDiffRing.der (m := m) (R := U) i (p.coeff t))

theorem coeff_coeffDer (i : Fin m) (p : DiffPoly m n U) (t : Fin n × (Fin m → ℕ) →₀ ℕ) :
    (coeffDer i p).coeff t = CommDiffRing.der (m := m) i (p.coeff t) := by
  classical
  rw [coeffDer, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

/-- The `U`-linear part of `dpoly i`: `X_w ↦ X_{dvar i w}`. -/
noncomputable def varDer (i : Fin m) :
    Derivation U (DiffPoly m n U) (DiffPoly m n U) :=
  mkDerivation U (fun w => (X (dvar i w) : DiffPoly m n U))

/-- The `i`-th derivation of the differential polynomial ring. -/
noncomputable def dpoly (i : Fin m) (p : DiffPoly m n U) : DiffPoly m n U :=
  coeffDer i p + varDer i p

theorem coeffDer_add (i : Fin m) (p q : DiffPoly m n U) :
    coeffDer i (p + q) = coeffDer i p + coeffDer i q := by
  ext t; simp [coeff_coeffDer]

theorem coeffDer_C (i : Fin m) (a : U) :
    coeffDer i (C a : DiffPoly m n U) = C (CommDiffRing.der (m := m) i a) := by
  ext t; simp only [coeff_coeffDer, coeff_C]; split_ifs <;> simp

theorem coeffDer_mul_X (i : Fin m) (p : DiffPoly m n U) (w : Fin n × (Fin m → ℕ)) :
    coeffDer i (p * X w) = coeffDer i p * X w := by
  classical
  ext t; simp only [coeff_coeffDer, coeff_mul_X']; split_ifs <;> simp [coeff_coeffDer]

theorem dpoly_add (i : Fin m) (p q : DiffPoly m n U) :
    dpoly i (p + q) = dpoly i p + dpoly i q := by
  simp only [dpoly, coeffDer_add, map_add]; ring

theorem dpoly_C (i : Fin m) (a : U) :
    dpoly i (C a : DiffPoly m n U) = C (CommDiffRing.der (m := m) i a) := by
  simp [dpoly, coeffDer_C, varDer, derivation_C]

theorem dpoly_mul_X (i : Fin m) (p : DiffPoly m n U) (w : Fin n × (Fin m → ℕ)) :
    dpoly i (p * X w) = dpoly i p * X w + p * X (dvar i w) := by
  simp only [dpoly, coeffDer_mul_X, Derivation.leibniz, varDer, mkDerivation_X, smul_eq_mul]
  ring

/-- Evaluation intertwines `dpoly i` with `∂ᵢ`. -/
theorem evalJet_dpoly (i : Fin m) (x : Fin n → U) (p : DiffPoly m n U) :
    evalJet (R := U) x (dpoly i p) = CommDiffRing.der (m := m) i (evalJet (R := U) x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dpoly_C, evalJet, evalJetAlong]
  | add p q hp hq => rw [dpoly_add, map_add, hp, hq, map_add, map_add]
  | mul_X p w hp =>
    rw [dpoly_mul_X, map_add, map_mul, map_mul, hp, map_mul, Derivation.leibniz]
    simp only [evalJet, evalJetAlong, coe_eval₂Hom, eval₂_X, dvar, jet_add_single, smul_eq_mul]
    ring

end Dpoly

/-! ## Zero sets and finite bases -/

section Semantic

variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]

/-- The common zeros in `U^n` of a set of differential polynomials. -/
def zeroLocus (S : Set (DiffPoly m n U)) : Set (KolchinSpace m n U) :=
  {x | ∀ p ∈ S, evalJet (R := U) (n := n) x p = 0}

theorem zeroLocus_anti {S T : Set (DiffPoly m n U)} (h : S ⊆ T) : zeroLocus T ⊆ zeroLocus S :=
  fun _ hx p hp => hx p (h hp)

/-- `S` has a finite subset with the same zeros. -/
def HasFiniteBasis (S : Set (DiffPoly m n U)) : Prop :=
  ∃ F : Finset (DiffPoly m n U), (F : Set (DiffPoly m n U)) ⊆ S ∧ zeroLocus (F : Set _) ⊆ zeroLocus S

/-- Every open set is a union of basic open sets `{p ≠ 0}`. -/
theorem exists_basic_open {O : Set (KolchinSpace m n U)} (hO : IsOpen O) {x : KolchinSpace m n U}
    (hx : x ∈ O) : ∃ q : DiffPoly m n U, evalJet (R := U) (n := n) x q ≠ 0 ∧
      {y : KolchinSpace m n U | evalJet (R := U) (n := n) y q ≠ 0} ⊆ O := by
  change TopologicalSpace.GenerateOpen _ O at hO
  induction hO generalizing x with
  | basic s hs =>
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, hx, subset_rfl⟩
  | univ => exact ⟨1, by simp, Set.subset_univ _⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨p, hp, hps⟩ := ihs hx.1
    obtain ⟨q, hq, hqt⟩ := iht hx.2
    refine ⟨p * q, by simp [hp, hq], fun y hy => ⟨hps ?_, hqt ?_⟩⟩
    · intro h0; apply hy; simp [h0]
    · intro h0; apply hy; simp [h0]
  | sUnion S _ ih =>
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨p, hp, hps⟩ := ih s hs hxs
    exact ⟨p, hp, hps.trans (Set.subset_sUnion_of_mem hs)⟩

/-- If every set of differential polynomials has a finite basis (up to zeros), the Kolchin
topology is Noetherian. -/
theorem noetherianSpace_of_hasFiniteBasis (h : ∀ S : Set (DiffPoly m n U), HasFiniteBasis S) :
    TopologicalSpace.NoetherianSpace (KolchinSpace m n U) := by
  rw [TopologicalSpace.NoetherianSpace, wellFoundedGT_iff_monotone_chain_condition]
  intro a
  let S : Set (DiffPoly m n U) :=
    {p | ∃ k, {x : KolchinSpace m n U | evalJet (R := U) (n := n) x p ≠ 0} ⊆ (a k : Set _)}
  obtain ⟨F, hFS, hFz⟩ := h S
  have hk : ∀ p ∈ F, ∃ k, {x : KolchinSpace m n U | evalJet (R := U) (n := n) x p ≠ 0} ⊆
      (a k : Set _) := fun p hp => hFS hp
  choose! k hk using hk
  refine ⟨F.sup k, fun j hj => le_antisymm (a.monotone hj) ?_⟩
  intro x hx
  obtain ⟨q, hqx, hq⟩ := exists_basic_open (a j).isOpen hx
  have hxS : x ∉ zeroLocus S := fun hz => hqx (hz q ⟨j, hq⟩)
  have hxF : x ∉ zeroLocus (F : Set (DiffPoly m n U)) := fun hz => hxS (hFz hz)
  simp only [zeroLocus, Set.mem_ofPred_eq, Finset.mem_coe, not_forall] at hxF
  obtain ⟨p, hpF, hpx⟩ := hxF
  exact a.monotone (Finset.le_sup hpF) (hk p hpF hpx)

theorem hasFiniteBasis_of_span {S : Set (DiffPoly m n U)}
    (h : HasFiniteBasis (Ideal.span S : Set (DiffPoly m n U))) : HasFiniteBasis S := by
  classical
  obtain ⟨F, hFS, hFz⟩ := h
  have hT : ∀ f ∈ F, ∃ T : Finset (DiffPoly m n U), (T : Set _) ⊆ S ∧
      f ∈ Submodule.span (DiffPoly m n U) (T : Set (DiffPoly m n U)) :=
    fun f hf => Submodule.mem_span_finite_of_mem_span (hFS hf)
  choose! T hTS hfT using hT
  refine ⟨F.biUnion T, by simpa using fun f hf => hTS f hf, ?_⟩
  intro x hx
  apply zeroLocus_anti (Ideal.subset_span (s := S))
  apply hFz
  intro f hf
  have hle : Ideal.span (T f : Set (DiffPoly m n U)) ≤ RingHom.ker (evalJet (R := U) (n := n) x) := by
    rw [Ideal.span_le]
    intro g hg
    exact hx g (Finset.mem_biUnion.2 ⟨f, hf, hg⟩)
  exact hle (hfT f hf)

end Semantic

/-! ## The maximal bad ideal -/

section Maximal

variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]

/-- The conclusion of the theory of characteristic sets, for every prime differential ideal. -/
def CharSetProperty (m n : ℕ) (U : Type u) [Field U] [CommDiffRing m U] : Prop :=
  ∀ P : Ideal (DiffPoly m n U), P.IsPrime → (∀ (i : Fin m), ∀ p ∈ P, dpoly i p ∈ P) →
    ∃ C : Finset (DiffPoly m n U), (C : Set (DiffPoly m n U)) ⊆ P ∧ ∃ H ∉ P,
      ∀ x : Fin n → U, (∀ c ∈ C, evalJet (R := U) x c = 0) → evalJet (R := U) x H ≠ 0 →
        ∀ p ∈ P, evalJet (R := U) x p = 0

private theorem finset_subset_of_chain {c : Set (Ideal (DiffPoly m n U))} (hc : IsChain (· ≤ ·) c)
    {y : Ideal (DiffPoly m n U)} (hy : y ∈ c) (F : Finset (DiffPoly m n U)) :
    (F : Set (DiffPoly m n U)) ⊆ (sSup c : Ideal _) → ∃ J ∈ c, (F : Set (DiffPoly m n U)) ⊆ J := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun _ => ⟨y, hy, by simp⟩
  | insert f F _ ih =>
    intro hsub
    rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
    obtain ⟨J₁, hJ₁, hF⟩ := ih hsub.2
    obtain ⟨J₂, hJ₂, hf⟩ :=
      (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).1 hsub.1
    rcases hc.total hJ₁ hJ₂ with h | h
    · exact ⟨J₂, hJ₂, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hf, hF.trans h⟩⟩
    · exact ⟨J₁, hJ₁, by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨h hf, hF⟩⟩

private theorem exists_maximal_bad (S : Set (DiffPoly m n U))
    (hS : ¬ HasFiniteBasis (Ideal.span S : Set (DiffPoly m n U))) :
    ∃ P : Ideal (DiffPoly m n U), Maximal (fun J : Ideal (DiffPoly m n U) =>
      ¬ HasFiniteBasis (J : Set (DiffPoly m n U))) P := by
  have hch : ∀ c ⊆ {J : Ideal (DiffPoly m n U) | ¬ HasFiniteBasis (J : Set (DiffPoly m n U))},
      IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ {J : Ideal (DiffPoly m n U) |
        ¬ HasFiniteBasis (J : Set (DiffPoly m n U))}, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    rintro ⟨F, hF, hFz⟩
    obtain ⟨J, hJ, hFJ⟩ := finset_subset_of_chain hc hy F hF
    exact hcs hJ ⟨F, hFJ, hFz.trans (zeroLocus_anti (le_sSup hJ))⟩
  obtain ⟨P, -, hP⟩ := zorn_le_nonempty₀ _ hch _ hS
  exact ⟨P, hP⟩

variable {P : Ideal (DiffPoly m n U)}
  (hP : Maximal (fun J : Ideal (DiffPoly m n U) => ¬ HasFiniteBasis (J : Set (DiffPoly m n U))) P)
include hP

/-- Adjoining an element outside a maximal bad ideal. -/
private theorem adjoin_good {h : DiffPoly m n U} (hh : h ∉ P) :
    ∃ G : Finset (DiffPoly m n U), (G : Set (DiffPoly m n U)) ⊆ P ∧ ∀ x : Fin n → U,
      (∀ g ∈ G, evalJet (R := U) x g = 0) → evalJet (R := U) x h = 0 →
        ∀ p ∈ P, evalJet (R := U) x p = 0 := by
  classical
  have hgood : HasFiniteBasis ((P ⊔ Ideal.span {h} : Ideal _) : Set (DiffPoly m n U)) := by
    by_contra hbad
    have hle := hP.2 hbad le_sup_left
    exact hh (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self h)))
  obtain ⟨F, hF, hFz⟩ := hgood
  have hdec : ∀ f ∈ F, ∃ y ∈ P, ∃ a : DiffPoly m n U, y + a * h = f := by
    intro f hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hF hf)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    exact ⟨y, hy, a, rfl⟩
  choose! y hy a ha using hdec
  refine ⟨F.image y, fun g hg => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    exact hy f hf
  intro x hG hx p hp
  have hxF : x ∈ zeroLocus (F : Set (DiffPoly m n U)) := by
    intro f hf
    rw [← ha f hf, map_add, map_mul, hG (y f) (Finset.mem_image_of_mem y hf), hx]
    simp
  exact zeroLocus_anti (fun z hz => (le_sup_left : P ≤ P ⊔ Ideal.span {h}) hz) (hFz hxF) p hp

private theorem good_of_finset {G : Finset (DiffPoly m n U)} (hG : (G : Set (DiffPoly m n U)) ⊆ P)
    (hz : ∀ x : Fin n → U, (∀ g ∈ G, evalJet (R := U) x g = 0) → ∀ p ∈ P,
      evalJet (R := U) x p = 0) : False :=
  hP.1 ⟨G, hG, fun x hx => hz x hx⟩

private theorem ne_top_of_bad : P ≠ ⊤ := by
  rintro rfl
  refine good_of_finset hP (G := {1}) (by simp) ?_
  intro x hx
  have := hx 1 (Finset.mem_singleton_self 1)
  simp at this

private theorem isPrime_of_bad : P.IsPrime := by
  classical
  refine ⟨ne_top_of_bad hP, fun {a b} hab => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨Ga, hGa, hza⟩ := adjoin_good hP hn.1
  obtain ⟨Gb, hGb, hzb⟩ := adjoin_good hP hn.2
  refine good_of_finset hP (G := insert (a * b) (Ga ∪ Gb)) ?_ ?_
  · intro g hg
    simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union] at hg
    rcases hg with rfl | hg | hg
    exacts [hab, hGa hg, hGb hg]
  · intro x hx p hp
    have hab0 : evalJet (R := U) x a * evalJet (R := U) x b = 0 := by
      rw [← map_mul]; exact hx _ (Finset.mem_insert_self _ _)
    rcases mul_eq_zero.1 hab0 with h0 | h0
    · exact hza x (fun g hg => hx g (by simp [hg])) h0 p hp
    · exact hzb x (fun g hg => hx g (by simp [hg])) h0 p hp

private theorem differential_of_bad (i : Fin m) : ∀ p ∈ P, dpoly i p ∈ P := by
  classical
  intro p hp
  by_contra hn
  obtain ⟨G, hG, hz⟩ := adjoin_good hP hn
  refine good_of_finset hP (G := insert p G) ?_ ?_
  · intro g hg
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hg
    rcases hg with rfl | hg
    exacts [hp, hG hg]
  · intro x hx q hq
    have hpx : evalJet (R := U) x p = 0 := hx p (Finset.mem_insert_self _ _)
    exact hz x (fun g hg => hx g (Finset.mem_insert_of_mem hg))
      (by rw [evalJet_dpoly, hpx, map_zero]) q hq

private theorem false_of_bad (hcs : CharSetProperty m n U) : False := by
  classical
  obtain ⟨C, hC, H, hH, hz⟩ := hcs P (isPrime_of_bad hP) (differential_of_bad hP)
  obtain ⟨G, hG, hzG⟩ := adjoin_good hP hH
  refine good_of_finset hP (G := G ∪ C) ?_ ?_
  · simpa using ⟨hG, hC⟩
  · intro x hx p hp
    by_cases hHx : evalJet (R := U) x H = 0
    · exact hzG x (fun g hg => hx g (by simp [hg])) hHx p hp
    · exact hz x (fun c hc => hx c (by simp [hc])) hHx p hp

end Maximal

/-- The theory of characteristic sets implies that the Kolchin topology is Noetherian. -/
theorem noetherianSpace_of_charSetProperty {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]
    (hcs : CharSetProperty m n U) : TopologicalSpace.NoetherianSpace (KolchinSpace m n U) := by
  apply noetherianSpace_of_hasFiniteBasis
  intro S
  apply hasFiniteBasis_of_span
  by_contra hS
  obtain ⟨P, hP⟩ := exists_maximal_bad S hS
  exact false_of_bad hP hcs

end Kolchin
