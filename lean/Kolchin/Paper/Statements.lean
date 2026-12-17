-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Kolchin.Defs.JetOrder
public import Kolchin.Proofs.LexOrder
public import Kolchin.Proofs.DifferentialPrimes
public import Kolchin.Proofs.Concat
public import Kolchin.Proofs.Chains
public import Kolchin.Proofs.Closedness
public import Kolchin.Proofs.Lemma31
public import Kolchin.Proofs.Arcs
public import Kolchin.Proofs.SqFiniteOpen
public import Kolchin.Proofs.Block
public import Kolchin.Proofs.Deformation
public import Kolchin.Proofs.Exchange
public import Kolchin.Proofs.Noetherian

/-!
# Statements

One theorem per formalized claim of *Kolchin's catenary conjecture for differential algebraic
varieties*. Each docstring names the claim of the paper.

Scope. The varieties are affine: Kolchin closed subsets of `U^n`. The output of the paper's own
§§3–8 (Lemmas 4.1, 4.2, Theorem 5.1, Proposition 8.1: a free residue parameter) enters the assembled
theorems as the explicit hypothesis `FreeParameterStep` (definition in `Kolchin.Defs.Basic`); the
one-block step of §9 is proved from it (`sec9_one_block`), and the Noetherian property of the
Kolchin topology (the basis theorem of §2) is proved (`sec2_kolchin_noetherian`).
-/

@[expose] public section

namespace Kolchin

open Ordinal

universe u

/-! ## §2 and §9: jets, tails, minimal primes, lifting of prime chains -/

/-- §9: "Use the lexicographic order on `ℕ^m`, first coordinate most significant. Its order type is
`ω^m`." -/
theorem sec9_lex_order_type (m : ℕ) : typeLT (Lex (Fin m → ℕ)) = ω ^ m :=
  lex_type m

/-- §9: "Each tail is closed under adding any multi-index." -/
theorem sec9_tail_add {m : ℕ} (I J K : Fin m → ℕ) (h : toLex I ≤ toLex J) :
    toLex I ≤ toLex (J + K) :=
  lex_tail_add I J K h

/-- §2, the basis theorem (Ritt–Raudenbush; [Ko]): over a field `U` of characteristic zero with `m`
commuting derivations, closed sets of the Kolchin topology on `U^n` have finite descriptions, so the
topology is Noetherian ("This contradiction proves the ascending chain condition. Thus over `𝒰` closed
sets have finite descriptions"). -/
theorem sec2_kolchin_noetherian (m n : ℕ) (U : Type u) [Field U] [CharZero U] [CommDiffRing m U] :
    TopologicalSpace.NoetherianSpace (KolchinSpace m n U) :=
  kolchin_noetherian_proof m n U

/-- §2: "Any minimal prime is differential": over `ℚ`, a minimal prime over an ideal stable under
a derivation is stable under it. -/
theorem sec2_minimal_prime_differential {S : Type*} [CommRing S] [Algebra ℚ S] {I p : Ideal S}
    (D : Derivation ℚ S S) (hI : ∀ x ∈ I, D x ∈ I) (hp : p ∈ I.minimalPrimes) :
    ∀ x ∈ p, D x ∈ p :=
  differential_minimal_prime D hI hp

/-- §2, "the possibility of extending an independent coordinate subset by other coordinates" (the
basis exchange for differential transcendence over a differential field `K`, as used in §9): if
`x₁, …, x_d` (`d > 0`) are differentially independent over `K` and `g` is differentially
transcendental over `K`, then `g` together with `d - 1` of the `x_i` is differentially independent
over `K`. -/
theorem sec2_basis_extension {m d : ℕ} {K F : Type u} [Field K] [Field F] [CharZero K] [CharZero F]
    [CommDiffRing m K] [CommDiffRing m F] [Algebra K F]
    (hK : IsDiffExtension m K F) (hd : 0 < d) (x : Fin d → F) (g : F)
    (hx : AlgebraicIndependent K
      (fun w : Fin d × (Fin m → ℕ) => jet w.2 (x w.1)))
    (hg : AlgebraicIndependent K (fun I : Fin m → ℕ => jet I g)) :
    ∃ J : Finset (Fin d), J.card + 1 = d ∧
      AlgebraicIndependent K
        (Sum.elim (fun I : Fin m → ℕ => jet I g)
          (fun w : J × (Fin m → ℕ) => jet w.2 (x w.1.val))) :=
  exchange_proof hK hd x g hx hg

/-- §9, "Simultaneous lifting": along a flat extension with going down, a well-ordered strictly
decreasing family of differential primes below a prime `Q` lifts to a strictly decreasing family of
differential primes below `Q`, each minimal over the extended ideal and contracting exactly to the
given prime. -/
theorem sec9_simultaneous_lifting {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] [Module.Flat R S] [Algebra ℚ R] [Algebra ℚ S]
    {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    {κ : Type*} (d : κ → Derivation ℚ R R) (D : κ → Derivation ℚ S S)
    (hcomm : ∀ j x, D j (algebraMap R S x) = algebraMap R S (d j x))
    (J : ι → Ideal R) (hJ : ∀ i, (J i).IsPrime) (hdesc : StrictAnti J)
    (hd : ∀ i j x, x ∈ J i → d j x ∈ J i)
    (Q : Ideal S) (hQ : Q.IsPrime) (hbound : ∀ i, J i ≤ Q.under R) :
    ∃ P : ι → Ideal S, StrictAnti P ∧ ∀ i, P i ≤ Q ∧
      P i ∈ ((J i).map (algebraMap R S)).minimalPrimes ∧ (P i).under R = J i ∧
      (P i).IsPrime ∧ ∀ j x, x ∈ P i → D j x ∈ P i :=
  lift_differential_chain d D hcomm J hJ hdesc hd Q hQ hbound

/-- §9 with the first paragraphs of the proof of Theorem A in §10, "Ground parameters and prime
chains": from the output of §§3–8 (a free residue parameter) one obtains, between an irreducible
closed `W` and a minimal irreducible closed `V ⊇ W` of larger dimension, an entire block of
irreducible closed sets of dimension `dim V - 1` indexed by `0 < β < ω^m`, strictly increasing,
strictly between `W` and `V`. -/
theorem sec9_one_block {m n : ℕ} {U : Type u} [Field U] [CharZero U] [CommDiffRing m U]
    (hm : 0 < m) (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U)
    (hF : FreeParameterStep m n U) : OneBlockStep m n U :=
  oneBlockStep_of_freeParameterStep hm hU hUniv (kolchin_noetherian_proof m n U) hF

/-! ## §3: a real valuation from a local differential ring -/

/-- Lemma 3.1: for a local differential domain `(A, 𝔪)` containing `ℚ` with differential maximal
ideal and `0 ≠ h ∈ 𝔪`, there is a contractive real semivaluation `w` on `A` with values in `[0, ∞]`
and `w(h) = 1`, with `{w = ∞} ⊊ {w > 0} ⊆ 𝔪`; in particular its support `{w = ∞}` and its center
`{w > 0}` are differential prime ideals. -/
theorem lemma_3_1 {m : ℕ} {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℚ A]
    [CommDiffRing m A]
    (hmax : ∀ (i : Fin m) (a : A), a ∈ IsLocalRing.maximalIdeal A →
      CommDiffRing.der (m := m) i a ∈ IsLocalRing.maximalIdeal A)
    (h : A) (h0 : h ≠ 0) (hh : h ∈ IsLocalRing.maximalIdeal A) :
    ∃ w : AddValuation A ENNReal,
      (∀ (i : Fin m) (a : A), w a ≤ w (CommDiffRing.der (m := m) i a)) ∧ w h = 1 ∧
      {a | w a = ⊤} ⊂ {a | 0 < w a} ∧ {a | 0 < w a} ⊆ IsLocalRing.maximalIdeal A ∧
      ∃ P Q : Ideal A, P.IsPrime ∧ Q.IsPrime ∧ (∀ x, x ∈ P ↔ w x = ⊤) ∧
        (∀ x, x ∈ Q ↔ 0 < w x) ∧
        (∀ (i : Fin m) (x : A), x ∈ P → CommDiffRing.der (m := m) i x ∈ P) ∧
        (∀ (i : Fin m) (x : A), x ∈ Q → CommDiffRing.der (m := m) i x ∈ Q) :=
  lemma_3_1_full_proof hmax h h0 hh

/-! ## §4: deformation with free inputs -/

/-- Lemma 4.2, in the coordinate ring `A` of the smaller differential prime (a differential domain over
`K`), given the variations of Lemma 4.1: if `Q` is a nonzero differential prime of `A` such that every
differential prime strictly below `Q` on which the basis coordinates `x` stay differentially
independent is zero (this follows from the paper's hypothesis that no differential prime of the same
dimension lies strictly between), and for each basis coordinate `x k` there is a variation (the
coefficient derivations `E I` of a `K`-derivation `a ↦ ∑_I E I a ∂^I u` commuting with the
derivations, killing the other basis coordinates and nonzero on `x k`), then `A` has a contractive
real valuation (support zero; values in `[0, ∞)` on nonzero elements, so all coordinates are
integral), trivial on `K`, whose center is a nonzero ideal contained in `Q`: the residue relation ideal
`R` satisfies `P ⊊ R ⊆ Q`. -/
theorem lemma_4_2 {m d : ℕ} {K A : Type u} [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [CommDiffRing m A]
    (x : Fin d → A) (Q : Ideal A) (hQ : Q.IsPrime) (hne : Q ≠ ⊥)
    (hd : ∀ i a, a ∈ Q → CommDiffRing.der (m := m) i a ∈ Q)
    (hmin : ∀ P : Ideal A, P.IsPrime → P < Q →
      (∀ i a, a ∈ P → CommDiffRing.der (m := m) i a ∈ P) →
      (∀ p : DiffPoly m d K, evalJetAlong (algebraMap K A) x p ∈ P → p = 0) → P = ⊥)
    (hvar : ∀ k : Fin d, ∃ E : (Fin m → ℕ) → Derivation ℤ A A,
      (∀ I a, E I (algebraMap K A a) = 0) ∧
      (∀ I i a, E I (CommDiffRing.der (m := m) i a) =
        CommDiffRing.der (m := m) i (E I a) +
        if I i = 0 then 0 else E (Function.update I i (I i - 1)) a) ∧
      (∀ I j, j ≠ k → E I (x j) = 0) ∧
      {I | E I (x k) ≠ 0}.Finite ∧ ∃ I, E I (x k) ≠ 0) :
    ∃ w : AddValuation A ENNReal,
      (∀ a, w a = ⊤ ↔ a = 0) ∧
      (∀ i a, w a ≤ w (CommDiffRing.der (m := m) i a)) ∧
      (∀ a : K, a ≠ 0 → w (algebraMap K A a) = 0) ∧
      (∀ a, 0 < w a → a ∈ Q) ∧ (∃ a, a ≠ 0 ∧ 0 < w a) :=
  lemma_4_2_proof x Q hQ hne hd hmin hvar

/-! ## §§1, 10: Theorem A (chains) -/

variable {m : ℕ} {U : Type u} [Field U] [CharZero U] [CommDiffRing m U]

/-- Theorem A (affine varieties): for irreducible closed differential subvarieties `W ⊆ V` of
dimensions `e < d` there are irreducible closed `V_α`, `0 ≤ α ≤ ω^m·(d - e)`, with `V₀ = W`, final
member `V`, and `V_α ⊊ V_β` whenever `α < β`. Proved from the output of the paper's §§3–8
(`FreeParameterStep`). -/
theorem thmA (hm : 0 < m) (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U) {n : ℕ}
    (hF : FreeParameterStep m n U)
    (W V : Set (KolchinSpace m n U)) (hWc : IsClosed W) (hWi : IsIrreducible W)
    (hVc : IsClosed V) (hVi : IsIrreducible V) (hWV : W ⊆ V) (hd : kdim W < kdim V) :
    ∃ C : Ordinal.{0} → Set (KolchinSpace m n U),
      C 0 = W ∧ C (ω ^ m * ↑(kdim V - kdim W)) = V ∧
      (∀ a ≤ ω ^ m * ↑(kdim V - kdim W), IsClosed (C a) ∧ IsIrreducible (C a)) ∧
      (∀ a b, a < b → b ≤ ω ^ m * ↑(kdim V - kdim W) → C a ⊂ C b) :=
  thmA_proof hm hU hUniv (kolchin_noetherian_proof m n U) (oneBlockStep_of_freeParameterStep hm hU hUniv (kolchin_noetherian_proof m n U) hF) W V hWc hWi hVc hVi hWV hd

/-- Theorem A through a point ([FLS, Problem 5.1]; paper §1): through every point `x` of an
irreducible closed differential variety `V` of dimension `d > 0` there is a strictly increasing chain
of irreducible closed subvarieties of length `ω^m·d` starting at `{x}` and ending at `V`. -/
theorem thmA_point (hm : 0 < m) (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U)
    {n : ℕ} (hF : FreeParameterStep m n U) (V : Set (KolchinSpace m n U)) (hVc : IsClosed V)
    (hVi : IsIrreducible V) (hd : 0 < kdim V) (x : KolchinSpace m n U) (hx : x ∈ V) :
    ∃ C : Ordinal.{0} → Set (KolchinSpace m n U),
      C 0 = {x} ∧ C (ω ^ m * ↑(kdim V)) = V ∧
      (∀ a ≤ ω ^ m * ↑(kdim V), IsClosed (C a) ∧ IsIrreducible (C a)) ∧
      (∀ a b, a < b → b ≤ ω ^ m * ↑(kdim V) → C a ⊂ C b) :=
  thmA_point_proof hm hU hUniv (kolchin_noetherian_proof m n U) (oneBlockStep_of_freeParameterStep hm hU hUniv (kolchin_noetherian_proof m n U) hF) V hVc hVi hd x hx

/-! ## §10: Theorem B (closedness test) and [FLS, Conjecture 5.2] -/

/-- Theorem B, first sentence (affine `U^n`): a Kolchin constructible set is closed if and only if
its trace on each irreducible closed differential subvariety of dimension zero is closed there.
Proved from the output of the paper's §§3–8 (`FreeParameterStep`). -/
theorem thmB (hm : 0 < m) (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U) {n : ℕ}
    (hF : FreeParameterStep m n U)
    (S : Set (KolchinSpace m n U)) (hS : IsKConstructible S) :
    IsClosed S ↔ ∀ Z : Set (KolchinSpace m n U), IsClosed Z → IsIrreducible Z → kdim Z = 0 →
      IsClosed (S ∩ Z) :=
  thmB_proof hm hU hUniv (kolchin_noetherian_proof m n U) (oneBlockStep_of_freeParameterStep hm hU hUniv (kolchin_noetherian_proof m n U) hF) S hS

/-- [FLS, Conjecture 5.2] (paper §10, after the proof of Theorem B): for a nonempty closed set `W`
of dimension zero in an irreducible closed differential variety `V` of positive dimension, some
irreducible closed `Z ⊆ V`, `Z ≠ V`, of dimension zero meets both `W` and `V \ W`. -/
theorem fls_conj_5_2 (hm : 0 < m) (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U)
    {n : ℕ} (hF : FreeParameterStep m n U)
    (V W : Set (KolchinSpace m n U)) (hVc : IsClosed V) (hVi : IsIrreducible V)
    (hVd : 0 < kdim V) (hWc : IsClosed W) (hWne : W.Nonempty) (hWV : W ⊆ V) (hWd : kdim W = 0) :
    ∃ Z : Set (KolchinSpace m n U), IsClosed Z ∧ IsIrreducible Z ∧ Z ⊆ V ∧ Z ≠ V ∧ kdim Z = 0 ∧
      (Z ∩ W).Nonempty ∧ (Z \ W).Nonempty :=
  fls_conj_5_2_proof hm hU hUniv (kolchin_noetherian_proof m n U) (oneBlockStep_of_freeParameterStep hm hU hUniv (kolchin_noetherian_proof m n U) hF) V W hVc hVi hVd hWc hWne hWV hWd

/-! ## §11: ordinary arcs and [FLS, Question 5.14] -/

/-- §11, "Ordinary arcs": at level `τ₁` the map induced by `x ↦ x²`, `(a₀, a₁) ↦ (a₀², 2a₀a₁)`, has
image `{b₀ ≠ 0} ∪ {(0, 0)}`, which is not Zariski open (over an algebraically closed field of
characteristic zero). -/
theorem arcs_tau1 (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    Set.range (fun a : Fin 2 → k => (![a 0 ^ 2, 2 * a 0 * a 1] : ZariskiSpace 2 k)) =
        {b : ZariskiSpace 2 k | b 0 ≠ 0} ∪ {fun _ => (0 : k)} ∧
      ¬ IsOpen ({b : ZariskiSpace 2 k | b 0 ≠ 0} ∪ {fun _ => (0 : k)}) :=
  arcs_tau1_proof k

/-- §11, "Ordinary arcs": `x ↦ x²` on the affine line is a finite open map (the hypotheses of
[FLS, Question 5.14] with `d = dim 𝔸¹ = 1`): it is open for the Zariski topology, and `k[x]` is a
finite module over `k[y]` through `y ↦ x²`. -/
theorem arcs_sq_finite_open (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    IsOpenMap (X := ZariskiSpace 1 k) (Y := ZariskiSpace 1 k) (fun x => ![x 0 ^ 2]) ∧
      (Polynomial.aeval (R := k) (Polynomial.X ^ 2 : Polynomial k)).toRingHom.Finite :=
  arcs_sq_finite_open_proof k

/-- §11, "Ordinary arcs" ([FLS, Question 5.14], negative answer): on the prolongation limit
`V_∞ = lim τ_n 𝔸¹` over constants with one derivation, with the inverse-limit Zariski topology, the
image of the map induced by `x ↦ x²` contains the zero arc, misses every arc `c t` with `c ≠ 0`, and
is not open. -/
theorem arcs_inf (k : Type u) [Field k] [CharZero k] :
    (fun _ => (0 : k) : ArcLine k) ∈ Set.range (ArcLine.sq (k := k)) ∧
      (∀ c : k, c ≠ 0 → ArcLine.linear c ∉ Set.range (ArcLine.sq (k := k))) ∧
      ¬ IsOpen (Set.range (ArcLine.sq (k := k))) :=
  arcs_inf_proof k

end Kolchin
