-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Order
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Definitions

Definitions used in the statements of *Kolchin's catenary conjecture for differential algebraic
varieties*.

* `CommDiffRing m R`: a commutative ring with `m` commuting derivations (paper §1, the set `Δ`).
* `jet I a`: the mixed derivative `∂^I a = ∏ᵢ ∂ᵢ^{Iᵢ} a` (paper §2).
* `DiffPoly m n R`: differential polynomials `R{X₀,…,X_{n-1}}`, i.e. ordinary polynomials in the
  jet symbols `∂^I X_j`; `evalJet x p` is the value of `p` at the point `x`.
* `IsDiffClosed m U`: `U` is differentially closed (existentially closed among differential field
  extensions); `HasDiffTranscendentals m U`: over every countable differential subfield `K` some
  element of `U` is differentially transcendental over `K` (a consequence of the universality of
  the universal differentially closed field, used in paper §§2, 9, 10).
* `KolchinSpace m n U`: affine `n`-space `U^n` with the Kolchin topology, whose closed sets are the
  common zero sets of sets of differential polynomials over `U` (paper §1: a variety is a Kolchin
  closed set). `IsClosed`, `IsIrreducible` are Mathlib's notions for this topology.
* `kdim Z`: differential dimension (differential transcendence degree), the largest number of
  coordinates on which no nonzero differential polynomial in their jets vanishes on all of `Z`.
* `IsKConstructible S`: a finite union of differences of Kolchin closed sets.
* `GenericallyIn S Z`: `S` contains a nonempty relatively open subset of `Z`.
* `ZariskiSpace n U`: `U^n` with the Zariski topology of ordinary polynomials (paper §11).
* `FreeParameterStep`: the output of the paper's own arguments of §§3–8, stated here so that the
  theorems that use it can take it as an explicit hypothesis. It is not assumed anywhere else.
* `OneBlockStep`: the one-block step of §9 (and the first paragraphs of the proof of Theorem A in
  §10), proved from `FreeParameterStep`.
-/

@[expose] public section

namespace Kolchin

universe u v

/-! ## Differential rings and differential polynomials (paper §§1–2) -/

/-- A commutative ring with `m` commuting derivations `der 0, …, der (m-1)` (paper §1: "a fixed
set `Δ` of `m ≥ 1` commuting derivations"). -/
class CommDiffRing (m : ℕ) (R : Type u) [CommRing R] where
  /-- The `i`-th derivation `∂ᵢ`. -/
  der : Fin m → Derivation ℤ R R
  /-- The derivations commute. -/
  der_comm : ∀ (i j : Fin m) (a : R), der i (der j a) = der j (der i a)

variable {m : ℕ}

/-- The mixed derivative `∂^I a = ∏ᵢ ∂ᵢ^{Iᵢ} a` for a multi-index `I ∈ ℕ^m` (paper §2). The
derivations commute, so the order of application does not matter. -/
def jet {R : Type u} [CommRing R] [CommDiffRing m R] (I : Fin m → ℕ) (a : R) : R :=
  (List.finRange m).foldr (fun i b => (⇑(CommDiffRing.der (m := m) (R := R) i))^[I i] b) a

/-- Differential polynomials `R{X₀,…,X_{n-1}}` (paper §2): ordinary polynomials over `R` in the
jet symbols `∂^I X_j`, the symbol `∂^I X_j` being the variable `(j, I)`. -/
abbrev DiffPoly (m n : ℕ) (R : Type u) [CommRing R] : Type u :=
  MvPolynomial (Fin n × (Fin m → ℕ)) R

/-- The value at a point `x ∈ L^n` of a differential ring `L` of a differential polynomial with
coefficients in `R`, the coefficients mapped by `f : R →+* L`: the symbol `∂^I X_j` goes to
`∂^I x_j`. -/
def evalJetAlong {R : Type u} {L : Type v} [CommRing R] [CommRing L] [CommDiffRing m L]
    (f : R →+* L) {n : ℕ} (x : Fin n → L) : DiffPoly m n R →+* L :=
  MvPolynomial.eval₂Hom f (fun w => jet w.2 (x w.1))

/-- The value of a differential polynomial over `R` at a point `x ∈ R^n`. -/
def evalJet {R : Type u} [CommRing R] [CommDiffRing m R] {n : ℕ} (x : Fin n → R) :
    DiffPoly m n R →+* R :=
  evalJetAlong (RingHom.id R) x

/-! ## Differentially closed and universal fields (paper §§1–2) -/

/-- `L` is a differential extension of `U`: through `algebraMap U L` the derivations of `L`
restrict to those of `U`. -/
def IsDiffExtension (m : ℕ) (U : Type u) (L : Type v) [CommRing U] [CommRing L]
    [CommDiffRing m U] [CommDiffRing m L] [Algebra U L] : Prop :=
  ∀ (i : Fin m) (a : U),
    CommDiffRing.der (m := m) i (algebraMap U L a) = algebraMap U L (CommDiffRing.der (m := m) i a)

/-- `U` is differentially closed (paper §1; [FLS, §2], [Mc], [Pi]): every finite system of
differential polynomial equations together with one inequation, with coefficients in `U`, that has a
solution in some differential field extension of `U`, already has a solution in `U`. (A finite
conjunction of inequations is one inequation of the product.) -/
def IsDiffClosed (m : ℕ) (U : Type u) [Field U] [CommDiffRing m U] : Prop :=
  ∀ (L : Type u) [Field L] [CommDiffRing m L] [Algebra U L], IsDiffExtension m U L →
    ∀ (n : ℕ) (eqs : Finset (DiffPoly m n U)) (ineq : DiffPoly m n U),
      (∃ x : Fin n → L, (∀ p ∈ eqs, evalJetAlong (algebraMap U L) x p = 0) ∧
          evalJetAlong (algebraMap U L) x ineq ≠ 0) →
      ∃ x : Fin n → U, (∀ p ∈ eqs, evalJet x p = 0) ∧ evalJet x ineq ≠ 0

/-- A subfield of `U` closed under the derivations. -/
def IsDiffSubfield (m : ℕ) {U : Type u} [Field U] [CommDiffRing m U] (K : Subfield U) : Prop :=
  ∀ (i : Fin m) (a : U), a ∈ K → CommDiffRing.der (m := m) i a ∈ K

/-- Over every countable differential subfield `K` of `U` some element of `U` is differentially
transcendental over `K`: its jets are algebraically independent over `K`. The universal
differentially closed field of the paper has this property (paper §2, "Fields of definition": `U`
contains tuples differentially independent over `K` of any prescribed finite size; used in §§9–10). -/
def HasDiffTranscendentals (m : ℕ) (U : Type u) [Field U] [CommDiffRing m U] : Prop :=
  ∀ K : Subfield U, IsDiffSubfield m K → (K : Set U).Countable →
    ∃ a : U, AlgebraicIndependent K (fun I : Fin m → ℕ => jet (m := m) I a)

/-! ## The Kolchin topology and differential dimension (paper §§1–2) -/

/-- Affine `n`-space `U^n` (type synonym for `Fin n → U`), carrying the Kolchin topology. -/
def KolchinSpace (_m n : ℕ) (U : Type u) : Type u := Fin n → U

/-- The Kolchin topology on `U^n`: generated by the sets where a differential polynomial over `U`
does not vanish. Its closed sets are exactly the common zero sets of sets of differential
polynomials, as `{p ≠ 0} ∩ {q ≠ 0} = {p q ≠ 0}` over a field `U`. -/
instance (m n : ℕ) (U : Type u) [CommRing U] [CommDiffRing m U] :
    TopologicalSpace (KolchinSpace m n U) :=
  TopologicalSpace.generateFrom
    {O | ∃ p : DiffPoly m n U, O = {x : KolchinSpace m n U | evalJet (R := U) (n := n) x p ≠ 0}}

variable {U : Type u} [Field U] [CommDiffRing m U] {n : ℕ}

/-- The coordinates `X_j`, `j ∈ J`, are differentially independent on `Z`: no nonzero
differential polynomial over `U` in their jets vanishes at every point of `Z`. -/
def DiffIndepOn (Z : Set (KolchinSpace m n U)) (J : Finset (Fin n)) : Prop :=
  ∀ p : DiffPoly m n U, p ∈ MvPolynomial.supported U {w | w.1 ∈ J} →
    (∀ x ∈ Z, evalJet (R := U) (n := n) x p = 0) → p = 0

/-- The differential dimension of `Z` (paper §§1–2: differential transcendence degree): the
largest number of coordinates differentially independent on `Z`. For an irreducible closed `Z` this
is the differential transcendence degree over `U` of its generic point (a maximal independent set of
coordinates is a differential transcendence basis, paper §2); for a finite union it is the
largest value on the pieces. -/
noncomputable def kdim (Z : Set (KolchinSpace m n U)) : ℕ :=
  sSup {r | ∃ J : Finset (Fin n), J.card = r ∧ DiffIndepOn Z J}

/-- `S` is constructible for the Kolchin topology: a finite union of differences `Z₁ \ Z₂` of
closed sets (equivalently, a member of the Boolean algebra of sets generated by closed sets). -/
def IsKConstructible (S : Set (KolchinSpace m n U)) : Prop :=
  ∃ l : List (Set (KolchinSpace m n U) × Set (KolchinSpace m n U)),
    (∀ z ∈ l, IsClosed z.1 ∧ IsClosed z.2) ∧ S = ⋃ z ∈ l, z.1 \ z.2

/-- `S` holds generically on `Z`: it contains a nonempty relatively open subset of `Z`. -/
def GenericallyIn {α : Type*} [TopologicalSpace α] (S Z : Set α) : Prop :=
  ∃ O : Set α, IsOpen O ∧ (O ∩ Z).Nonempty ∧ O ∩ Z ⊆ S

/-! ## The one-block step and the output of §§3–8 (the latter used only as an explicit hypothesis) -/

open Ordinal in
/-- The one-block step of the proof of Theorem A (paper §§3–9 with §10, second paragraph of the
proof of Theorem A): for irreducible closed `W ⊆ V'` with `dim W < dim V' = d` such that no
irreducible closed set of dimension `d` other than `V'` lies between them, there are irreducible
closed `Y β`, `0 < β < ω^m`, of dimension `d - 1`, strictly increasing in `β`, each strictly
containing `W` and strictly contained in `V'`. -/
def OneBlockStep (m n : ℕ) (U : Type u) [Field U] [CommDiffRing m U] : Prop :=
  ∀ W V' : Set (KolchinSpace m n U), IsClosed W → IsIrreducible W → IsClosed V' →
    IsIrreducible V' → W ⊆ V' → kdim W < kdim V' →
    (∀ T : Set (KolchinSpace m n U), IsClosed T → IsIrreducible T → W ⊆ T → T ⊆ V' →
      kdim T = kdim V' → T = V') →
    ∃ Y : Ordinal.{0} → Set (KolchinSpace m n U),
      (∀ β, 0 < β → β < ω ^ m → IsClosed (Y β) ∧ IsIrreducible (Y β) ∧
        kdim (Y β) + 1 = kdim V' ∧ W ⊂ Y β ∧ Y β ⊂ V') ∧
      (∀ β γ, 0 < β → β < γ → γ < ω ^ m → Y β ⊂ Y γ)

/-- The output of the paper's §§3–8 used for the one-block step, stated over `U` (Lemma 4.2 with the
minimality of `V`, Proposition 8.1, and the choice of a differential transcendence basis in §2):
for irreducible closed `W ⊆ V` with `dim W < dim V` and no irreducible closed set of dimension
`dim V` other than `V` between them, there are a differential domain `R` over `U` (the ring of the
valuation's integral elements generated by the coordinates and the parameter), a point `x ∈ R^n`
at which every differential polynomial vanishing on `V` vanishes, a parameter `g ∈ R` whose jets are
fractions of differential polynomials in `x`, and coordinates `J` with `|J| + 1 = dim V` such that
the jets of `g` and of the `x_j`, `j ∈ J`, are algebraically independent over `U`; and for every
`w ∈ W` and every `c ∈ U` a `U`-algebra map `R → U` sending the jets of `x` to those of `w` and the
jets of `g` to those of `c` (the residue map, followed by a specialization of the free residue
jets of `g`). -/
def FreeParameterStep (m n : ℕ) (U : Type u) [Field U] [CommDiffRing m U] : Prop :=
  ∀ W V : Set (KolchinSpace m n U), IsClosed W → IsIrreducible W → IsClosed V →
    IsIrreducible V → W ⊆ V → kdim W < kdim V →
    (∀ T : Set (KolchinSpace m n U), IsClosed T → IsIrreducible T → W ⊆ T → T ⊆ V →
      kdim T = kdim V → T = V) →
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : CommDiffRing m R)
      (_ : Algebra U R) (x : Fin n → R) (g : R) (J : Finset (Fin n)),
      IsDiffExtension m U R ∧ J.card + 1 = kdim V ∧
      (∀ p : DiffPoly m n U, (∀ y ∈ V, evalJet (n := n) (R := U) y p = 0) →
        evalJetAlong (algebraMap U R) x p = 0) ∧
      (∀ I : Fin m → ℕ, ∃ p q : DiffPoly m n U,
        evalJetAlong (algebraMap U R) x q ≠ 0 ∧
        evalJetAlong (algebraMap U R) x q * jet I g = evalJetAlong (algebraMap U R) x p) ∧
      AlgebraicIndependent U
        (Sum.elim (fun I : Fin m → ℕ => jet I g)
          (fun w : J × (Fin m → ℕ) => jet w.2 (x w.1.val))) ∧
      ∀ w ∈ W, ∀ c : U, ∃ f : R →ₐ[U] U,
        (∀ j (I : Fin m → ℕ), f (jet I (x j)) = jet I (w j)) ∧
        ∀ I : Fin m → ℕ, f (jet I g) = jet I c

/-! ## Affine algebraic varieties and the Zariski topology (paper §11) -/

/-- Affine `n`-space `k^n` (type synonym for `Fin n → k`), carrying the Zariski topology. -/
def ZariskiSpace (n : ℕ) (k : Type u) : Type u := Fin n → k

/-- The Zariski topology on `k^n`: generated by the sets where an ordinary polynomial does not
vanish. -/
instance (n : ℕ) (k : Type u) [CommRing k] : TopologicalSpace (ZariskiSpace n k) :=
  TopologicalSpace.generateFrom
    {O | ∃ p : MvPolynomial (Fin n) k, O = {x : ZariskiSpace n k | MvPolynomial.eval x p ≠ 0}}

/-! ## Prolongations of the affine line over constants with one derivation (paper §11) -/

/-- The prolongation limit `V_∞ = lim τ_n V` of the affine line `V = 𝔸¹` over constants with one
derivation (paper §11, "Ordinary arcs"): a point is the sequence `(a₀, a₁, a₂, …)` of the
successive derivatives `aⱼ = x^{(j)}` of the coordinate. -/
def ArcLine (k : Type u) : Type u := ℕ → k

/-- The projection `V_∞ → τ_n V = 𝔸^{n+1}` keeping `(a₀, …, a_n)`. -/
def ArcLine.trunc {k : Type u} (n : ℕ) (a : ArcLine k) : ZariskiSpace (n + 1) k :=
  fun j => a j

/-- The inverse-limit Zariski topology on `V_∞`: the coarsest topology making every projection
`V_∞ → τ_n V` continuous for the Zariski topology. -/
instance (k : Type u) [CommRing k] : TopologicalSpace (ArcLine k) :=
  ⨅ n : ℕ, TopologicalSpace.induced (ArcLine.trunc n) inferInstance

/-- The map of prolongations induced by `x ↦ x²`: the `j`-th derivative of `x²` is
`∑ᵢ (j choose i) x^{(i)} x^{(j-i)}` (Leibniz rule). -/
def ArcLine.sq {k : Type u} [CommRing k] (a : ArcLine k) : ArcLine k :=
  fun j => ∑ i ∈ Finset.range (j + 1), (j.choose i : k) * a i * a (j - i)

/-- The arc `c t`: value `0`, first derivative `c`, all higher derivatives `0`. -/
def ArcLine.linear {k : Type u} [CommRing k] (c : k) : ArcLine k :=
  fun j => if j = 1 then c else 0

end Kolchin
