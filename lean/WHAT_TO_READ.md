# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), parts of the paper *Kolchin's catenary conjecture for differential algebraic varieties*, among them the basis theorem of Section 2 and the chain construction of Section 9, and assembles its Theorems A and B, for affine varieties, from one explicitly stated input: the output of the paper's Sections 3–8. Every theorem is proved from Lean's standard axioms and its stated hypotheses.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or what is outside the formalization. The definitions are in [Kolchin/Defs/Basic.lean](Kolchin/Defs/Basic.lean) and [Kolchin/Defs/JetOrder.lean](Kolchin/Defs/JetOrder.lean), and the statements in [Kolchin/Paper/Statements.lean](Kolchin/Paper/Statements.lean).

## The setting in Lean

- `CommDiffRing m R`: a commutative ring with `m` commuting derivations `∂₀, …, ∂_{m-1}`. `jet I a` is the mixed derivative `∂^I a` for a multi-index `I ∈ ℕ^m`.
- `DiffPoly m n R`: differential polynomials in `n` indeterminates, as ordinary polynomials in the symbols `∂^I X_j`; `evalJet x p` is the value of `p` at a point `x ∈ R^n`.
- `IsDiffClosed m U`: every finite system of differential polynomial equations with one inequation over `U` that has a solution in a differential field extension of `U` has a solution in `U`.
- `HasDiffTranscendentals m U`: over every countable differential subfield `K` of `U` some element of `U` has jets algebraically independent over `K`. The universal differentially closed field of the paper has this property.
- `KolchinSpace m n U`: `U^n` with the Kolchin topology, whose closed sets are the common zero sets of sets of differential polynomials over `U`. Closed and irreducible sets are Mathlib's `IsClosed` and `IsIrreducible` for this topology.
- `kdim Z`: the differential dimension, the largest number of coordinates such that no nonzero differential polynomial in their jets vanishes on all of `Z`.
- `IsKConstructible S`: `S` is a finite union of differences of closed sets.
- `ZariskiSpace n k`: `k^n` with the Zariski topology. `ArcLine k`: the prolongation limit of the affine line over constants with one derivation, a point being the sequence of successive derivatives, with the inverse-limit Zariski topology; `ArcLine.sq` is the map induced by `x ↦ x²`.

## Proved

Each summary below inherits every hypothesis of its Lean theorem; the statements in [Kolchin/Paper/Statements.lean](Kolchin/Paper/Statements.lean) are the exact claims. The four geometric theorems (`thmA`, `thmA_point`, `thmB`, `fls_conj_5_2`) are stated over a field `U` of characteristic zero with `m > 0` commuting derivations that satisfies `IsDiffClosed` and `HasDiffTranscendentals`, and are deductions from the input described in the next section.

- `thmA` (Theorem A, affine): for irreducible closed `W ⊆ V` with `kdim W < kdim V`, a strictly increasing family of irreducible closed sets indexed by the ordinals up to `ω^m·(kdim V − kdim W)`, from `W` to `V`.
- `thmA_point` (Theorem A through a point, [FLS, Problem 5.1]): the same from a point of `V` when `kdim V > 0`, of length `ω^m·kdim V`.
- `thmB` (Theorem B, first sentence, affine): a constructible set is closed if and only if its trace on every irreducible closed set of dimension zero is closed.
- `fls_conj_5_2` (the weak catenary conjecture, [FLS, Conjecture 5.2]): a nonempty closed `W` of dimension zero in an irreducible closed `V` of positive dimension meets an irreducible closed `Z ⊆ V`, `Z ≠ V`, of dimension zero that also meets `V \ W`.
- `lemma_3_1` (Lemma 3.1): for a local differential domain containing `ℚ` whose maximal ideal `𝔪` is differential and a nonzero `h ∈ 𝔪`, a contractive semivaluation with values in `[0, ∞]` and `w(h) = 1`, with `{w = ∞} ⊊ {w > 0} ⊆ 𝔪`; its support and center are differential prime ideals.
- `lemma_4_2` (Lemma 4.2, given the variations of Lemma 4.1): in the coordinate ring of the smaller differential prime, a contractive real valuation, trivial on the base field, with all coordinates integral and a nonzero center inside `Q`, so that the residue relation ideal `R` satisfies `P ⊊ R ⊆ Q`. The minimality hypothesis is that no nonzero differential prime strictly below `Q` keeps the basis coordinates differentially independent, which the paper's hypothesis implies.
- `sec2_kolchin_noetherian` (Section 2, the basis theorem of Ritt and Raudenbush): over a field of characteristic zero with `m` commuting derivations, the Kolchin topology on `U^n` is Noetherian.
- `sec2_minimal_prime_differential` (Section 2): over `ℚ`, a minimal prime over an ideal stable under a derivation is stable under it.
- `sec2_basis_extension` (Section 2): over a differential field `K` of characteristic zero, if `d > 0` elements `x₁, …, x_d` are differentially independent over `K` and `g` is differentially transcendental over `K`, one can choose `d − 1` of the `x_i` which together with `g` are differentially independent over `K`.
- `sec9_one_block` (Section 9, with the first paragraphs of the proof of Theorem A in Section 10): from the output of Sections 3–8 (`FreeParameterStep`, below), between an irreducible closed `W` and a minimal irreducible closed `V ⊇ W` of larger dimension, an entire block of irreducible closed sets of dimension `dim V − 1`, indexed by `0 < β < ω^m`, strictly increasing and strictly between `W` and `V` (`OneBlockStep`).
- `sec9_lex_order_type`, `sec9_tail_add` (Section 9): the lexicographic order on `ℕ^m` has order type `ω^m`; tails are closed under adding multi-indices.
- `sec9_simultaneous_lifting` (Section 9): given a prime `Q` upstairs and a well-ordered strictly decreasing chain of differential primes downstairs, each contained in the contraction of `Q`, the chain lifts inside `Q` along a flat map with going down and compatible derivations over `ℚ`; each lift is a differential prime, minimal over the extended ideal, and contracts exactly to the prescribed prime.
- `arcs_sq_finite_open`, `arcs_tau1`, `arcs_inf` (Section 11, [FLS, Question 5.14]): over an algebraically closed field of characteristic zero, `x ↦ x²` is a finite open map of the affine line, and at level `τ₁` its image is `{b₀ ≠ 0} ∪ {(0, 0)}`, not open; over any field of characteristic zero, on the prolongation limit its image contains the zero arc, misses every arc `c t` with `c ≠ 0`, and is not open.

## What the assembled theorems take as given

- `FreeParameterStep m n U`: the output of the paper's Sections 3–8 (Lemma 4.2 with the minimality of `V`, Proposition 8.1 and a differential transcendence basis as in Section 2), stated over `U`: for irreducible closed `W ⊆ V` with `dim W < dim V` and `V` minimal of its dimension above `W`, a differential domain `R` over `U`, a point `x` of `V` over `R`, a parameter `g` whose jets are fractions in the jets of `x`, coordinates `J` with `|J| + 1 = dim V` such that the jets of `g` and of `x_j`, `j ∈ J`, are algebraically independent over `U`, and for every `w ∈ W` and `c ∈ U` a `U`-algebra map `R → U` sending the jets of `x` to those of `w` and the jets of `g` to those of `c`. Not formalized here. Used by all four geometric theorems (through `sec9_one_block`).

## Where the Lean proofs take another route

- Theorem B: the printed proof obtains an equal-dimension witness of non-closedness from Lemma 3.1, Proposition 8.1 and Section 9, and then reduces it to dimension zero by a change of parameters. The Lean proof uses only the block of Section 9 (`sec9_one_block`) and the Noetherian property (`sec2_kolchin_noetherian`). A minimal closed set on which the trace is not closed is irreducible. The component, through a missed point, of the complement of a relatively open part of the trace has no irreducible set strictly between it and the minimal set, so the block of Section 9 forces equal dimensions. If that dimension is positive, slicing both sets at one coordinate equal to a differentially transcendental value over a countable field of definition gives a smaller closed set on which the trace is not closed; the density on the slice comes from a flat base change of the coordinate ring and the existential closedness of `U`. So the minimal set has dimension zero.
- Lemma 3.1: the Lean proof starts from a valuation ring dominating the local ring and rational cuts, applies the Taylor Gauss construction one derivation at a time, and takes an ultrafilter limit of the normalized values.
- Lemma 4.2: the Lean proof starts from Lemma 3.1 at `Q` and takes a directed infimum of Taylor deformations along the coefficient derivations of the variations; the support of the limit is stable under them, which forces the basis to stay independent, so by minimality the support is zero. The printed proof uses the sum of the variations and the series (2).
- Section 9 lifting: well-founded recursion with going down, instead of compactness of the constructible topology.
- Section 9 block: the Lean proof does not lift primes. For each lexicographic tail it takes the common zero set in `V` of the polynomial identities satisfied by a base change of the parameter ring that sends the tail's jets of `g` to those of an element `c` differentially transcendental over a countable field of definition; it chooses components containing `W` by well-founded recursion (the closure of the union of the earlier components at limits), separates consecutive members by the cleared equation of a removed jet, and bounds the dimensions from below by regularity in the base change and from above by the minimality of `V`.

## Outside the formalization

Theorem C ([FLS, Question 5.13]), Theorem B's completeness criterion for projective varieties ([FLS, Conjecture 5.3]), Theorem A for quasiprojective varieties, and Lemma 4.1, Theorem 5.1, Proposition 8.1 (whose joint output with Lemma 4.2 is `FreeParameterStep`), Lemmas 11.1 and 11.2. See [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How the release was checked

The proofs use Lean 4.35.0 and Mathlib v4.35.0. The command in [README.md](README.md) builds every proof, checks the hashes of the frozen statement files and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). The verifier compared the definitions and statements with the paper before reading the proof bodies. The full export of all safe declarations (every declaration except compiler-generated `_unsafe_rec` code helpers) was replayed independently, and all seven checker runs passed: Lean's kernel in its default and paranoid modes, lean4lean, con-leche, con-ron, and NanoDa (the version bundled with the comparator and the standalone NanoDa 0.4.32, two runs of one implementation). `lake comparator` accepted all sixteen statements of [comparator/Challenge.lean](../comparator/Challenge.lean) in its standard and `--paranoid` modes, permitting only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
