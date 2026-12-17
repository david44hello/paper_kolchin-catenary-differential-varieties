# Lean proofs: steps of the proof of Kolchin's catenary conjecture for differential algebraic varieties

This folder proves in Lean 4, with Lean's mathematical library, Lemma 3.1 of the paper (a contractive real semivaluation on a local differential domain), Lemma 4.2 given the variations of Lemma 4.1, the chain construction of Section 9 (one block of length `ω^m` from the output of Sections 3–8), the lexicographic order type and the lifting of prime chains of Section 9, the basis theorem of Section 2 (the Kolchin topology is Noetherian) and two further lemmas of Section 2 (minimal primes, and extension of an independent set by coordinates), and the negative answer to the question on prolongation spaces in Section 11 (the map `x ↦ x²`). It assembles, for affine varieties, Theorem A (chains of length `ω^m·(d − e)`), Theorem B (the closedness test on subvarieties of dimension zero) and the weak catenary conjecture of Freitag, León Sánchez and Simmons derived from it, from one stated input: the output of Sections 3–8 of the paper (a free residue parameter; not formalized). Every theorem is proved from Lean's standard axioms and its stated hypotheses.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 16 distinct declarations across 16 mapped rows (4 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
