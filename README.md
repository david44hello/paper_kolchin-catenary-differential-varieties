# Kolchin's Catenary Conjecture Proved for Every Differential Variety

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Kolchin's Catenary Conjecture Proved for Every Differential Variety*.

## Summary

We prove Kolchin's catenary conjecture in characteristic zero for every finite number `m >= 1` of commuting derivations: through every point of an irreducible differential algebraic variety of differential dimension `d` (with no regularity hypothesis) there is a strictly increasing chain of irreducible differential subvarieties of ordinal length `ω^m · d` ending at the variety, and from any irreducible subvariety of differential dimension `e < d` the length `ω^m · (d - e)` is attained. We also prove that a Kolchin constructible set is closed if its intersection with every differential-dimension-zero subvariety is closed there (yielding the conjectured differential completeness criterion of Freitag, León Sánchez, and Simmons), and prove that every finite dominant morphism of irreducible affine algebraic varieties with normal target is Kolchin open.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/kolchin_catenary_differential_varieties_v1.pdf` | Frozen `v1` manuscript PDF (16 pages) |
| `paper/kolchin_catenary_differential_varieties.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`Kolchin`, `10` unconditional `PROVED` + `6` conditional `PROVED GIVEN` = `16` mapped declarations across `47` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`10` unconditional `PROVED` + `6` conditional `PROVED GIVEN` = `16` mapped declarations, `0` custom axioms; Theorem C and Sections 3–8 deformation machinery kept in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, checked with `lake comparator` using `nanoda 0.4.32`) Lemma 3.1, the Noetherian property of the Kolchin topology (Section 2), the Section 9 construction of a chain of length `ω^m` from a residue parameter, and the negative answer for prolongation spaces in Section 11, and for affine varieties derive Theorem A, the first assertion of Theorem B, and the weak catenary conjecture `[FLS, Conjecture 5.2]` from one explicit hypothesis (`FreeParameterStep`, the residue parameter from Sections 3–8). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
