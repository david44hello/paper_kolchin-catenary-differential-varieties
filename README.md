# Kolchin's Catenary Conjecture Proved for Every Differential Variety

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/UBOPR.MSPZN  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25566185  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25322313  
**Hexagon:** https://hexagonmath.org/2612.03681  

## Summary

We prove Kolchin's catenary conjecture in characteristic zero for every finite number `m >= 1` of commuting derivations: through every point (or irreducible subvariety of differential dimension `e < d`) of an irreducible differential algebraic variety of differential dimension `d`, there is a strictly increasing chain of irreducible differential subvarieties of ordinal length `ω^m · d` (respectively `ω^m · (d − e)`). We also establish the conjectured zero-dimensional closedness criterion of Freitag, León Sánchez, and Simmons for differential completeness, and prove that every finite dominant morphism of irreducible affine algebraic varieties with normal target is Kolchin open.

## Repository Contents

- `paper/kolchin_catenary_differential_varieties_v2.pdf` — Frozen `v2` manuscript PDF (16 pages).
- `paper/kolchin_catenary_differential_varieties_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_kolchin-catenary-differential-varieties/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_kolchin-catenary-differential-varieties/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kolchin-catenary-differential-varieties/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 10 of 16 checked statements are proved unconditionally (the Noetherian Kolchin topology, minimal differential prime, and differential transcendence basis extension results of Section 2, Lemma 3.1, the lexicographic order type, tail closure, and simultaneous differential-prime lifting results of Section 9, and the three arc-space and prolongation-space statements of Section 11), and 6 (Lemma 4.2, the Section 9 one-block chain construction, and affine forms of Theorem A, Theorem A through a point, the first sentence of Theorem B, and the weak catenary conjecture of Freitag–León Sánchez–Simmons) are proved from unformalized results of this paper (the variations of Lemma 4.1 for Lemma 4.2, and the residue-parameter output of Sections 3–8 for the five block and affine geometric statements), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem C, Theorem B for projective varieties, Theorem A for quasiprojective varieties, Lemma 4.1, Theorem 5.1, Proposition 8.1, and Lemmas 11.1 and 11.2 are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 12:40:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
