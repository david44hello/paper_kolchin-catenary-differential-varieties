# Kernel axiom audit

Lean reported dependencies for 16 distinct declarations in 16 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Kolchin.arcs_inf` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.arcs_sq_finite_open` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.arcs_tau1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.fls_conj_5_2` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.lemma_3_1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.lemma_4_2` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.sec2_basis_extension` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.sec2_kolchin_noetherian` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.sec2_minimal_prime_differential` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.sec9_lex_order_type` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.sec9_one_block` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.sec9_simultaneous_lifting` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.sec9_tail_add` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.thmA` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.thmA_point` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kolchin.thmB` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
