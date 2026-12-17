# Comparing the statements

`Challenge.lean` states the theorems of `lean/Kolchin/Paper/Statements.lean` with their proofs left open. `comparator.json` lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` builds both sides in a sandbox and checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms.

## How to run

1. Make a new folder. Copy into it `Kolchin.lean`, `Kolchin/`, `lean-toolchain` and `lake-manifest.json` from `lean/`, and `Challenge.lean`, `comparator.json` and `lakefile.toml` from this folder.
2. In that folder run

   ```sh
   lake comparator --config=comparator.json
   lake comparator --config=comparator.json --paranoid
   ```

   Each run ends with `Your solution is okay!`. The `--paranoid` run also checks the export with further kernels.

## NanoDa 0.4.32

`comparator.json` enables NanoDa. To select NanoDa 0.4.32 explicitly, put the directory that contains the standalone NanoDa 0.4.32 binary `nanoda_bin` before Lean's toolchain directory on `PATH`, keep `"enable_nanoda": true`, and run the two commands above.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
