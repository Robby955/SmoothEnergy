# Verification of Theorem 1

The two source modules were compiled on macOS with Lean 4.34.0-rc2, two threads and warnings treated as errors. The build reused the pinned Mathlib dependencies. Lean's kernel replayed each module against its imports. See the [build receipt](build.json), the [main declarations](proof.txt) and the [expanded statements](statements.txt).

## Source replay

Run `bash verify.sh` from the repository root. This uses the versions in `lean-toolchain` and `lake-manifest.json`. GitHub Actions also checks the file hashes before running this script on Linux. You can compare the files with the recorded hashes locally using `shasum -a 256 -c verification/SHA256SUMS`.

The axiom reports for the statements list `propext`, `Classical.choice` and `Quot.sound`. The inclusive prime bound is written out in `StatementAudit.log_squared`. The corresponding Mathlib statement uses the strict cutoff $\lfloor(\log X)^2\rfloor+1$.

## Independent kernel checks

The [export receipt](replay.json) records the four exported declarations, the hashes of the source files, the exporter and each checker, and the result of each check. Lean4Lean reported 29,566 declarations. Nanoda and Lean's default kernel also accepted the export. These runs were separate from GitHub Actions.

To reproduce the additional checks after the source replay, install compatible versions of `lean4export`, `lean4lean`, `nanoda_bin` and `leanchecker` with export support. With those tools on the search path, run from the repository root

```sh
lake env lean4export StatementAudit -- \
  SmoothEnergy.Tree.Rise.mathlib_square_log \
  SmoothEnergy.Tree.Rise.square_log \
  StatementAudit.log_squared \
  StatementAudit.thirteen_over_two_hundred > proof.ndjson
lean4lean --import proof.ndjson
nanoda_bin verification/nanoda.json
leanchecker --from-export proof.ndjson
```

The export uses format 3.1.0. The large proof export and executable binaries are omitted. Hashes identify the artifacts checked in the recorded run. Output bytes can vary across environments.

As a negative control, a copy of the export had the proof term of `SmoothEnergy.Tree.Rise.square_log` replaced by its type. All three programs exited unsuccessfully on that copy. The Lean checkers reported a declaration type mismatch. Lean4Lean also printed an environment-extension panic while reporting the error. Nanoda failed a definitional equality assertion. These diagnostics concern the altered copy only.
