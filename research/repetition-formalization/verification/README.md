# Verification evidence for the repetition foundations

This directory records the exact finite-matrix checkpoint at source commit
`74e818eebaff252e0b3a43f116f5782aa0da1e73`. The general positive-operator tensor
theorem and the operational parallel-repetition law remain open formalization
targets. Read the actual theorem statements in `theorems.json` or `../claims.json`.

## Evidence chain

- `verification.json` is the original unedited three-stage receipt: clean local
  source build, recursive declaration/axiom audit, and fresh kernel replay.
- `seal.json` independently rechecks source and evidence integrity after that
  run. It is an evidence-binding check, not an independent mathematical verifier.
- `source-binding.json` matches every recorded proof/configuration input to its
  Git blob in the observed public source tree. The local checkout HEAD in the
  raw receipt is the starting commit because publication used the GitHub
  connector; it is not the final proof source version. The complete input hashes
  and this tree comparison bind the checked code to the public source commit.
- `theorems.json` lists the 106 new compiled public theorem declarations with
  full types and recursive axiom dependencies. The audit inspects private and
  generated declarations before selecting this public register.
- `compile.txt.gz` and `axioms.txt.gz` preserve the complete original logs with
  deterministic gzip compression. `log-archive.json` gives the compressed and
  uncompressed hashes. For example, `gzip -dc axioms.txt.gz | sha256sum` should
  reproduce the corresponding raw log hash in `verification.json`.
- `fresh-kernel.txt`, `toolchain.txt`, and `SUCCESS.txt` are copied without edits.
- `repository-tests.txt` is the existing repository test-suite result. These
  tests check repository tooling; they are separate from mathematical proof
  verification.

## What the proof checks mean

All 105 local Lean modules were copied into a new source directory and built
without reusing local project object files. The combined audit inspected 4,125
local declarations and reported 1,070 public theorems, including the 106 new
declarations. It rejects recursive axiom dependencies outside `propext`,
`Classical.choice`, and `Quot.sound`.

The fresh replay starts from an empty environment and passes proof declarations
from the combined import closure through the Lean kernel in a separate process.
LeanChecker intentionally skips unsafe and partial implementation constants.
The raw receipt's phrase "entire combined import closure" describes this proof
replay scope, not a check of every executable implementation constant.

The kernel is Lean's kernel, not an independently implemented verifier. External
compiled dependencies are reused. All nine dependency source revisions and their
tracked-source cleanliness were checked before the run and again when sealing;
the cached external object files were not rebuilt or authenticated against those
source revisions. The exact Lean version and package revisions are in the receipt.

Neither these checks nor the separate AI semantic review establishes novelty,
human expert review, or completion of any theorem outside the recorded types.
The supervisor remains responsible for integration and external publication.

## Reproduce from a fresh checkout

Use the pinned `lean-toolchain` and `lake-manifest.json`, obtain the locked
external dependency cache, and run from the repository root:

```sh
python3 research/repetition-formalization/verify.py --output build/repetition-verified
python3 research/repetition-formalization/seal.py --verification build/repetition-verified
```

The output directory must be new. For a different existing dependency cache,
both scripts accept `--deps-root`. The dedicated
`.github/workflows/repetition-foundations.yml` runs the same checks and uploads
its own evidence. Hosted workflow outcomes must be read at their exact commit;
a pending run is not a passed result.
