# Completed round-two verification

The proof/configuration inputs at source commit [`19d94001873ab44b8525d5d090843b60299c9afa`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/19d94001873ab44b8525d5d090843b60299c9afa), tree `e4b3fcf7a045769847951d01769ffbb74cdaff38`, passed the final isolated-source verification. The original receipt was completed at **2026-12-14 19:24:43 UTC** and is preserved unchanged.

| Stage | Result | Seconds |
| --- | --- | ---: |
| Clean combined local-source build | Passed | 339.723 |
| Complete local import coverage and recursive declaration axiom audit | Passed | 11.644 |
| Full imported-closure fresh Lean-kernel replay | Passed | 823.096 |
| Post-run source, dependency and evidence seal | Passed | Recorded separately in `seal.json` |

The source inventory contains **145 proof/configuration inputs**, including **142 Lean source files**. The audit reports **141 imported local modules**, with the Audit entry point compiled separately. It inspected **5,473 local declarations**, including private and generated declarations, and reported **1,788 public theorem records**. The repetition packet accounts for **753** of those records: **106** retained foundation statements and **647** statements added in 32 round-two modules. The five unchanged Observation modules contribute **71** reused public records and retain their original provenance. These are inventory counts, not numbers of independent scientific discoveries.

## Records

- `verification.json` is the original completed receipt, including commands, durations, hashes, exact dependency revisions, complete input mapping and module coverage.
- `seal.json` is the separate successful post-run check of both source copies, canonical path mapping, all nine dependency pins, hashed logs, the compiled register and `../claims.json`.
- `source-binding.json` binds every input and the verification scripts/workflow to the observed immutable public source tree. All 145 inputs and three supporting files match.
- `theorems.json` contains the 753 exact exported names, compiler-rendered types and recursive axiom lists. The supplemental explicit flagship export in the parent directory retains all implicit arguments, including the different copy-index types hidden by the normal pretty printer.
- `compile.txt.gz` and `axioms.txt.gz` preserve the complete raw logs without truncation; `log-archive.json` records both compressed and decompressed hashes.
- `fresh-kernel.txt`, `toolchain.txt` and `SUCCESS.txt` are copied byte-for-byte from the completed run.
- The parent directory contains the 153-test repository receipt, semantic reviews, source-layout review and interrupted-attempt records. Incomplete attempts are kept separately and are not counted as successful evidence.

## Reproduction

From the repository root, with the pinned dependency cache available:

```sh
python3 research/repetition-formalization/verify.py --output build/repetition-verified
python3 research/repetition-formalization/seal.py --verification build/repetition-verified
```

Use a new or empty output directory, and run the seal only after the verifier succeeds. Both commands accept `--deps-root`. The original root and isolated packet sources are copied into one fresh compilation tree; destination collisions are rejected. A new run creates its own source snapshot. The large local build directory is not included in this archive.

Only `propext`, `Classical.choice` and `Quot.sound` occur as recursive axioms. Locked compiled external dependencies are reused; their sources are not all rebuilt or their object cache authenticated against source revisions. LeanChecker's fresh replay omits unsafe and partial implementation constants. The replay uses Lean's kernel in a separate process, not an independently implemented kernel. Internal AI reviews and successful checks do not establish novelty or independent human peer review.

## Hosted reproduction

The same source passed the separate GitHub [PR run 49370517945](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49370517945) and [branch run 49370497603](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49370497603). The PR runner reports 205.755 seconds for the clean build, 5.923 seconds for the recursive audit, 513.962 seconds for fresh replay, and a passed seal matching 145 inputs, nine pins and 753 theorem records. `hosted-proof.json` records the exact source and outcomes; `hosted-proof-job.log` preserves the complete decoded job log and its recorded hash. This uses the same pinned Lean kernel on a separate runner.

The normal [full research workflow 49370517930](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49370517930) also passed every job on this source. `hosted-research.json` preserves the completed job/step outcomes, including the previously failing theorem-index gate, release hashes and freshly typeset manuscript checks.
