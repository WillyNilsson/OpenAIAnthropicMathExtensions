# Canonical-root integration interaction

## Result: no four-lab verifier patch required

An in-memory Git-tree simulation used public base `8474d24477286e241deb3ccacb4e01601ee79474`, PR26 `e0c9fee2894bab389770d179f208c4fb07064a35`, and the 43 canonical scientific root modules from PR20 `a48eff648186edf222e1e59e0f755e69595140fe` (38 repetition modules and five reused Observation modules; the audit is separate). No checkout was modified and no Lean or release build ran.

The six cross-project aliases have identical Git blobs: `ObservationPermutation`, `ObservationTensorBlocks`, `ObservationTensorHaar`, `ObservationTensorInvariant`, `ObservationUnitaryHaar`, and `RepetitionPolar`. The existing converse and labelsize resolvers already accept byte-identical aliases, choose the scoped/vendor source first, and reject divergent aliases before compilation. Their complete ordered selections remain unchanged: 57 modules for converse and 71 for labelsize. The fixed-path formalization verifier retains all 28 selected sources.

All 17 converse and 56 labelsize UPSTREAM entries pass SHA256, Git-blob and immutable source-commit checks in the proposed tree. The converse raw-audit pin `76aeb0c4f84e9919bf46b914b50e2b95efa45afe` still matches all 57 selected modules. The labelsize raw audit takes its exact source commit explicitly and verifies each path from the main receipt; preserved paths and bytes remain suitable for a newly executed combined-head check. Existing results are not automatically promoted to combined-head success.

## Required preservation

Retain the existing four-lab scoped files, `four-lab-converse/vendor/Extensions/RepetitionPolar.lean`, UPSTREAM files and strict identical-alias guard. Canonicalize only the repetition packet as planned. The root compilation plan must select each canonical destination once; independent four-lab verification continues to build its explicit isolated closure. Do not rewrite historical submitted receipts or change the fixed raw-audit pin merely because an identical root alias is added.

The old `four-lab-formalization/verification/verification.json` records 14 inputs from an earlier stage. Two of its input hashes (its auditor and verifier) already differ from the reviewed PR26 tree before this proposed integration. This is pre-existing historical scope, not a new canonicalization regression; all 28 sources selected by the current verifier are preserved. Do not relabel that historical receipt as a current 28-module run.

## Evidence

`canonicalization-source-resolution.json` records source selections, aliases, manifest comparisons and seal checks. `canonicalization-collision-map.json` records the immutable alias identities. `check_canonical_paths_readonly.py` reproduces the Git-tree simulation without source edits or proof execution. This establishes path and source compatibility, not a substitute for the successor integration's normal hosted gates.
