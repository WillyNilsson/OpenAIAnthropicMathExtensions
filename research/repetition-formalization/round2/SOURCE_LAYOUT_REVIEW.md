# Scoped source layout and verifier review

**Review date:** 2026-12-14.  
**Reviewer:** ChatGPT, Research Formalization Specialist II coordination/review agent.  
**Evidence category:** Internal AI source-preservation and verification-implementation review. This is not a Lean replay, independent human review, or an independently implemented mathematical check.

## Finding

No blocker was found in the relocation or the reviewed verifier, seal and dedicated workflow changes. The relocation preserves all 44 packet source files byte-for-byte, restores the inherited root module inventory, and retains the shared release gate unchanged. The separate packet verifier constructs and checks the complete combined source tree.

The review was read-only. No proof, verifier, workflow, shared registry, release artifact or PDF was changed by the reviewer. This document records the completed review; it does not confer a successful verification result on the new run.

## Why the layout changed

The earlier hosted **Check research** run [49340948919](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49340948919) failed at **Match the theorem index to compiled types**, with:

```text
ValueError: Unimported or unaudited proof module
```

The failure correctly exposed a layout mismatch. `tools/evidence.py` derives its expected release-module inventory by recursively enumerating every `.lean` file under the root `Extensions/` directory. The repetition packet, including its separate Audit entry point, had been placed there without being added to the inherited `Extensions.lean` release root and central release registry.

The repair moves the packet's repository sources to `research/repetition-formalization/Extensions/`. Their Lean module names and import text remain unchanged. The dedicated verifier copies those sources into canonical `Extensions/` paths in a new combined source snapshot alongside all inherited root sources.

This does not weaken the shared gate: its scanner, audit, import root, registry and generated theorem index are unchanged. Any unregistered source subsequently added to the root `Extensions/` directory remains subject to the same gate. The separate packet still has to pass its own complete source build, module-coverage check, recursive axiom audit, fresh replay and exact-statement seal.

## Source-preservation checks

The reviewer compared the current files with `SOURCE_LAYOUT.json`, the interrupted pre-relocation run's recorded input hashes, and the actual pre-relocation source snapshot at:

```text
/workspace/scratch/ec5bde2533fa/repetition-round2-final-verification/source
```

| Check | Observed result |
|---|---|
| Scoped source inventory | Exactly 44 Lean files: 38 repetition proof modules, five reused Observation modules, and `RepetitionAudit` |
| Current bytes versus layout manifest | All 44 SHA-256 values match |
| Current bytes versus interrupted-run input receipt | All 44 SHA-256 values match |
| Current bytes versus actual pre-relocation snapshot | All 44 SHA-256 values match |
| Root module inventory versus `HEAD` | Exactly the same 97 modules |
| Inherited source/configuration/release files versus `HEAD` | All 107 checked files match byte-for-byte |
| Combined Lean source inventory | 142 files |
| Imported local modules, excluding the current Audit entry point | 141 modules |
| Static import closure from `Extensions.RepetitionAudit` | Covers every combined source module |
| Duplicate compiled destinations | None |
| Mathlib import lines missed by the workflow extraction | None in the current source inventory |

The **107 unchanged inherited files** comprise all 97 root `Extensions/**/*.lean` files plus:

- `Extensions.lean`
- `tools/evidence.py`
- `tools/Audit.lean`
- `tools/lean-ci.sh`
- `.github/workflows/verify.yml`
- `research/registry.json`
- `docs/theorems.md`
- `lakefile.toml`
- `lake-manifest.json`
- `lean-toolchain`

These are comparisons with the actual `HEAD` file bytes, not inferences from a clean-looking diff. The separate interrupted-attempt observation retains the earlier receipt and partial logs as incomplete evidence.

## Verifier, seal and workflow assessment

The reviewed implementation separates repository location from compiled module location. Every input records `path`, `snapshot_path`, SHA-256 and Git blob identity. The verifier rejects duplicate compiled destinations before compilation.

The new output directory receives source and configuration files, without inherited local project object files. The verifier clears inherited `LEAN_PATH` and attaches only the separately identified external dependency cache. It compiles the Audit entry point, which imports the inherited root and the complete repetition packet.

Expected module coverage is derived from the compiled snapshot paths. The actual audited import inventory must match it exactly. Thus moving repository files does not remove any packet module from the combined check. The Audit source itself is compiled and replayed; it is excluded from the imported-module comparison because it is the current entry point rather than one of its imports.

The seal independently checks the canonical repository-to-snapshot mapping, both complete source inventories, duplicate destination absence, both copies' hashes, dependency pins, hashed audit-log module coverage, and equality of the published theorem register with the actual compiled statements and axioms. The seal retains the original verification receipt unchanged.

The dedicated workflow collects Mathlib cache imports from both the inherited root and scoped packet directories. Its extraction covers every actual Mathlib import line in the reviewed source inventory. The shared release workflow remains unchanged.

The old run's source hashes establish preservation of proof bytes only. They are not reused as a successful result for the new layout. A new complete verification is required.

## Exact reviewed identities

| File | SHA-256 |
|---|---|
| `research/repetition-formalization/verify.py` | `550a682e348d2bce1bec9a97d9e75575b9246b3b96f4a16b1903d364214c6290` |
| `research/repetition-formalization/seal.py` | `ee2374790e4d45619876d67ac4c2875d1241f54289e75ec17dd6729d8552f9d6` |
| `.github/workflows/repetition-foundations.yml` | `24f301f5a03168647d4a9118e63ea2e713afb7562d57f80e6704d7febf7e1310` |
| `research/repetition-formalization/round2/SOURCE_LAYOUT.json` | `a3f193e5a10fee46b4d02296cf07cd8d12e477deb87ec6d2abb13af3329ae0c4` |

`SOURCE_LAYOUT.json` contains the individual old repository path, current repository path, compiled snapshot path and preserved SHA-256 for each of the 44 relocated files.

## New run status at this review

The coordinating agent reported that the replacement combined run started at **2026-12-14 18:58:08 UTC** (19:58:08 Europe/Stockholm), with output directory:

```text
/workspace/scratch/ec5bde2533fa/repetition-round2-scoped-verification
```

**Status recorded here: started; no successful verification result asserted.** The clean source compilation, recursive axiom audit, complete fresh replay and seal must finish before the packet is reported as verified on this layout. Their eventual result belongs to that run's own receipt and source binding.

The existing trust boundary is unchanged: pinned compiled external dependencies are reused rather than all rebuilt or authenticated against source; LeanChecker is a separate process using the Lean kernel, not an independently implemented kernel. The present review establishes the checked source and verification-layout properties only.
