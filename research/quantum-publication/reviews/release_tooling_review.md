# Final release-tooling integration review

**Date:** 14 December 2026. **Reviewer:** ChatGPT/Codex, internal AI review. **Scope:** Read-only inspection of the six requested diffs against `AGENTS.md`, their calling code, current diagnostic registrations, and current published figure records. This is not independent human review and does not replace the root's combined Lean replay.

## Finding

**No blocker or material concern found in the reviewed changes.** No source edits were made.

### Proof gates

`tools/lean-ci.sh` adds only a default `LEAN_NUM_THREADS=1`, respecting an explicit existing value. It does not change module selection, theorem selection, the pinned toolchain/dependencies, or any verification command. The strict shell settings and pipeline failure propagation remain intact. The sequence still performs the pinned-dependency check, actual project compilation, ordinary checker, compiled axiom audit, and fresh combined replay. The successful-replay marker is still written only after the fresh checker exits successfully. Reducing concurrency therefore preserves every existing proof gate. The reported initial exit 137 and successful limited-concurrency retry are a resource-management event, not a bypass of a failed mathematical check.

### Diagnostic coverage

`verify.py` now compares recomputed report keys with the union of every paper's declared `checks`, while also requiring every diagnostic to have a registered manuscript. This permits a written/formal paper to declare no numerical table without removing any advertised diagnostic. At the inspected snapshot there are 16 papers, 14 distinct declared checks, 14 expected-report entries and 14 top-level diagnostic modules. All four relevant set differences are empty. Exact canonical-record comparison and exact regeneration/comparison of each checked manuscript table remain in place. The Bell table addition selects the two currently declared 64-copy certificate rows and does not suppress any existing table branch.

Five focused regression tests passed: accepting a paper with no numerical claims, rejecting a missing advertised diagnostic, rejecting changed numerical results, rejecting changed tables even with matching numerical records, and rejecting a modified published figure or invalid asset target. These tests write only temporary test fixtures, not repository source files. The full numerical and Lean gates were not rerun by this review because the root is already executing the release sequence.

### Current figure publication

Both figures referenced through `includegraphics` are declared assets. For each, the source bytes, assembled-build copy, published copy, and release-manifest hash agree:

| Figure | SHA-256 |
|---|---|
| `qutrit_werner_comparison.pdf` | `26fa50acb4ea811cfcf3eed112c4085d82fb9280ca16559e59adef6982182e5f` |
| `bell_cost_comparison.pdf` | `13f08d61820d6123bdadc578556de71cabc8d68b32ff4888c4c5dba392eb32b2` |

`copy_assets(..., write=False)` checks the actual published bytes; the resulting asset records are compared with the assembled records and the full release manifest. The modified-figure regression test confirms a mismatch is rejected. The generated-manuscript/evidence workflow remains consistent with the repository instruction to generate publication files from source instead of editing receipts or proof appendices by hand. The added review-text branch correctly labels internal AI review.

## Reviewed diff snapshot

The following hashes identify the reviewed source versions; any subsequent changes need the ordinary final release gates:

- `tools/lean-ci.sh`: `76a69a5ffbc091d5cbc2c3091a7d896f8e3930027a450512890b6bb13b8e5ad1`.
- `verify.py`: `45ddbf257334f6372cea68dbff1a17c82d1acbd6e53d5592364e0cdc2218af08`.
- `tools/papers.py`: `82bb9f0df564bf5dc71a804fd526022e4a1447ce0097d695450cfd66f97126cd`.
- `tools/diagnostics.py`: `3640a35564aa0300b3fd7bbe71c9bad9a31f330c01ef71ae527f8a70e1b775c9`.
- `tests/test_replay.py`: `e2bc8cc8c2476fb035097da24dd1eea291f256d542607e2d04d16176b2f1ad7c`.
- `tests/test_submission.py`: `c6e0ff697932bdcb8af0b93f493ec5a95b19e6a43176c47c0bcc6bb44cde4fba`.
