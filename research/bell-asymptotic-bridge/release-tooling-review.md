# Bounded review-packet tooling: repair and remaining limitation

## Outcome

The generated theorem index had grown beyond its local file-reader cap. The reserved integration change raises only that index cap from 750,000 to 1,500,000 UTF-8 bytes. The current index is 895,059 bytes and its manifest hash matches. The generic file bounds, source hash checks, packet material/wire bounds, model profile, token limits, reservation rules and spending caps are unchanged.

This exposes a separate, valid limitation: the complete Bell-formation review packet now exceeds the fixed external-model packet limits. That packet continues to fail closed. No source was removed, truncated, summarized or newly aliased to make it fit; no model-review or spending limit was increased. A batch containing that complete packet also rejects before a reservation or transport. This is a model-review packing limitation, not a failed Lean proof and not successful Bell packet generation.

The paths `tools/editions.py` and `tests/test_referee_editions.py` were publicly reserved by the coordinator at `b096dd5a3f330158fed3f5fef90eeb276cf5d891` before mutation. No Lean commands were run for this repair.

## Measured sizes

The read-only packet measurements used the existing complete sources, valid manifest hashes, and the unchanged production packet checks. The index cap was initially enlarged only in memory to reveal downstream behavior. No live model call or reservation was made.

| Object or candidate | Material bytes | Serialized request bytes | Outcome |
|---|---:|---:|---|
| Existing complete Bell packet | 683,872 | 752,137 | Rejects |
| Bell claims with existing standard aliases, trial only | 637,874 | 708,289 | Rejects |
| Bell claims with existing extra namespace aliases, trial only | 610,522 | 681,041 | Rejects |
| Fixed per-packet limit | 544,000 | 600,000 | Unchanged |

The complete portable Lean source field alone occupies 407,768 serialized UTF-8 bytes. Both existing claim-compaction trials preserve that source field but remain too large. Neither trial was committed to production.

All other 15 current paper packets pass their existing bounds. The largest is the graph packet at 543,956 material bytes and 597,190 serialized request bytes. These are measurements of the inspected release sources, not a promise that later source growth will fit.

The index repair does not change any packet's contents or size. It permits reading the complete hash-pinned local index so that only the requested claim sections are selected; the independent packet checks then still accept or reject the result.

## Exact changes

`tools/editions.py` changes `MAX_PROOF_INDEX_BYTES` to `1_500_000` and documents the former cap. `checked_text` still verifies the complete file's SHA-256, rejects symlinks and paths outside the public root, and enforces the explicitly selected size limit. Its default 120,000-byte limit is unchanged. The other generic index/input limit remains 500,000 bytes. Manuscript, individual Lean-source, bibliography, diagnostic and reading-record limits remain unchanged.

The regression changes preserve the original security assertions:

- The complete-index fixture now reaches the new exact cap and is explicitly larger than the old cap. It retains an end-of-file claim, verifies successful extraction, rejects a bad hash, rejects one byte over the cap, and verifies that the unrelated 500,000-byte registry limit is unchanged.
- Symlink and root-escape rejections remain tested.
- Hyphenated diagnostic validation now uses a small complete fixture. Its registry, diagnostic and other required files are hash-pinned. Each malformed diagnostic mutation receives a matching updated registry hash, so the exact `Unexpected diagnostic` failure tests the path validator rather than a stale hash. Every previously tested invalid diagnostic string remains covered.
- Complete-source, bibliography, context and scoped-premise checks still run for each of the other 15 papers. The complete Bell packet is explicitly expected to reject with exactly `Packet exceeds public material limit`; arbitrary exceptions or newly oversized unrelated papers are not skipped.
- A new regression checks the actual complete Bell packet, a valid-paper-plus-Bell batch, and `all` in both reserve and review stages. Each must fail with that exact size error before reservation, review execution, HTTPS construction or output.
- The existing material-byte, serialized-byte, Unicode, later-packet, reservation, receipt and model-profile tests are preserved.

The explicit oversized-paper set exists only in the tests. Production packet construction still reads and verifies the requested complete material and applies the same fixed bounds. There is no production allowlist, source omission, automatic extra call, or silent fallback.

## Observed verification

After the index-only repair, `python3 -m unittest discover -s tests` ran 153 tests and reported exactly three errors: the former assumption that all complete sources fit, the diagnostic-validation test's use of the now-oversized Bell manuscript, and the scoped-premise test's use of `packet_list("all")`. All three reached the unchanged material-size rejection.

After the explicit regression updates:

- `python3 -m unittest tests.test_referee_editions tests.test_referee_astra` passed all 26 tests.
- `python3 -m unittest discover -s tests` passed all 154 tests.

The tests' model, ledger and transport interactions are mocked. These results do not assert that a complete Bell external-review request can be sent.

Exact modified-source SHA-256 values:

| File | SHA-256 |
|---|---|
| `tools/editions.py` | `f71eb7c8be4db9858aacb8d6581e5722411018008f20bb2e4963136a932aeba4` |
| `tests/test_referee_editions.py` | `f48cfbce208acf4d69f8160dfc7ab5d100726b51b648c5f77b585f91a6ccc4d1` |

The coordinating agent retains responsibility for the complete release gate, metadata regeneration and the final public source commit. A future complete Bell model review requires a separately designed bounded review workflow; this repair does not authorize or implement one.
