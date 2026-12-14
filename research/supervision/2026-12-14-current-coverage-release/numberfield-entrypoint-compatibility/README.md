# Historical certXiv entrypoint compatibility

**Decision:** retain the passing Palomar candidate on its immutable branch and
preserve main's historical certXiv edition for now. PR3 is mechanically ready
for Palomar intake, but is not a compatible replacement for the root's current
certXiv entrypoint.

The check used exact candidate
[`fc599c42de45557e85a7e7ad2586474305258a93`](https://github.com/WillyNilsson/isometric-unit-lattices-lean/commit/fc599c42de45557e85a7e7ad2586474305258a93),
tree `9313a260ebe72ba9c5a551d226411c168cd1b04b`, and historical main
`ad39df948305206ca9cd7bf2187e1293854faf50`. No Lean build was run and no
candidate file was changed.

## Observed behavior

[`certxiv.json`](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/fc599c42de45557e85a7e7ad2586474305258a93/certxiv.json#L2)
still selects `verify_submission.py`. That script first checks the unchanged
`SUBMISSION_SHA256SUMS`, then calls the historical `audit.py`.

The actual read-only command
`python3 -I -S -B verify_submission.py` exits **1**, immediately reporting:

```text
Source digest mismatch: ExplicitTarget.lean
```

The independently executed `python3 -B audit.py` likewise exits **1** with
`FAIL ExplicitTarget.lean`. Consequently, on a host with the selected toolchain
available, [`replay.sh`](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/fc599c42de45557e85a7e7ad2586474305258a93/replay.sh#L8)
stops at its source audit on line 8, before downloading caches or building Lean.
Its final `sha256sum -c Inputs.sha256` would also fail, but is not reached.

| Manifest | Historical main matches | Migrated candidate matches |
|---|---:|---:|
| `SUBMISSION_SHA256SUMS` | 64 / 64 | 39 / 64 |
| `Inputs.sha256` | 31 / 31 | 7 / 31 |

The mismatches are expected new-edition changes: 21 visibility-migrated Lean
files, the three toolchain/Lake inputs, and README in the larger submission
manifest. They do not indicate failed mathematics or invalidate the passing
new Palomar workflow.

Updating hashes alone would be insufficient. The historical
[`audit.py`](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/fc599c42de45557e85a7e7ad2586474305258a93/audit.py#L28)
also requires exactly 24 authored modules and Lean 4.34.1. The new edition has
26 authored modules and Lean 4.35.0, with a deliberately separate Challenge
hole that must be distinguished from the closed Solution. Those checks need
an explicit new-edition entrypoint, not weakened historical evidence.

## Consequence for main and prior venue editions

Merging PR3 as-is would make a **future certXiv run that resolves main and uses
its advertised root configuration fail the finite entrypoint**. This conclusion
is about executable repository behavior; it does not predict a venue's policy
or imply that an existing public record silently follows main.

Already pinned historical certXiv source commits remain unchanged and their
receipts are unaffected. Main at `ad39df9...` remains internally consistent with
both historical checksum manifests. The exact Palomar candidate already has
its own valid structure, source build, axiom audit, fresh replay and independent
kernel preflight.

A later merge can be prepared as a distinct source edition by supplying a
current certXiv finite-check entrypoint and manifests, documenting its replay
commands, preserving the historical checks and commits, and verifying that new
entrypoint. That migration is outside this check and was not performed on the
passing candidate.

`compatibility.json` contains every mismatched path and both command results;
the two command logs preserve the observed output.
