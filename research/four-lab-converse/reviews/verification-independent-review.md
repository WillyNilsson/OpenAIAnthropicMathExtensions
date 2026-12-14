# Independent verification-infrastructure review

**Reviewed proof source:** `76aeb0c4f84e9919bf46b914b50e2b95efa45afe` (PR24).
**Review date:** 2026-12-14.
**Reviewer:** preparation/operations specialist, independently from the author
of the frozen verifier. The supplemental raw scanner described below was
written by this reviewer and independently reviewed by the coded-core specialist.

## Conclusion and evidence status

I found no functional gap in the frozen verifier's success/failure logic for
the reviewed source closure under its stated trust boundary and normal Python
execution. Its claim is a strict rebuild of the local proof sources, an
environment axiom audit, and a separate fresh replay by the same Lean kernel.
It does not claim an independently implemented kernel or authentication of
external compiled caches from their source checkouts.

This document reviews that implementation. It does **not** declare the main
local or hosted replay successful. When inspected, the main local receipt
reported 57 successful strict compilations, including the combined audit, and
still had `result: running`; its fresh replay was pending. A final success claim
must be taken from the completed main receipt and corresponding logs.

The supplemental direct-body scan has separately executed successfully under
the strict Lean flags: 1,899 project roots, 58,313 reachable declarations, and
exactly `Classical.choice`, `Quot.sound`, and `propext`. The coded-core reviewer
independently reconciled those roots with the original audit, including every
one of its 875 displayed theorem records. The final hash-binding run also
passed, exit 0 in 142.569 seconds, with all source and compiled-input guards
intact. Its separate receipt recorded the main verifier as `running` both
before and after this supplemental check; it does not change that result.

## Frozen files and source closure

The following working-file bytes matched the named public commit exactly:

| File | SHA256 |
| --- | --- |
| `verify.py` | `c665100cf8f18bb3107e37dd00bb8b91bca287fd0df0ac420fac7d022014bec5` |
| `Extensions/ObservationConverseAudit.lean` | `04b452d44024faaa05904daea55b22d9f8e67754a81dda4f6a60d2be341e7fb0` |
| Repository workflow `.github/workflows/four-lab-converse.yml` | `ef9083e5b027c6b359656eb75ce4fc6cfe3b05f5a783c80a2d63f84f701c4854` |
| `UPSTREAM.json` | `f9ac81ff35252a211e09cd5b65b70b8426323ec9c7646b0a2570d3d97ead653a` |
| Repository `lean-toolchain` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` |
| Repository `lake-manifest.json` | `44a1f2b149ec3d23d86deaf58a6564976ca92ac5909127fa2d6f27e92b955e60` |

Except for the explicitly repository-level entries, paths are relative to
`research/four-lab-converse`.

I independently called the read-only source resolver and compared **all 57
resolved local source files**, not only these infrastructure files, with the
public proof commit. Every comparison matched. The resolver also identified
56 direct Mathlib import roots. All import lines in this particular closure
use the syntax the resolver recognizes. Its line-based parser should not be
treated as a general parser for arbitrary future Lean import syntax.

`verify.py` resolves the combined audit's transitive local imports from five
explicit source directories. It rejects missing modules, cycles, and divergent
duplicate module aliases. Identical aliases are permitted. It copies each
resolved source into an isolated snapshot and builds each local module in
dependency order. The new output directory must be empty; its `LEAN_PATH`
starts with that output and then contains only the locked external dependency
library directories. Previous project output directories are not inherited.

Every compile uses `autoImplicit=false` and `warningAsError=true`. Recorded
source hashes and snapshot hashes are checked again after replay. The audit's
actual imported `Extensions` module set must equal the resolved dependency set
excluding the audit itself, so the module coverage claim is checked against
the loaded Lean environment as well as against the source parser.

## Axiom coverage and the supplemental direct-body audit

The frozen audit enumerates `constNames` for every imported `Extensions`
module. It rejects project-owned axiom declarations and inspects axiom
dependencies before applying any public-theorem display filter. Thus private
and generated declarations contribute to the inspected count even when they
are omitted from the public theorem report. The audit's own command code is
not one of its imported proof modules. The supplemental import confirmed
that the frozen audit module contributes no additional declarations.

The pinned implementation of `Lean.collectAxioms` in
`Lean/Util/CollectAxioms.lean` traverses type/value dependencies but uses
exported precomputed axiom lists for imported declarations. The frozen audit
therefore provides Lean's recursive axiom report; it does not independently
reconstruct every imported axiom closure from raw bodies. Fresh kernel replay
checks bodies separately, but it does not impose this three-name axiom
allowlist: a well-formed axiom is an acceptable kernel declaration.

At the supervisor's request, a separate `verification-extra/RawAxiomAudit.lean`
was added without changing any frozen file. It walks actual `ConstantInfo`
types and definition/theorem/opaque values, with an explicit expression
visitor. It includes projection-parent names, primitive literal types,
inductive constructors, constructor parents, recursor rules and mutual-block
names. It rejects missing constants and free/metavariable expressions. It
does not consult exported axiom metadata or skip unsafe/partial declarations.
A single visited set computes the global reachable union, avoiding incomplete
per-root caches in cyclic dependency graphs. The actual successful run reached
no unsafe or partial declarations. Quotient primitives are explicitly reported.

The separate runner binds every local source to the frozen commit and original
snapshot, requires the original successful compile stages, and hashes each
local compiled import before and after the raw scan. It compares all 57 module
names with the main receipt and validates the printed root count. The separate
independent review reconciled the full root lists and all 875 theorem/module
pairs against the original audit. This strengthens the allowlist evidence
beyond the original metadata-based audit. It remains an executable inspection
whose implementation and Lean runtime are trusted, not a proved graph-auditing
algorithm or an independently implemented kernel. External compiled
definitions are still not authenticated from their source checkouts.

Supplemental source identities are:

| File | SHA256 |
| --- | --- |
| `verification-extra/RawAxiomAudit.lean` | `1e2b75507f02b223279641b30a8b1ddbfc773162187ba3d195ce871bdb7de15c` |
| `verification-extra/run_raw_audit.py` | `b70513e201de6d142453dacc2c132109f2096a06dd93134ad3bf55a4f0a258f1` |
| Successful canonical scan log (identical to development log) | `43008d54bbec312270bc27778efa2766a4e9f7cb3882d7f74fa058e968efe26a` |
| Canonical supplemental `verification.json` | `3289b9025b5d47ee8e87b59b8135eef4ca1b6700bd22457a5c10bc6f8f9a2a60` |

The canonical supplemental receipt/log are under
`build/raw-axiom-verified`; the development log is under `build/raw-axiom-dev`.
Their result must be read independently of the main fresh-replay receipt.

## Actual fresh replay and executable identity

The verifier launches `leanchecker --fresh -v
Extensions.ObservationConverseAudit` in a separate process, requires exit zero,
and checks the expected fresh-replay log marker. In the pinned
`LeanChecker.lean`, this path imports the target and invokes
`mkEmptyEnvironment` followed by `Environment.replay` on the imported constant
map. `Lean/Replay.lean` recursively supplies declarations to
`Kernel.Environment.addDeclCore 0 0`; generated constructors and recursors are
compared with the regenerated ones. The implementation skips unsafe and
partial constants, as the frozen receipt explicitly states.

The frozen receipt records the command name `leanchecker`, not its resolved
binary hash. It checks `lean --version` and the selected toolchain file. Local
inspection confirmed the PATH command is the Elan proxy and that
`elan which leanchecker` resolves through the Lean 4.33.1 toolchain to
`/workspace/scratch/f8e3ea10ccef/work/lean-4.33.1-linux/bin/leanchecker`.
The actual selected ELF had SHA256
`84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0`.
The supervisor separately captured the selected Lean/checker paths, hashes,
sizes, and version immediately before replay. That supplementary evidence
identifies this local executable; it does not authenticate its release origin,
all shared libraries, the host, or the hosted job's executable identity.

## Provenance, workflow, and failure behavior

The verifier checks the Lean version and commit, the Mathlib revision, every
locked dependency's Git revision, and tracked-source cleanliness. It verifies
each vendored upstream source's SHA256, Git blob, and exact path at its claimed
source commit. It also checks the unchanged discovery comparison blob. These
are meaningful source-provenance checks, but they do not prove that the loaded
external `.olean` files were built from those clean sources; the receipt
expressly marks that limitation.

The workflow pins checkout and artifact actions by commit and verifies the
downloaded Elan installer archive hash. It obtains the required Mathlib cache
roots, checks that the manifest/toolchain/lakefile did not change during setup,
and invokes the verifier. Its triggers cover every path in the current local
proof closure. The artifact step runs even on failure, so an uploaded artifact
alone is not evidence of success. PR checkout can be a GitHub merge commit;
the recorded checkout and source hashes must be bound to the published source
commit, as the verifier's `proof_source_commit: null` note expressly requires.

Subprocess failure, audit rejection, hash mismatch, or replay failure prevents
the normal success path and produces a nonzero process exit. Exceptions inside
the verification body record `failed_or_interrupted`. Early setup failures can
exit before a failed receipt exists, but do not produce a success record.
Success is written only after replay and final source checks.

**Normal Python execution is a required condition.** The frozen verifier uses
Python `assert` for many guards; `python -O` or a nonzero `PYTHONOPTIMIZE` can
remove them. The reviewed workflow invokes ordinary `python3`, without `-O`.
The separate raw runner explicitly rejects optimized Python and uses explicit
runtime checks. No change to the frozen verifier was made for this review.

The supported final claim is therefore bounded by the recorded source closure,
actual process results, axiom checks, and stated toolchain/runtime/cache trust
assumptions. None of these infrastructure checks independently establishes a
broader scientific theorem than the compiled statement and its separately
reviewed interpretation.
