# Round-three verification procedure and boundaries

Prepared on 14 December 2026. This is a procedure and source review, not a
passing combined-verification receipt. At preparation, the proof modules are
strictly compiled in the development environment and the final combined source
freeze is being coordinated by the parent specialist. No clean full run was
started by the coordination/classical agent.

**Subsequent execution:** the parent-run clean combined compilation, recursive
axiom audit and fresh kernel replay passed at 21:25:57 UTC. The seal, guarded
14-theorem/43-definition display and separate raw-body audit also passed. See
`REGISTRY_INTEGRATION.json` and `EXPLICIT_DISPLAY.md` for exact receipts and
boundaries. The preparation-stage observations below remain historical.

## Exact combined source layout

`verify.py` copies the repository root Lean inputs and the scoped packet into
one new build directory. A scoped file at
`research/repetition-formalization/Extensions/X.lean` becomes
`Extensions/X.lean` in that directory. Every original path, compiled destination,
SHA-256 and Git blob is recorded. Duplicate compiled destinations are rejected.

The explicit packet inventory now contains 78 proof modules (the previous 38
plus 40 new modules), five source-pinned reused Observation modules and
`RepetitionAudit`: 84 scoped Lean files. Together with the unchanged root this
gives 182 Lean files and three pinned toolchain/configuration inputs, or 185
proof/configuration inputs. The primary audit must report all 181 imported
local modules; its own compiled module is counted separately. The supplemental
raw audit imports that module as well and must report all 182 root modules.

A static comparison found that 144 of the previous 145 proof/configuration
inputs retain their old recorded hashes. The sole intended change among them
is `RepetitionAudit.lean`, whose import list grows by the 40 new proof modules;
its audit logic is unchanged. The previous proof receipts and source snapshot
remain immutable. Counts are inventory checks, not mathematical coverage
percentages.

## Required primary stages

After the parent freezes and records the actual source revision, run the
existing verifier against a new output directory:

```bash
python3 research/repetition-formalization/verify.py \
  --deps-root /absolute/path/to/pinned/packages \
  --output /absolute/path/to/new/combined-output
```

The verifier checks the pinned Lean version/commit and manifest, the checked-out
dependency revisions and tracked-source cleanliness, the exact scoped inventory,
the absence of forbidden proof placeholders/local axioms and disabled kernel
checking options, and source-copy hashes. It begins with no local project
object files. The three required stages remain unchanged:

1. `lake build Extensions.RepetitionAudit` under the strict project settings;
2. `lake env lean -DautoImplicit=false -DwarningAsError=true Extensions/RepetitionAudit.lean`;
3. `lake env leanchecker --fresh -v Extensions.RepetitionAudit` in a separate process.

The recursive axiom audit covers all imported local declarations, including
private/generated declarations. Its public theorem register contains actual
elaborated types and recursively collected axioms. The expected imported
module set must match exactly; every old and new packet proof module must
contribute exported theorem records. Only `propext`, `Classical.choice` and
`Quot.sound` are accepted.

Generate `round3/claims.json` from the actual combined theorem register. Do not
manually substitute names or reuse the old smaller register. After the primary
run passes, the unchanged sealer is invoked with its explicit current claims
path:

```bash
python3 research/repetition-formalization/seal.py \
  --verification /absolute/path/to/new/combined-output \
  --claims research/repetition-formalization/round3/claims.json
```

The sealer rechecks the exact source sets, canonical mappings, no-collision
rule, every source/log hash, dependency pins, all three successful stages and
the compiled theorem rows. The workflow now supplies this explicit claims
path; the historical default remains untouched for old reproductions.

## Supplemental direct declaration-body audit

`tools/RawAxiomAudit.lean` is copied from Specialist I's reviewed PR24 source:

```text
repository: WillyNilsson/OpenAIAnthropicMathExtensions
commit: 08f9402f9e7ddcdc691978c0353fa164b61276c7
path: research/four-lab-converse/verification-extra/RawAxiomAudit.lean
Git blob: 7a6dca1fc405e968325fb80340b4afdfcf6fad98
```

Only the imported audit module and the auditor's external namespace change.
The runner reverses those substitutions and requires the exact upstream Git
blob; it will fail if the traversal logic diverges. The adapted source SHA-256
is `b11812c4d1ab815abb3251df16332801bb3ac67209b18056d6bfc2164aa13477`.

The scanner traverses actual `ConstantInfo` types and stored values without
`collectAxioms`, `Expr.foldConsts` or an exported axiom-metadata extension. It
handles every expression and declaration constructor, follows projection
parents, literal types, inductive/constructor/recursor and mutual-block names,
and uses one global visited set. Missing constants, name mismatches, free
variables and metavariables fail. Unsafe and partial declarations are included
and counted. The allowed axiom union remains the same standard three.

Invoke it after the strict combined compilation and primary axiom audit have
completed. The supplied full commit must be available locally and contain the
exact proof inputs, verifier, scanner and runner:

```bash
python3 research/repetition-formalization/tools/run_raw_audit.py \
  --proof-source-commit FULL_40_HEX_SOURCE_COMMIT \
  --source-kind published \
  --receipt /absolute/path/to/new/combined-output/verification.json \
  --output /absolute/path/to/new/raw-output
```

For the local run, use `--source-kind local-freeze` and the actual committed
local freeze. The current checkout was reconstructed from the public a48 tree;
its synthetic local predecessor does not assert the public Git ancestry. The
receipt labels a local freeze explicitly, and a separate exact-content binding
must identify the later public source. Do not invent a public commit object or
silently label a local commit as public. Hosted execution uses the actual
checked-out public commit and `--source-kind published`.

The runner binds the checked-out and compiled-source inventories to the main
receipt and the stated Git commit, rejects destination collisions, and hashes
every local imported `.olean*` artifact before and after. This includes the
compiled primary audit. It verifies every expected root module, both primary
stage commands/logs, dependency source pins, the Lean binary, scanner source,
runner source and verifier source. Ambient `LEAN_PATH` is removed. It saves the
actual scanner source, command, exact log, root/axiom summary, hashes and its
own separate receipt. It never rewrites the primary receipt or promotes a
running fresh replay to success. It may execute while fresh replay is running;
that remains a distinct, separately reported check.

This is executable inspection of the supplied compiled environment, not an
independently implemented kernel or an independently verified traversal
algorithm. Lean's runtime, its `ConstantInfo` representation and the program
remain trusted. Neither this scanner nor the primary procedure recompiles all
external dependency sources or authenticates every cached dependency artifact
from source. The main receipt alone determines strict rebuild and fresh-replay
outcomes; the supplemental receipt only records its own body inspection.

At preparation, Python syntax and CLI parsing passed and the exact scanner
adaptation was checked. These are not a completed raw audit of the new closure.

## Hosted verification and integration

The dedicated workflow now runs on the repetition-types branch, preserves the
existing exact-head checkout/cache/build/replay/seal gates, and adds the raw
audit after sealing. All resulting receipts and logs are uploaded separately.
No old check was removed, and duplicate module rejection remains enabled.

The read-only coordination refresh is recorded in `COORDINATION_REFRESH.json`.
The previous PR20 final evidence head
`a48eff648186edf222e1e59e0f755e69595140fe` has four observed successful workflows;
this does not verify the new sources. Specialist I's new PR28 and the Bell
strong-converse reservation retain their disjoint ownership.

Supervisor PR27, head `8474d24477286e241deb3ccacb4e01601ee79474`, integrates the
older reviewed repetition foundation source `0390327` and explicitly leaves the
stronger repetition successor for separate review. It places six Repetition
foundation modules in root `Extensions/`; this continuation keeps those same
module names scoped. Combining these trees without first reconciling exact
destinations would create a real collision. Preserve the current a48/5a
continuation ancestry and the collision gate; do not silently rebase or count
the supervisor's smaller frozen closure as verification of this packet.

Source integration and external publication remain the supervisor's decisions.
This internal AI source/infrastructure review is not independent human review.
