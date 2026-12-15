# Completed evidence and claim-registration review

## Outcome and independence

**No evidence-integrity or claim-registration scope defect was found.** The
retained originals support completed strict rebuilds of the same 100 project
modules, full imported-closure fresh Lean replay, and supplemental raw-body
axiom audits in two separate executions: the local run and the hosted run.
Their exact theorem inventories are byte-identical. This conclusion is based
on direct inspection of the original receipts, logs, source objects, artifact
bytes, and available local compiled objects, not merely on a helper's `passed`
field.

Reviewer: research formalization child agent `label_lower_design`, reviewing
the completed executions and registration assembled by root. The reviewer
authored `ObservationExactDecoder.lean`, some inherited mathematical
infrastructure, parts of the earlier checker baseline, and the two evidence
collection helpers. This is therefore **not** an author-independent source
review of those components. In particular, this report does not substitute
for the separate decoder review. Root's current checker adaptation and
comparison/registration work, and the other authors' mathematical sources,
were reviewed separately in the existing source reviews. The present review
independently reconstructs the evidence relationships and reads the actual
completed outputs; it does not claim an independent implementation of Lean.

No Lean process was started by this reviewer during this completed-evidence
review. No proof, checker, workflow, original receipt, original log, claim
register, or derived binding was modified. Earlier failed and pending
checkpoints remain historical records; they were not rewritten as successes.

## Exact source and hosted execution

| Identity | Value |
| --- | --- |
| Frozen proof source | `4e405bbbfcf61368220246660906c034b6d247d0` |
| Frozen source tree | `a09b30cc3571520034329ccefea27bc2a16aa5ee` |
| Actual hosted synthetic merge checkout | `91994bf81d43aaf387647d5444a2ce447e9baa42` |
| Hosted checkout tree | `a09b30cc3571520034329ccefea27bc2a16aa5ee` |
| Hosted run / attempt | `49414464028` / `1` |
| Hosted job | `152098248697` |
| Hosted artifact | `16821805694` |

The reviewer independently resolved both Git trees and confirmed full tree
identity. The hosted main receipt honestly leaves its `proof_source_commit`
field null and records the actual merge checkout. The raw runner authenticates
that actual merge commit. The separate binding to the published source uses
the identical tree and exact source/configuration/checker bytes; neither
original receipt was altered to pretend the source commit was the checkout.

The captured GitHub observation reports successful completion of the exact
source's dedicated workflow and every recorded job step. Its artifact digest
and byte length match the retained ZIP. Every one of the **108 files** in the
artifact was compared byte-for-byte with the retained extraction, with the
exact file set checked in both directions. The observation is coordinator-
captured API evidence; this reviewer did not make an additional network
request. The separate source-workflow summary also records success for
Research coordination, Check research, and the dedicated proof workflow;
the detailed proof conclusions here come from the dedicated original logs.

## Rebuild, audit, and replay evidence

The reviewer reconstructed the import closure from the frozen Git source,
without loading either collection helper. It contains **100 project modules**:
seven new mathematical modules, one new audit, and exactly 92 inherited
mathematical modules. The exact inherited module/path set equals the 92 pin
rows. Every pin was reauthenticated against its precise historical source
commit, SHA-256, and Git blob. The closure has 77 distinct direct Mathlib
import roots and uses nine locked dependency packages.

All **108 protected inputs** were checked: 100 Lean sources, the five main
configuration inputs, and the three supplemental scanner/runner/workflow
inputs. The main inputs include `lakefile.toml` as well as the toolchain,
manifest, verifier and provenance manifest. Their local and hosted records
are identical and match the frozen source. The recorded source stages are
exactly the dependency-ordered closure, with no omitted or duplicate stage.
Every stage uses `autoImplicit=false` and warnings as errors, and its original
log hash and exit code were checked. The separate `leanchecker --fresh`
command and actual replay marker are present and its exit code is zero.

| Completed gate | Local | Hosted |
| --- | ---: | ---: |
| Strict source stages | 100 | 100 |
| Strict rebuild time | 457.372 s | 235.013 s |
| Fresh imported-closure replay | 816.474 s | 443.552 s |
| Supplemental raw-body audit | 131.109 s | 71.506 s |
| Public theorem records | 1,176 | 1,176 |
| Main declarations inspected | 2,760 | 2,760 |
| Raw project root declarations | 2,756 | 2,756 |
| Raw reachable declarations | 62,141 | 62,141 |

The theorem JSON in each run was compared with the actual `AUDIT` rows and
the `TOTAL`/`INSPECTED` records in its original audit log. The raw root lists,
unique root count, summary, and success marker were independently parsed from
the raw logs. Both audits report only `propext`, `Classical.choice`, and
`Quot.sound` as reachable axioms. The raw summaries include zero unsafe and
zero partial declarations. The two declaration counters are kept separate:
the main audit's inspected count is not substituted for the raw root count.

In both executions the raw audit began after the main run completed. Its
before and after references match the exact final passed main receipt hash.
No running-checkpoint reconstruction was needed for these completed runs.

For the local execution, the reviewer additionally compared all **109 retained
files**, including the runtime-before snapshot, with their original build
files. All 100 checked source snapshots and the raw scanner snapshot match
the frozen source bytes. The 100 actual compiled project artifacts and the
raw audit object were rehashed against the raw receipt, and the project
artifact file set was checked. The Lean/leanchecker entry points, native
executables, and recorded hashes remained unchanged. All nine dependency
repositories still have the locked revisions and clean tracked sources.
These checks read the available original local objects; the retained log
package itself does not include those compiled objects.

The root-authored completed-run comparator was read as evidence bookkeeping.
Its listed main/raw equality keys, source identities, receipt/log references,
timings, 108 protected inputs, and exact theorem bytes were independently
checked against both original runs. Its successful comparison is consistent
with those direct observations. It is not counted as a third proof execution.

## Claim inventory and scientific scope

The register contains the exact **52 new public theorem records** from the
seven new mathematical modules and **1,124 reused records** identical to the
previous compiled inventory. Together they exhaust the 1,176 current
records, with no duplicate or omitted theorem. All 100 module-provenance rows
and all 26 endpoint source/type hashes in the seven scientific claim groups
were checked against the compiled inventory and authenticated source inputs.
Every evidence pointer in the register resolves to the recorded bytes.

The readable explicit-statement extract is a verbatim suffix of the actual
hosted audit log. It includes all 23 explicit endpoint checks and all nine
printed definitions/structures from the source audit. The extract is an
index into original evidence, not a replacement or edited theorem statement.

The central registered results cover the actual unlabelled decoder and its
attained channel optimum, the complementary weighted-source optima, the
defined finite erasure law and its equality of values with the quantum
decoder, and their composition with the same internally selected quantum
family. The integral-membership group is correctly identified as supporting
operational infrastructure. The count of 52 statements is an inventory count,
not a claim that every supporting lemma is a separate central discovery.

The completed evidence preserves the following substantive scope limits:

- General code identities allow arbitrary finite binary matrices, including
  singular and empty-index cases. The homogeneous weighted optimum needs
  nonnegative weights; the simplified physical high/low formulas also need
  normalization.
- The concrete attaining decoder has the inherited four-laboratory local
  factorization. The formal optimization classes are the stated grouped
  finite-LOCC grammar, finite-depth local integral closure, and PPT channels.
  No unrestricted measurable adaptive-policy representation is asserted.
- The erasure result concerns the explicitly defined classical experiment
  and its scalar-value identity with actual quantum decoding. It does not
  identify every quantum measurement record and conditional law with that
  classical experiment.
- The final same-family existence theorem has only `n >= 1` and `k >= 3` as
  its numerical premises and selects code and labels internally. It retains
  the actual frame threshold and the existing dimension bounds. It does not
  extend the earlier physical necessity result to `k = 3` or `k = 4`, or
  establish unrestricted quantum helper-dimension optimality.
- A first nonzero averaged signal is not a fixed-error discrimination or
  fidelity-estimation copy-complexity theorem. Publication assessment and
  integration remain separate from this evidence review.

## Hash-specific reviewed records

Paths below are relative to this packet. Original detailed source hashes and
per-file evidence hashes remain in the receipts and bindings.

| Record | SHA-256 |
| --- | --- |
| `verification/hosted-source-4e405bbb-observation.json` | `f0e424d2a6f04f04da34bbef3666add53654b7bc50faef1ca6e496e750f555f3` |
| Downloaded hosted ZIP, `build/hosted-source-4e405bbb.zip` | `ab58b2077b06c0c00cd3aa26ef249bc535eb0eb26424380710fbb6bfb1949b5c` |
| Hosted main `verification.json` | `fb6335a77e585e85049b76d9d8897616f184de25674b9b6a758078ede598940b` |
| Hosted raw `verification.json` | `e336e9a856c9af0832a31abbf379143f53054ba6f9537e9d012341c1914895ce` |
| `verification/hosted-source-binding.json` | `33f14c0a55f0496b8f9453941192047386e5633bf617d8005a129c65739e7dab` |
| Local main `verification.json` | `615b676600a73b34ad3a6c54a7726a1fa50f1e81e131420a95c3f4ea42e23f6e` |
| Local raw `verification.json` | `43373f016404589872f516398c87c67a0279c3a3f2c530b85edb3398805417e6` |
| `verification/local-evidence/source-binding.json` | `f8fc954203c3d956e763f886a0f82b59fda953ef569f21049cc972287e700857` |
| Exact theorem JSON, identical in both runs | `7314e294570e7212765643f743f62ed2abc8f421817fc3a5c5e0f1dbc344edef` |
| `verification/completed-run-comparison.json` | `39421c61f6d7c8212e59dff2bae6196447f9809effc700553a2b33f0cb857d09` |
| `claims.json` | `a95db84a9d5bfe6e3399f7a4b02a71d7cab6648672f6f25fdbbc2d15c14be28c` |
| `verification/EXPLICIT_STATEMENTS.md` | `5da0c53efd3c2371185fb16ae1f506a7a4bdd1cfb2cf07017f3a10d2af203ea1` |
| `verification/evidence-tools/compare_completed_runs.py` | `fcce2769d1a4e5251c93d4c5fbd30c098ccd6528c190f67ac4971f218ad7a712` |

## Remaining trust boundary

The two executions use the same Lean 4.33.1 kernel implementation. Fresh
replay starts a separate Lean checking process with an empty environment;
it is not an independently implemented proof kernel. The pinned compiled
dependency imports are used, and not every dependency is rebuilt from source.
The runtime-file checks establish unchanged bytes, not a source bootstrap or
independent authentication of the distributed toolchain.

The raw audit traverses imported `ConstantInfo` types and bodies instead of
relying on exported axiom metadata, but still trusts that representation,
the scanner, and the Lean runtime. Hosted compiled objects are guarded by the
authenticated runner during execution; only their recorded hashes, not those
objects themselves, are present in the hosted artifact. The available local
objects were checked separately as described above. Safe imported/local proof
declarations are the fresh replay's stated scope; unsafe/partial implementation
constants are outside that general claim.

The evidence collectors, registrar, comparator, and this review perform
authentication and comparison. They do not add a new mathematical proof or
another kernel replay. AI source/evidence review is not human peer review,
an integration decision, or external publication approval.
