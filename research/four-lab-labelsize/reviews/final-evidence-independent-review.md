# Independent final evidence review

Reviewer: ChatGPT agent `audit_labelsize_evidence`
Supplemental read-only spotcheck: ChatGPT agent `raw_evidence_spotcheck`
Date: 2026-12-14

## Status and independence

The frozen-source binding and completed local and hosted verification pass
this evidence review. Both runs strictly rebuilt the full 71-module project
closure, passed the declaration and actual-theorem-type audit, completed the
fresh kernel replay with exit code zero, and passed the separate direct-body
axiom audit. The final review includes the actual receipts, logs, retained
copies, GitHub run/job conclusions, artifact digest, and source-tree binding.

Neither reviewer authored or edited the scientific Lean modules, ordinary
verifier, supplemental auditor, runner, workflow, or upstream registry.
Neither reviewer launched an additional Lean compilation. The work consisted
of read-only source and log inspection, independent hash and Git-object
checks, exact statement inspection, and read-only GitHub evidence queries.
Only this review file was written. This is an internal AI evidence review,
not completed independent human expert review or a second kernel
implementation.

## Frozen proof-source binding

The reviewed immutable proof source is
[`e215e5e7b592105079254634c57e9bf46d420b02`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/e215e5e7b592105079254634c57e9bf46d420b02),
with tree `3c2e17985727a9b439cad62596484ad2f5a73d3e`.
It is the immutable source checkpoint for stacked
[PR26](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/26).

The reviewed generated receipts and logs are retained under
[`verification/`](../verification/) and
[`verification/hosted/`](../verification/hosted/). Their bytes match the
original local output and hosted artifact, respectively. The separate
[`source-binding.json`](../verification/source-binding.json) is derived
binding metadata: its original source-comparison fields are preserved and
four completed-local-result fields were added after replay. It is not
misrepresented as an unchanged preliminary build record.

The replacement local receipt records checkout base
`20b44e50e42065be9957942c761bebaddc957bc5`, because that run began before
publication of the proof-source commit. This is preserved as historical
metadata. Independently recomputed SHA-256 and Git-blob checks bind all 75
recorded main inputs to their exact bytes at the published proof-source
commit. All 71 copied scientific source snapshots match those same hashes.
The raw auditor, raw runner, workflow, and `lakefile.toml` also match that
commit. Thus the binding is a checked byte comparison, not an inference
from the checkout-base field.

The independent import-closure calculation found:

- 71 project modules: all 15 new modules and 56 inherited modules.
- Exactly 56 distinct inherited pin rows, with no missing or unused pin.
- 68 distinct direct Mathlib imports and no other non-project direct import
  except `Lean`.
- Matching SHA-256, independently recomputed Git blob, and recorded
  upstream `commit:path` object for every inherited source.
- No divergent local aliases.
- All 15 current new Lean sources matching the earlier
  `build/proof-source-freeze.json` snapshot.

The final polynomial module has SHA-256
`115a437ade45bfe3d8aad35a6cbbebe97e023fce4b2d47cca999036acc1c46a2`.
The real-label existence module has SHA-256
`12aac49a5ce8e6dd1b7ba00c299837e64b284b6740ad56ae4e78c9211dd5c322`.
Both match the freeze, the main receipt, its copied sources, and the
published commit.

The manuscript comparison was also reproduced independently. The current
full TeX file equals its bytes at the proof-source commit, with SHA-256
`ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`.
Although the complete manuscript differs from discovery commit
`0ea48977eb5831fd03b8fa08d5ce628e680fb21a`, the exact `allorders` theorem,
`labelsize` theorem, `movelabels` equation, and entire label-size upper-proof
block are byte-identical at both commits. All four segment hashes in
`build/manuscript-source.json` were independently reproduced. This does not
extend the packet to the manuscript's separate label-count lower proof or
later consequences.

## Actual compiled theorem statements

The completed `ObservationLabelSizeAudit.log` was read directly. Its
explicit `#check` and public-theorem JSON record agree on the endpoint

```lean
Extensions.ObservationFourLabPolynomial.exists_fourLab_polynomial_separation
    (n k : Nat) (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ∃ ℓ H p c,
      ObservationFourLabPolynomial.OptimizedFourLabCertificate n k H p c
```

Here the display suppresses the routine explicit notation expansion;
the checked log supplies that full Lean type. Its explicit certificate
application is on `Fin n`, `Fin (4 * n)`, and `Fin ℓ`.
There is no hidden code, rank, moment, curve, coefficient, fidelity,
cardinality, or dimension premise. The final theorem selects `H`, `p`, and
`c` internally. The `Fintype` instances in the certificate are the concrete
finite instances, not extra existential obligations supplied by a caller.

The compiled `exists_real_labels` and `exists_fin_real_labels` statements
have only `k`, `delta`, `3 <= k`, `0 < delta`, and `delta <= 1/4` as inputs.
The actual node-curve wrapper has only its displayed numerical regime as
input. The coefficient and differential-equation conditions in intermediate
lemmas have been discharged before these existence endpoints.

The printed `LabelConditions` structure has all seven substantive fields:
strict positivity, total mass one, negative mass at most `delta`, exact
signed moments from 2 through `k`, nonzero moment `k+1`, cardinality at
least `k`, and cardinality at most `131072*k^3/delta^2`. The contract occurs
in the existence theorem's conclusion.

The printed optimized certificate inherits the full quantum certificate at
`delta = d^-2` and constant `131072`, with the same `H`, `p`, and `c`
throughout. Its fields concern the actual `realHighSource H p c` and
`realLowSource H p c`: positivity and trace one, actual unitary conjugation,
characteristic-polynomial equality, all proper reductions, the stated Haar
equalities and first unequal four-frame experiment, and an invariant
Hermitian witness. It contains actual finite-protocol fields for `highMap`
and `realResetMap`, and a universal implication for `IsPPTChannel F` on
the specified cut. The helper-C polynomial bound is explicitly a natural
number inequality, and the helper-D equality is `d^8`.

The operational inequalities retain their literal scope. They provide high
overlap at least `1-d^-2`, an actual reset overlap `1/d`, and universal
low-source overlap at most `(1+(81/128)^n)/d+d^-2`, where `d=2^n`.
At `n=1`, that displayed low upper bound is `273/256`, so the bounds alone
do not establish a strict operational fidelity gap for every positive `n`.
This is consistent with reporting the stated inequalities and their
asymptotic separation. A first nonzero invariant is not a fixed-error
statistical discrimination guarantee.

## Completed local strict build and declaration audit

The replacement output is `build/verified-2`, relative to this packet.
All 71 scientific compilation stages have recorded exit code zero. Their
order matches the independently reconstructed source closure, and each
recorded command uses the copied source, isolated output,
`-DautoImplicit=false`, and `-DwarningAsError=true`. Every completed stage
log hash was independently recomputed and matched its receipt.

The compiled audit reports 2,299 declaration inspection occurrences and
997 distinct public-theorem records. The ordinary audit has 70 imported
project-module rows; its own module is the 71st compiled module. Its
public names are unique and its recursive axiom union is exactly
`Classical.choice`, `Quot.sound`, and `propext`. The new ordinary audit
inspects private and generated project declarations before filtering its
public theorem report. The 2,299 figure is an occurrence count, not a claim
of 2,299 unique declaration names; see the independent reconciliation
below. These counts are coverage inventory, not a percentage of manuscript
completeness.

The actual toolchain is Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. All nine dependency records
agree with their expected lock revisions and clean tracked-source checks;
Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`.

The preserved earlier attempt under `build/verified` is not success
evidence. Its receipt remained `running` after 15 stages when the execution
environment refreshed. `build/environment-refresh-record.json` records
that limitation and the replacement output. No successful compile, raw
audit, or replay is inferred from that incomplete attempt.

## Completed local direct-body audit

The separate receipt under `build/raw-axiom-verified` records `passed`,
exit code zero, and 155.842 seconds. It started at
`2026-12-14T19:08:49+00:00` and finished at
`2026-12-14T19:11:25+00:00`. Its proof-source field is the complete immutable
commit `e215e5e7b592105079254634c57e9bf46d420b02`.

| Inspected evidence | SHA-256 |
| --- | --- |
| `verification/raw-body/verification.json` | `341a0270fca42ca74c3e0208011c666bd5276a5b508d9be3476121abc54e8f79` |
| `verification/raw-body/RawAxiomAudit.log` | `58b48e5ab1f0bc8c29ea0dee533e18789611e2757219d97bcf8111f1390748ac` |
| `verification/ObservationLabelSizeAudit.log` | `d69d0d8db4dc76b4b4c4a33a82c9f163e12c6e2853859dcab8f4ae2839be13bb` |

Both reviewers independently checked the exact source binding and recorded
raw evidence. The 71 proof-input rows agree with the main scientific-input
rows; their originals, strict-build snapshots, and committed source bytes
match. All 71 recorded compiled project artifacts retain their recorded
hashes. The raw log, emitted raw-audit object, raw-source snapshot, raw
program and runner, main metadata inputs, and Lean executable agree with
their recorded hashes. The raw program and runner also match the immutable
proof-source commit. The log has exactly one completed summary and one
success marker.

The actual raw module set is exactly the full 71-module project closure.
It has 2,299 root metadata occurrences but 2,297 distinct root names. The
only repeated names are:

| Generated declaration name | Modules listing it |
| --- | --- |
| `Extensions.ObservationLabelGrid.coefficient.eq_1` | `ObservationLabelLagrange`, `ObservationLabelInterpolation` |
| `Extensions.ObservationRealLabelConditions.signedMoment.eq_1` | `ObservationRealLabelAssembly`, `ObservationRealLabelQuantum` |

The raw scanner uses a global name set, so each repeated name is traversed
once. `ObservationLabelSizeAudit` has an empty root-name row. These facts
explain the counts without a missing module or root. The traversal reaches
61,264 distinct declarations and finds exactly the three permitted axioms.
The four quotient primitives (`Quot`, `Quot.ind`, `Quot.lift`, `Quot.mk`)
are reported separately. Zero unsafe and zero partial declarations are
reached in this graph; the scanner itself does not skip those categories.

The raw receipt truthfully records `main_result_before = running` and
`main_result_after = running`. Its two observed main-receipt hashes are
both `4dfcf935c7479593c8b0cffa3f9bf05e1d17b63e728bc0cd4bbc2d0ef7806a25`.
Its successful direct-body inspection does not promote the separate main
fresh replay to success. That historical state was preserved unchanged;
the independently inspected completed main receipt supplies the later local
fresh-replay success.

## Completed local fresh kernel replay

The final local main receipt records `passed` and 72 stages, all with exit
code zero. Its last stage is the actual command
`leanchecker --fresh -v Extensions.ObservationLabelSizeAudit`, which completed
in 803.442 seconds. The run started at `2026-12-14T19:03:03+00:00` and finished
at `2026-12-14T19:20:50+00:00`; the 71 strict-compilation stage durations sum
to 262.594 seconds. The success file is present, and every stage log hash,
the final theorem-file hash, source input, and scientific source snapshot
was independently rechecked after completion.

| Final local evidence | SHA-256 |
| --- | --- |
| `verification/verification.json` | `efaabc6c2f8f1356859de88b5495ef096cb13939e1853f7c3bf31ac0d7e623f8` |
| `verification/fresh-kernel.log` | `b8eb239246288ff963721f0d6fd5ee872ee6ed3c31adbfddf4ee944ab89426f1` |
| `verification/theorems.json` | `8c8db1a6d185825a330448fcd5201328cd1becb6cb9a76907f065b4291e5a5b2` |

The fresh log contains the expected combined-target replay line. The success
claim depends on the completed exit-zero stage and final passed receipt,
not that line alone. The Lean and `leanchecker` release-entry-point hashes
were recomputed and agree with the identities recorded during and after
replay in [`executable-identity.json`](../verification/executable-identity.json).
Those identities do not independently authenticate every dynamic library
or the distribution supply chain.

The pinned toolchain's `LeanChecker.lean` and `Lean/Replay.lean` were read.
The fresh path imports the combined module and replays declarations into
`mkEmptyEnvironment`; declarations are submitted to the kernel and generated
constructors and recursors are checked. That implementation excludes unsafe
and partial constants. It is an additional use of the same Lean kernel,
not an independently implemented external verifier.

## Completed hosted evidence

Independent live read-only GitHub queries confirm dedicated workflow
[run 49368162224](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49368162224),
attempt 1, is `completed` with conclusion `success` for the exact proof-source
head. Its workflow path is
`.github/workflows/four-lab-labelsize.yml`; its job is `151933430424`.
The job and every listed step also have completed success conclusions,
including strict build/fresh replay, direct-body audit, and artifact upload.
The source-commit `Research coordination` run `49368162115` and
`Check research` run `49368162014` also completed successfully. The dedicated
run's actual proof evidence, rather than those generic checks alone,
supports the formal-verification conclusion.

The hosted main checkout and raw proof-source field identify synthetic merge
commit `eaf48284841ec1610102e0a0a073e9c1c6b25f9f`. An independent live GitHub
Git-commit query confirms its tree is exactly
`3c2e17985727a9b439cad62596484ad2f5a73d3e`, the frozen proof-source tree.
Its parents are the converse base
`08f9402f9e7ddcdc691978c0353fa164b61276c7` and the exact proof-source head
`e215e5e7b592105079254634c57e9bf46d420b02`. The distinction between PR head
and checked synthetic merge is therefore recorded and resolved by an exact
tree comparison, as well as the independent comparison of every receipt
input with the committed proof source.

GitHub reports artifact `16799672077`, named
`four-lab-labelsize-verification`, attached to this run and source head.
The downloaded ZIP is 153,541 bytes and has SHA-256
`52f2371bccf8b5baad96155d76017f6be0dc7820d6ea8bf37d447795fe6b27ed`,
matching the independently queried live artifact digest. The ZIP integrity
check passed. It has exactly 79 distinct file members; every member was
compared byte-for-byte with its extracted file and its retained copy under
`verification/hosted/`. All comparisons passed.

The hosted main receipt records `passed`, 72 exit-zero stages, 71 strict
compilations taking 228.747 seconds in total, and a fresh replay taking
620.477 seconds. It ran from `2026-12-14T19:07:00+00:00` to
`2026-12-14T19:21:10+00:00`. The hosted raw receipt records `passed`, exit
code zero, and 126.922 seconds, from `2026-12-14T19:21:11+00:00` to
`2026-12-14T19:23:18+00:00`. Its before/after main results are both `passed`,
and both main-receipt hashes equal the actual completed hosted main receipt.

| Hosted evidence | SHA-256 |
| --- | --- |
| `verification/hosted/verification.json` | `e87d6eed0311963cda0cabac8d855d685fd67475519e3485969545ecf8ef32fc` |
| `verification/hosted/raw-body/verification.json` | `6e184c96710de6ca64fe03d933575fda0b1b70ae85a8fb4e5d13ed0234d56a8d` |
| `verification/hosted/raw-body/RawAxiomAudit.log` | `58b48e5ab1f0bc8c29ea0dee533e18789611e2757219d97bcf8111f1390748ac` |

The following comparisons were independently recomputed from the actual
files, without relying on the assertions in `hosted-check.json`:

- All 75 main input records and all nine dependency records are identical
  between the local and hosted receipts. Every source digest and Git blob
  matches the frozen proof-source commit.
- Both runs have the expected strict commands, exact source/module stage
  order, full imported-project module set, and matching stage-log hashes.
- All 997 public theorem records and the complete `theorems.json` bytes
  are identical. The explicit compiled-type audit logs are also identical.
- The fresh replay logs are identical and have the local fresh-log digest
  recorded above; each is backed by its own completed exit-zero stage.
- The hosted raw log is byte-for-byte identical to the local raw log, with
  exactly one completed summary and one success marker. Its 71 modules,
  2,299 metadata occurrences, 2,297 unique roots, 61,264 reachable declarations,
  three permitted axioms and zero unsafe/partial counts all agree.
- The hosted recorded hashes for the 71 compiled project artifacts, raw
  auditor object and Lean executable equal the corresponding available
  local files' independently recomputed hashes. Hosted compiler artifacts
  are absent from this log-only ZIP, so this review does not claim to have
  independently rehashed hosted binaries.
- The retained local raw and main receipts, logs, and success files are
  byte-identical to their original local outputs. The local raw receipt's
  historical `running` main status was not rewritten after main completion.

No hosted/source binding mismatch or missing completed verification stage
was found.

## Trust and scientific boundaries

The raw auditor traverses actual stored `ConstantInfo` types and bodies,
including theorem, definition, opaque, inductive, constructor and recursor
relationships, instead of calling `collectAxioms` or an exported dependency
summary. It is an executable dependency inspection, not a standalone kernel
type checker. The audit program, Lean runtime, imported representation,
and toolchain remain trusted components.

The project sources are rebuilt in one isolated closure. Dependency source
revisions are pinned and checked, but all dependency sources are not rebuilt,
and the compiled dependency cache is not authenticated from source. The
completed local and hosted fresh replays provide the additional
safe-declaration kernel checks within that stated boundary.

The certificate is the exact compiled theorem about the same actual source
pair. It does not provide the matching label-count lower bound, an
unrestricted jointly measurable adaptive-policy representation theorem,
exact type-one erasure attainment, fixed-error sample complexity, or the
manuscript's later estimation results. The finite adaptive grammar and
recursive local-integral closure keep their explicit formal scope.

No substantive source-binding, actual-statement, local-runtime,
hosted-runtime, or retained-evidence defect was found. The completed evidence
supports reporting this exact frozen endpoint as formally checked within
the stated toolchain, cache, and scientific boundaries. Supervisor
integration and broader scientific assessment remain separate from this
evidence verdict.
