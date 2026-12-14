# Independent verification-infrastructure review

Reviewer: `controlled_core_density`
Date: 2026-12-14
Repository reservation: `20b44e50e42065be9957942c761bebaddc957bc5`

## Status and independence

The infrastructure source review and the checks listed below pass. Final
clean-build, fresh-replay and raw-audit receipts are still pending at this
review stage; this document does not yet claim those runs succeeded.

The reviewer did not implement the verification programs, workflow, upstream
pin registry, final label-existence theorem or final polynomial certificate.
The reviewer did implement the label contract, finite assembly, counting
module and conditional quantum certificate. This report is an independent
review of the supervisor's verification infrastructure and final composition,
not an independent mathematical review of the reviewer's own modules. A
separate agent is reviewing those mathematical modules.

## Source closure and provenance checks

An independent Python preflight recomputed the current source closure and
checked every inherited source against the registry. It found:

- 71 project modules in the final audit import closure: 15 new and 56 inherited.
- All 15 new Lean source files are in that closure.
- Exactly 56 unique upstream rows, with neither a missing inherited pin nor
  an unused inherited pin.
- 68 distinct direct Mathlib imports across the project closure.
- Every recorded SHA-256 matches the actual file bytes.
- Every recorded Git blob matches the independently recomputed Git blob
  digest of those bytes.
- Every claimed upstream `commit:path` resolves to that same Git blob.
- No divergent local aliases were found.

The main verifier resolves imports from explicit project directories and
rejects differing copies of the same module. It snapshots and strictly
recompiles the complete project closure, including the inherited modules.
It replaces the inherited `LEAN_PATH` with its isolated output plus the
locked dependency directories. It checks dependency repository commits and
tracked-source cleanliness, and rechecks the original and copied project
source hashes after replay.

The toolchain check identifies Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; the Mathlib revision is
`0df444a360eaa60ab8c11dca51a86af692955474`.

## Declaration audit and replay

`ObservationLabelSizeAudit` imports the final polynomial theorem, so the
audited graph contains the actual analytic and quantum composition. Its
declaration loop inspects private and generated project declarations before
filtering the public theorem report. It rejects a project axiom and rejects
recursive axiom dependencies outside `propext`, `Classical.choice`, and
`Quot.sound`.

The Python verifier checks the audit's declaration totals, unique public
names, axiom allowlist, and exact imported-project module set. It then invokes
`leanchecker --fresh -v Extensions.ObservationLabelSizeAudit` in a separate
process with the isolated import path. A nonzero process exit cannot produce
the success receipt. Source changes during the run also prevent success.

The pinned toolchain's `LeanChecker.lean` and `Lean/Replay.lean` were read.
The fresh path imports the combined target and replays its constants into
`mkEmptyEnvironment`; replay submits declarations to the kernel and checks
generated constructors and recursors. Unsafe and partial constants are
explicitly excluded by that replay implementation. The verifier's trust
boundary states this exclusion rather than describing it as a stronger
check.

## Supplemental direct-body audit

The supplemental Lean program traverses actual `ConstantInfo` types and
stored bodies rather than calling `collectAxioms` or an exported dependency
summary. All imported project declarations, including the ordinary audit
module and private/generated declarations, are roots. Unsafe and partial
declarations are included in this traversal.

The expression traversal handles constants, applications, binders, lets,
projections, literals and annotations explicitly. The declaration traversal
also follows inductive constructors, constructor parents, recursor rules and
mutual-block names. A global visited set avoids the incomplete per-root cache
problem for cycles. Missing declarations, unexpected free variables and
metavariables cause failure. The permitted axiom set is checked after the
whole reachable graph has been visited.

The runner requires an explicit proof-source commit. For every scientific
input it checks the original file, checked snapshot and exact committed file
against the main receipt's hash. It also hashes and guards the compiled local
artifacts, audit program, runner, input metadata and Lean executable. It
requires successful strict-compilation stages before inspecting the imports.

The raw receipt is separate from the main receipt. A raw audit performed
while the main replay is still running records that state and cannot promote
the main verification to success. Both completed receipts must be checked
before claiming the entire procedure passed.

## Workflow and failure checks

The workflow has read-only repository permissions, fixed action references,
an installer archive digest and explicit upstream commits. It obtains the
locked compiled dependencies, checks that the lock/toolchain inputs did not
change, runs the main verifier, then runs the direct-body audit bound to
`GITHUB_SHA`. Its artifact step preserves both sets of receipts and logs even
when a preceding stage fails. No GitHub Actions run has been observed as part
of this source review.

Three targeted failure checks were actually executed and rejected as intended:

| Check | Observed result |
|---|---|
| Main verifier under Python `-O` | Exit 1; optimized Python execution rejected |
| Raw runner under Python `-O` | Exit 1; optimized Python execution rejected |
| Main verifier with the existing nonempty development output directory | Exit 1; fresh/empty output requirement enforced |

Both Python programs also passed parsing by Python's `ast.parse`.

## Final-statement review

The source signature of `exists_real_labels` has only the numerical inputs
`k`, `delta`, `3 <= k`, `0 < delta`, and `delta <= 1/4`. Its proof supplies the
actual bounded curve, noncollision and positivity, all exact moment equations,
strict next-moment nonvanishing, the raw-mass bound and both cardinality bounds.
`LabelConditions` occurs in its conclusion, not as an unproved existence
premise.

The source signature of `exists_fourLab_polynomial_separation` has only `n`,
`k`, `1 <= n` and `3 <= k`. It selects the actual full-rank code and finite real
labels internally. Its conclusion extends the same-source quantum certificate
and records the code-weight estimate and natural helper-C bound with the
absolute constant 131072. The code, moment, flow, fidelity, cardinality and
Haar-size requirements are not premises of this final existence theorem.

The new audit prints the actual compiled types of the label contract, both
quantum certificate structures, the final existence theorems, the actual
node-curve theorem, the coefficient bound and the strict next-moment theorem.
Those compiled prints and final receipts will be checked against the frozen
sources before this review is finalized.

## Trust boundary and scientific scope

The scripts are fail-closed for the actual checks reviewed, but they are not
an independently implemented kernel. The Lean runtime, kernel, imported
representation and the audit programs remain trusted components. The
dependency sources are pinned; all dependency sources are not rebuilt, and
the compiled dependency cache is not claimed to be authenticated from source.
The fresh replay supplies additional kernel checking of the safe imported
proof closure.

The scientific claim is the exact compiled theorem. It does not assert an
unrestricted representation theorem for jointly measurable adaptive LOCC
policies, a matching lower bound on label count, or fixed-error statistical
sample complexity. The recursive local integral class remains explicitly
separate from such a general policy language.

No substantive infrastructure defect or concealed scientific premise was
found in this source review. No verification source was edited by the reviewer.

## Reviewed source hashes

These are the current reviewed snapshots; final freeze and receipt binding
remain to be recorded.

| File | SHA-256 |
|---|---|
| `verify.py` | `2ac81ea71cb285bff1ca8629a20bbd673f7837fb7d7d6f70f4421277fa25bc29` |
| `UPSTREAM.json` | `bd89a4849913232729290bd6374901c17f7beba515ab36996a5f371d6f2ff293` |
| `.github/workflows/four-lab-labelsize.yml` | `d9aed6e673252bd0ab625674c75ded90991646efce61d5a8a6df46dc41285dae` |
| `verification-extra/run_raw_audit.py` | `7cc582376fbd0ac8366a99f46de7b54750c492569915f2e1b4c2c24d9d03443c` |
| `verification-extra/RawAxiomAudit.lean` | `3869e640f1faa0151c779ce7ac76180865e0454d4307703b025c7f5b2bd7ce42` |
| `Extensions/ObservationLabelSizeAudit.lean` | `b9a843e2afa4aa23afce26473a622d982b82c35fba3f6995648cf71cb48d51c6` |
| `Extensions/ObservationRealLabelExistence.lean` | `12aac49a5ce8e6dd1b7ba00c299837e64b284b6740ad56ae4e78c9211dd5c322` |
| `Extensions/ObservationFourLabPolynomial.lean` | `115a437ade45bfe3d8aad35a6cbbebe97e023fce4b2d47cca999036acc1c46a2` |
