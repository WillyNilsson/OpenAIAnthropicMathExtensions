# Source-checkpoint handoff: cubic label optimality and four-frame thresholds

Date: 2026-12-14.

## Current outcome and evidence category

The central mathematical source work is complete. All source endpoints,
including
`Extensions.ObservationPhysicalLabelOptimality.exists_fourLab_exact_threshold_with_matching_bounds`,
and the final combined audit have passed strict development compilation.
The final audit imports 93 project modules: 23 new modules, including the
audit, and exactly 70 inherited mathematical modules pinned by
[UPSTREAM.json](UPSTREAM.json). It has 75 distinct direct Mathlib imports.

This is a **source checkpoint awaiting clean combined verification**.
Development checking and source review do not establish the pending runtime
outcomes below. No new frozen proof-source SHA is assigned in this document;
the root will record the actual commit and tree when publishing the source.
Do not treat the base or reservation commit as the completed proof-source
commit, or fill a generated receipt with a guessed binding.

| Gate | Status at this source checkpoint |
| --- | --- |
| Individual source endpoints, strict Lean compilation | Passed. |
| Final combined development audit | Passed; actual import closure is 93 modules. |
| Independent internal source review | Completed in separate author-independent mathematical, physical-interface and verification-program records; their hashes and exclusions define the versions covered. |
| Repository tooling and exact finite-example checks | Passed: 153 tooling tests and the repository exact checks; separate from mathematical proof replay. |
| Clean isolated rebuild of the entire final closure | Pending. |
| Full imported-proof fresh kernel replay | Pending. |
| Supplemental direct-body axiom audit on the clean build | Pending. |
| Separate hosted build, replay and raw audit | Pending. |
| Frozen-source/local/hosted evidence binding and publication of verbatim records | Pending. |

The actual preliminary records are retained under
[verification/development](verification/development/retained-files.json) and
[verification/repository](verification/repository/checks.json). Their scope
labels remain authoritative; copying them into this packet does not upgrade
development evidence to clean combined verification.

## Exact scientific conclusions to retain

### Finite labels: every k ≥ 3

For every finite strictly positive normalized label family with negative
mass at most `δ`, signed moments two through `k` zero, `k ≥ 3` and
`0 < δ ≤ 1/4`, the source proves

```text
k^3 / (2048 * δ^2) ≤ card L.
```

The final theorem supplies the actual Chebyshev polynomial and every
witness estimate internally. It does not assume a cutoff, a pre-existing
lower cardinality bound, or a nonzero next moment.

Both the ordinary algebraic label-count minimum and the minimum additionally
requiring a nonzero `(k+1)`st moment exist and are attained. Each lies between
`k^3/(2048*δ^2)` and `131072*k^3/δ^2`. Their numerical equality is not asserted.

### Actual observation equivalence and physical minima: every k ≥ 5

Fix a finite binary code `H : Matrix I J Bit`, with `I` nonempty and full
row rank. For strictly positive normalized complementary labels and
`falseMass p c ≤ δ ≤ 1/4`, actual four-frame blindness through `k ≥ 5`
is equivalent to cancellation of all signed moments two through `k`.

The four- and five-copy tests derive the missing second and third moments
from actual matrix contractions. The normalizations, full C marginal,
inserted open two-cycle and nonzero code contrast are proved. The separate
low-moment necessity theorem has no small-false-mass assumption. Higher
moment necessity comes from the actual opposing-cycle observable.

The physical feasible-count definitions contain actual equality of the
four-frame Haar averages, with an actual inequality at `k+1` in the exact
version. They contain no moment or size premise. For `k ≥ 5` and
`0 < δ ≤ 1/4`, each corresponds to its algebraic feasible-count predicate.
Both physical minima are attained and satisfy the same uniform cubic bounds,
for every fixed code satisfying the stated rank/nontriviality hypotheses.

This is a physical optimality statement within the complementary-label
coded class, not an optimization over arbitrary quantum state constructions.

### The same complete quantum construction: every n ≥ 1 and k ≥ 3

The final existence endpoint internally chooses the code and all labels.
It retains the full inherited operational certificate for the same actual
pair and adds actual four-frame equality through `k` and inequality at
`k+1`. At `d=2^n` and `δ=d^(-2)` it gives

```text
k^3*d^4/2048  ≤ number of labels ≤ 131072*k^3*d^4,
k^3*d^12/2048 ≤ dim(C)           ≤ 131072*k^3*d^12,
dim(D) = d^8.
```

The same pair is normalized and positive, explicitly globally unitarily
equivalent, isospectral and identical on every proper reduction. The
inherited invariant Hermitian witness, actual finite high-source protocol,
actual reset protocol and universal low-source PPT-channel converse remain
part of its certificate. The squared full-Bell fidelity bounds are
`high ≥ 1-d^(-2)`, `reset low = 1/d`, and
`low ≤ (1+(81/128)^n)/d+d^(-2)` for every channel in the stated converse class.
The displayed numerical separation is guaranteed for `n ≥ 2`; the `n=1`
upper bound is too coarse. Constructive validity at `k=3,4` does not extend
the physical necessity theorem to those thresholds.

## Endpoint and source map

Read [README.md](README.md) for definitions, the proof architecture and the
fully qualified endpoint table. The principal integration points are:

- [ObservationLabelLowerBound.lean](Extensions/ObservationLabelLowerBound.lean):
  the unconditional finite-label lower bound.
- [ObservationLabelOptimality.lean](Extensions/ObservationLabelOptimality.lean):
  attained algebraic minima, operational label scaling and the actual
  helper-register dimension lower bound.
- [ObservationFourFrameReduction.lean](Extensions/ObservationFourFrameReduction.lean):
  generic actual C-only Haar equality implies actual four-frame equality.
- [ObservationCrossingMomentFive.lean](Extensions/ObservationCrossingMomentFive.lean)
  and [ObservationCrossingMomentNecessity.lean](Extensions/ObservationCrossingMomentNecessity.lean):
  actual crossing contractions and the second/third-moment reverse bridge.
- [ObservationMomentSufficiency.lean](Extensions/ObservationMomentSufficiency.lean):
  the stable-range label bound derived from the moment conditions, followed
  by actual Haar equality.
- [ObservationPhysicalLabelOptimality.lean](Extensions/ObservationPhysicalLabelOptimality.lean):
  the equivalence, physical minima and final complete existence endpoint.
- [ObservationLabelLowerAudit.lean](Extensions/ObservationLabelLowerAudit.lean):
  the complete 93-module proof closure, declaration audit, definition prints
  and explicit checks of the central endpoints.

The independent source reviews are
[lower-algebra-independent-review.md](reviews/lower-algebra-independent-review.md)
and [analytic-and-verifier-independent-review.md](reviews/analytic-and-verifier-independent-review.md),
with the completed physical extension and final audit covered separately by
[physical-necessity-independent-review.md](reviews/physical-necessity-independent-review.md).
Their exact hashes and author-independence exclusions remain authoritative.
The earlier 78-module audit reviewed in the second record must not be silently
relabeled as a review of the final 93-module physical extension. The physical
review independently reconstructs the final closure and reauthenticates all
70 inherited pins; it does not claim that the pending clean replay has run.

## Reproduction and remaining verification handoff

After the root freezes the exact source commit, use a checkout of that
commit. From `/workspace/scratch/82c5879e09ef/observation-lower`:

```bash
set -euo pipefail
FOURLAB_PROOF_SHA="$(git rev-parse HEAD)"

python3 -B research/four-lab-label-lower/verify.py \
  --deps-root /workspace/scratch/f8e3ea10ccef/work/lean_release/.lake/packages \
  --output research/four-lab-label-lower/build/verified-1

python3 -B research/four-lab-label-lower/verification-extra/run_raw_audit.py \
  --proof-source-commit "$FOURLAB_PROOF_SHA" \
  --receipt research/four-lab-label-lower/build/verified-1/verification.json \
  --output research/four-lab-label-lower/build/raw-axiom-verified-1
```

The output directories must be new or empty. The README gives the portable
clean-checkout commands, including exact provenance-commit fetching and
locked dependency-cache preparation. The verifier compiles with
`autoImplicit=false`, warnings as errors, and a fresh isolated project import
path; it then runs `leanchecker --fresh -v` on the combined audit.

The root retains the following completion work:

1. Record the actual published proof-source commit/tree and confirm the final
   reviewed source bindings. Preserve the 70 inherited source pins exactly.
2. Run the clean local combined rebuild, ordinary declaration audit, fresh
   replay and supplemental raw-body audit. Report each actual outcome from
   its own receipt. Keep all source and checking inputs frozen during them.
3. Obtain the separate successful hosted run. The dedicated workflow checks
   the synthetic PR merge, so bind its actual checked source to the frozen
   proof-source commit before claiming equivalent local/hosted evidence.
4. Download `four-lab-label-lower-verification`, check its ZIP digest and
   preserve every receipt/log verbatim. It retains separate main and raw
   subdirectories, each with its own `verification.json` and `SUCCESS.txt`.
   Workflow retention is 30 days. Wait for the source run to complete before
   pushing an evidence child, because the same PR's newer run can cancel it.
5. Add the final independent evidence review and update the task, brief,
   claim map and handoff with precise source/evidence references. A source
   review or raw-audit success must not substitute for a completed fresh
   replay, and generated receipts must not be retrofitted by hand.

The local preparation pass found all locked dependency revisions correct,
tracked dependency sources clean, and all required direct Mathlib compiled
imports present. Our packet's development imports total about 43 MiB of
`.olean` target bytes; the filesystem had approximately 794 MiB free at
that pass. No dependency cache was copied or deleted. These observations
are preparation evidence, not completed clean-replay evidence.

## Provenance and concurrent research

The exact base is `e0c9fee2894bab389770d179f208c4fb07064a35`, the completed
[PR26](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/26)
evidence head. The branch is `formalize/2026-12-14-four-lab-label-lower`.
The bounded reservation was published at
`36c2f11595c1c16cdccaf325591dee343c3a3dd1`; that is a reservation commit,
not the proof-source freeze. The 14 prior-round mathematical files are pinned
to `e215e5e7b592105079254634c57e9bf46d420b02`, with the preceding 56 origins
unchanged. All earlier packets, their proofs, verifiers and historical
evidence remain untouched.

The before-publishing fetched preflight at `2026-12-14T20:26:38Z` observed:

| Other workstream | Observed published state |
| --- | --- |
| Repetition tensor | Completed head `a48eff648186edf222e1e59e0f755e69595140fe`. |
| Repetition types | New disjoint reservation `5a643c3e49af25fef9aad3ea118488a7f1c3ffa2`. |
| Bell strong converse | New reservation `00d46c528ad2d6e9f7ef441a19d1f791540be220`. |

Our branch and base were unchanged. This work preserves those allocations.
Published coordination records establish the observed scope; they do not
provide access to another chat's unpublished work.

## Remaining scientific limits and ownership

The physical reverse bridge is stated for `k≥5`; its extension to `k=3,4`
is not claimed. Neither optimal numerical constants nor unrestricted quantum
dimension optimality is claimed. First inequality of averaged states is
distinct from fixed-error discrimination. Arbitrary jointly measurable
adaptive-policy representation, exact type-one erasure attainment and later
estimation claims remain outside the checked theorem statements.

The clean replay and raw auditor use Lean's runtime and kernel; they do not
constitute an independently implemented checker. Compiled dependency imports
are pinned and reused rather than all rebuilt/authenticated from source.
Unsafe or partial implementation declarations are outside the fresh safe-proof
replay claim, and the raw audit's actual counts must be reported. Internal AI
source review is distinct from independent human expert assessment.

Willy Nilsson directs and orchestrates the research. ChatGPT authored the
mathematics, formalizations, verification infrastructure and internal reviews,
with authorship exclusions in the independent review records. The root owns
the remaining source freeze, evidence runs and coordination updates. The
supervisor retains integration, scientific assessment, publication readiness
and all external submission decisions.
