# Four-laboratory cubic label optimality and exact four-frame thresholds

## Verified result and exact source

The matching cubic label bound, actual observation-to-moment bridge in its
stated range, attained algebraic and physical minima, and the same-source
quantum threshold are verified. Both the local and separate GitHub executions
completed the strict rebuild, declaration/type audit, fresh imported-proof
kernel replay, and direct proof-body audit.

- **Proof source:** `c832b4ba6f676325a2af6d11d8016a1d9c134c1b`.
- **Proof tree:** `65355845fde9aea23d91846f62c6bc4ed420f3b8`.
- **Review:** [PR28](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/28), stacked on PR26.
- **Full scope and handoff:** [CLAIM_MAP.md](CLAIM_MAP.md), [HANDOFF.md](HANDOFF.md).
- **Exact theorem register:** [claims.json](claims.json), with all 127 new public theorem records and separate accounting of 997 reused records.
- **Original evidence:** [source binding](verification/source-binding.json), [hosted binding](verification/hosted-check.json), and [actual printed definitions/signatures](verification/EXPLICIT_STATEMENTS.md).

| Check | Local | Separate hosted execution |
| --- | --- | --- |
| Strict rebuild and declaration/type audit | 93 modules, exit 0; 365.405 s | 93 modules, exit 0; 299.915 s |
| Fresh imported-proof kernel replay | Exit 0; 1052.660 s | Exit 0; 622.331 s |
| Direct proof-body audit | Exit 0; 143.111 s | Exit 0; 136.653 s |

The full closure has **93 project modules: 23 new modules, including the audit,
and 70 pinned inherited mathematical modules**, with 75 direct Mathlib roots.
Both environments have identical 98 main inputs, three supplemental inputs,
1,124 theorem records and raw audit summaries. The raw graph has 2,619 distinct
project roots and 61,845 reachable declarations; its only axioms are
`propext`, `Classical.choice`, and `Quot.sound`. No reachable declaration is
unsafe or partial. These counts describe the checked closure and reuse, not
whole-manuscript completeness.

The hosted checkout was synthetic merge
`184df755c0efd0c24c3d1812df8ed5972f3ad2a1`, with exactly the proof-source tree.
The downloaded artifact's digest was checked, and all 101 files were retained
verbatim. Source reviews identify author independence and exclusions; the
[completed evidence review](reviews/completed-evidence-independent-review.md)
assesses the actual receipts and their source binding. The trust boundary and
remaining scientific scope are explicit below and in the handoff.

## 1. Uniform cubic bounds for the finite label problem

For a finite label set `L`, let `p : L → ℝ` be strictly positive and normalized,
and let `c : L → Bool` specify the sign. Write

\[
b=\sum_{c(\ell)=\mathrm{false}}p_\ell,
\qquad
s_j=\sum_{\ell\in L}(2\,\mathbf 1_{c(\ell)=\mathrm{true}}-1)p_\ell^j.
\]

The definition
`Extensions.ObservationLabelAdmissible.MomentFamily k δ p c` contains exactly
positivity, total mass one, `b ≤ δ`, and `s_j = 0` for `2 ≤ j ≤ k`.
It contains no cardinality bound and no polynomial witness. For every
`k ≥ 3` and `0 < δ ≤ 1/4`, the completed source theorem proves

\[
\boxed{\frac{k^3}{2048\,\delta^2}\le |L|.}
\]

The lower bound does not require `s_(k+1) ≠ 0`. Its exact Lean endpoint is
`Extensions.ObservationLabelLowerBound.label_count_lower_bound`.

The packet also defines two actual minimization problems on natural-number
label counts. `FeasibleCount` requires `MomentFamily`; `ExactFeasibleCount`
additionally requires a nonzero next moment. The inherited exact real-label
construction supplies feasibility and the upper bound. Both minima are
attained, and each separately satisfies

\[
\frac{k^3}{2048\,\delta^2}
\le L_{\min}\le
131072\,\frac{k^3}{\delta^2}.
\]

The statement for the second minimum uses its own exact-feasibility predicate.
The two numerical minima are not asserted to be equal, and the constants
are not asserted to be optimal. These results establish the uniform cubic
order, including the boundary case `k = 3`.

## 2. Actual four-frame blindness and physical minima

The source matrices are the same complementary labelled coded states
`realHighSource H p c` and `realLowSource H p c` used by the inherited packet.
At every copy count each laboratory has its own independently drawn unitary,
and that laboratory reuses its unitary across all copies. `fourTwirl` is the
literal matrix-valued integral against the product of the four normalized
Haar probability measures. The output retains all four laboratories.

`Extensions.ObservationMomentNecessity.FourFrameBlindThrough k H p c` means
equality of these actual four-frame averaged matrices for every `m ≤ k`.
For a fixed binary code `H : Matrix I J Bit`, with `I` nonempty and
`H.rank = Fintype.card I`, the final source proves

\[
\text{FourFrameBlindThrough}(k,H,p,c)
\quad\Longleftrightarrow\quad
s_2=\cdots=s_k=0
\]

under the explicit hypotheses **`k ≥ 5`, strict positivity, normalization,
and `falseMass p c ≤ δ ≤ 1/4`**. There is no supplied stable-range or
label-cardinality premise. The sufficiency proof derives the required
cardinality from the moment conditions.

The necessity proof uses literal four-copy and five-copy crossing tests to
recover `s₂` and `s₃`, together with the inherited opposing-cycle test for
every order at least four. The low-moment necessity theorem itself requires
positivity, normalization, a nontrivial full-rank code and actual equality
at four and five copies; it does **not** require a bound on the false mass.
The small-false-mass regime above is part of the stated equivalence and the
subsequent optimality results.

Two physical feasible-count predicates are defined using only the actual
quantum averages:

- `PhysicalFeasibleCount H k δ ℓ`: positive normalized labels on `Fin ℓ`,
  false mass at most `δ`, and actual four-frame blindness through `k`.
- `ExactPhysicalFeasibleCount H k δ ℓ`: those properties together with an
  actual inequality of the two four-frame averages at `k + 1` copies.

Neither definition contains moment equations or a cardinality premise.
For each fixed nontrivial full-rank code, **`k ≥ 5` and `0 < δ ≤ 1/4`**,
their feasible count sets equal the corresponding algebraic feasible count
sets. Consequently both physical minima are attained and each satisfies

\[
\boxed{\frac{k^3}{2048\,\delta^2}
\le L_{\min}^{\mathrm{physical}}\le
131072\,\frac{k^3}{\delta^2}.}
\]

This is optimality within the specified positive normalized
complementary-label coded construction. It is not a minimum over arbitrary
quantum states or arbitrary mechanisms for delayed observation.

## 3. One quantum construction with all stated properties

The strongest constructive endpoint is

```text
Extensions.ObservationPhysicalLabelOptimality.exists_fourLab_exact_threshold_with_matching_bounds
```

Its only mathematical inputs are natural numbers `n`, `k`, with **`n ≥ 1`
and `k ≥ 3`**. It selects the full-rank code and every label internally.
For `d = 2^n` and `δ = d^(-2)`, one and the same pair of source matrices has
the complete inherited `OptimizedFourLabCertificate`, the explicit
four-frame threshold, and the new lower size bounds:

| Property | Statement for the same selected witnesses |
| --- | --- |
| Quantum states | Both matrices are positive semidefinite and have trace one. |
| Geometry | Explicit global unitary equivalence, equal characteristic polynomials, and equal reductions on every proper subset of the four laboratories. |
| Observation through `k` | Equality of the actual C-only helper twirls and equality of the actual four-frame twirls at every `m ≤ k`. |
| First signal | Inequality of the actual four-frame averages at `k+1`, with the inherited invariant Hermitian witness. |
| Labels | `k^3*d^4/2048 ≤ ℓ ≤ 131072*k^3*d^4`. |
| Actual helper C dimension | `k^3*d^12/2048 ≤ dim(C) ≤ 131072*k^3*d^12`. |
| Actual helper D dimension | `dim(D) = d^8`. |
| High-source protocol | An actual finite local protocol with squared full-Bell fidelity at least `1 - d^(-2)`. |
| Low-source protocol | An actual reset protocol with squared full-Bell fidelity exactly `1/d`. |
| Low-source converse | Every CP, TP, completely PPT-preserving channel across `BD \| A(label,C)` has squared full-Bell fidelity at most `(1+(81/128)^n)/d + d^(-2)`. |

The observation experiment uses unknown local bases held fixed across copies.
The conversion certificate concerns the separately specified known-source task.
The channel converse includes the proved finite adaptive local protocol
grammar and recursive local-integral closure. The displayed fidelity bounds
give a strict numerical separation for `n ≥ 2`; at `n = 1`, the displayed
low-source upper bound is too coarse for that conclusion.

The constructive threshold remains valid for `k = 3` and `k = 4`.
The physical converse and physical minima above are proved from `k = 5`.
The lower bound for the selected construction at `k = 3,4` follows from
its internally obtained moment conditions, without claiming physical
necessity of all those conditions at those copy thresholds.

## 4. Proof components and how they connect

The lower-bound proof internally constructs the Chebyshev cutoff polynomial

\[
V_{h,a}(x)=\frac{a}{2h^2}\frac{1-T_h(1-2x/a)}{x},
\qquad h=\lfloor k/4\rfloor,
\]

using `Polynomial.divX`, including its value at zero. For `h ≥ 1`, `a > 0`
it proves `V(0)=1`, degree at most `h-1`, and, on `[0,a]`,
`0 ≤ V ≤ 1` and `x*V(x)^2 ≤ a/h^2`. The derivative and mean-value estimates
are discharged against the pinned Mathlib Chebyshev library.

The finite witness then constructs the squared polynomial vanishing at all
negative labels larger than `a = b/h`, combines it with the cutoff, and
uses the exact moment equations. Cauchy–Schwarz is applied after restricting
to the small positive labels; values beyond the cutoff are handled by sign
and vanishing arguments. All degree, denominator and cardinality conditions
are proved. The resulting bound is `(1-2*b)^2 ≤ |L|*b^2/h^3`; explicit integer
arithmetic gives `1/2048`, with a separate second-moment argument for `k=3`.

The physical bridge has three distinct parts:

1. **C-only equality implies four-frame equality.** A complete basis
   regrouping identifies the actual C conjugation. Continuous linearity
   transports its Haar integral; Fubini evaluates the product Haar law
   with C first. This generic matrix theorem needs no density or dimension
   assumptions.
2. **Actual crossing tests recover the low moments.** Literal four-copy and
   five-copy permutations are reduced to open two-cycle matrix products.
   In the fifth copy, tracing A, B and D inserts the actual C marginal.
   The labelled-state marginal, normalization, label powers and strictly
   nonzero full-rank code contrast are proved from the original entries.
   Equality of the tests forces the second and third signed moments to
   vanish. No crossing coefficient or marginal formula is assumed.
3. **The equivalence has no hidden size premise.** An internal vanishing
   polynomial proves `k ≤ card L` from `MomentFamily` and `δ ≤ 1/4`.
   This discharges the helper twirl's stable-dimension gate before composing
   with the generic four-frame reduction. Higher necessity uses the actual
   opposing-cycle observable from the inherited source.

### Central exported endpoints

| Fully qualified theorem | Scope |
| --- | --- |
| `Extensions.ObservationLabelLowerBound.label_count_lower_bound` | Uniform lower bound for every admissible finite label family, `k ≥ 3`. |
| `Extensions.ObservationLabelOptimality.exists_minimum_count_bounds` | Attained algebraic minimum with both uniform bounds. |
| `Extensions.ObservationLabelOptimality.exists_exact_minimum_count_bounds` | Attained algebraic minimum requiring a nonzero next moment. |
| `Extensions.ObservationFourFrameReduction.fourTwirl_eq_of_helperView_jointTwirl_eq` | Actual C-only equality implies actual four-frame equality at the same copy count. |
| `Extensions.ObservationCrossingMomentFive.fiveContraction_eq` | Actual five-copy contraction equals the product trace with its internally computed C marginal insertion. |
| `Extensions.ObservationCrossingMomentNecessity.signedMoment_two_three_of_fourTwirl_eq` | Actual four- and five-copy equality forces `s₂=s₃=0`. |
| `Extensions.ObservationPhysicalLabelOptimality.fourFrameBlindThrough_iff_moments` | Physical equivalence for `k ≥ 5` in the stated small-false-mass regime. |
| `Extensions.ObservationPhysicalLabelOptimality.physical_label_count_lower_bound` | Universal count bound from actual physical blindness in this construction. |
| `Extensions.ObservationPhysicalLabelOptimality.exists_physical_minimum_count_bounds` | Attained physical blindness minimum with both bounds. |
| `Extensions.ObservationPhysicalLabelOptimality.exists_exact_physical_minimum_count_bounds` | Attained physical exact-threshold minimum with both bounds. |
| `Extensions.ObservationPhysicalLabelOptimality.exists_fourLab_exact_threshold_with_matching_bounds` | Internally selected quantum pair with the full certificate, exact four-frame threshold and matching size bounds, `n ≥ 1`, `k ≥ 3`. |

## 5. Exact reproduction of the frozen source

Use a checkout of proof-source commit
`c832b4ba6f676325a2af6d11d8016a1d9c134c1b`. Run the following from the
repository root after that checkout. Do not edit proof,
configuration or verification inputs during a run. Output directories must
be new or empty, and normal Python assertion checking must be enabled.

### Clean checkout with its own locked dependencies

```bash
set -euo pipefail
FOURLAB_PROOF_SHA="$(git rev-parse HEAD)"

git fetch --no-tags origin \
  76aeb0c4f84e9919bf46b914b50e2b95efa45afe \
  02ce4fcf8c394fa73c7caa250ad9c7529eb0437f \
  74e818eebaff252e0b3a43f116f5782aa0da1e73 \
  e215e5e7b592105079254634c57e9bf46d420b02

mapfile -t roots < <(python3 -B research/four-lab-label-lower/verify.py --mathlib-roots)
((${#roots[@]} > 0))
lake exe cache get "${roots[@]}"
git diff --exit-code -- lean-toolchain lake-manifest.json lakefile.toml

lake env python3 -B research/four-lab-label-lower/verify.py \
  --output build/four-lab-label-lower-verified

lake env python3 -B research/four-lab-label-lower/verification-extra/run_raw_audit.py \
  --proof-source-commit "$FOURLAB_PROOF_SHA" \
  --receipt build/four-lab-label-lower-verified/verification.json \
  --output build/four-lab-label-lower-raw-audit
```

The pinned toolchain is Lean **4.33.1**, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib is pinned at
`0df444a360eaa60ab8c11dca51a86af692955474`. The manifest supplies every other
dependency revision. The verifier checks the installed toolchain and exact
dependency revisions itself.

### Current workspace using the existing read-only dependency cache

From `/workspace/scratch/82c5879e09ef/observation-lower`, after freezing and
checking out the exact source commit, the equivalent local commands are:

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

The cache and other worktrees are not modified by these two verifier commands.
Use a new output suffix for a fresh attempt. A development compilation is
useful while constructing the proofs, but it is not the clean combined replay
specified here.

### What the checks establish

`verify.py` resolves the complete audit import closure, requires exact
agreement between all inherited module/path pairs and [UPSTREAM.json](UPSTREAM.json),
and authenticates those pins against their original Git commits. It takes
new source snapshots, constructs an isolated Lean import path, compiles each
project module with `autoImplicit=false` and warnings as errors, inspects all
imported project declarations, and runs `leanchecker --fresh -v` on the combined
audit in a separate process. It rechecks immutable inputs after the replay.

The separate raw-body program inspects actual `ConstantInfo` bodies and
dependencies, including private and generated project roots. Its runner
authenticates every mathematical source, main configuration input, raw audit
program, raw runner and workflow against the exact supplied source commit,
and guards the checked source and compiled artifacts during execution. Its
success does not replace the main fresh-replay result. Inspect the actual
unsafe/partial declaration counts as well as the allowed-axiom set.

The dedicated [workflow](../../.github/workflows/four-lab-label-lower.yml)
uses the same strict gates on a separate runner and preserves JSON receipts,
TXT markers and logs, including on failure. For a stacked pull request,
default checkout uses the synthetic merge commit. The evidence record must
bind that checked source to the frozen proof source; merely sharing a PR
number does not establish that binding. Preserve the downloaded artifact
verbatim and verify its ZIP digest. The artifact contains checking records,
not the compiled dependency cache or every compiled project artifact.

## 6. Scope and trust boundary

- The algebraic bounds and constructive quantum threshold hold from `k=3`.
  The proved physical equivalence and physical minima require `k≥5`.
  This packet does not resolve the unrestricted physical necessity question
  at thresholds `k=3,4`.
- Physical optimality is confined to the stated complementary-label coded
  class with strictly positive normalized labels. No universal dimension
  lower bound over all quantum constructions is claimed.
- A nonzero first signal proves inequality of the averaged matrices. It is
  not a fixed-error statistical discrimination guarantee.
- The operational converse covers the compiled channel class and its proved
  local subclasses. An unrestricted jointly measurable adaptive-policy
  representation theorem, exact type-one erasure attainment and subsequent
  estimation consequences remain outside this packet.
- Fresh replay uses Lean's own kernel in another process, not an independently
  implemented kernel. Compiled external imports are reused after revision and
  tracked-source checks; all dependency sources are not rebuilt and their
  compiled cache is not authenticated from source.
- The raw auditor remains an executable check whose implementation, Lean
  runtime and imported declaration representation are trusted. Source
  authentication and independent inspection do not remove that boundary.
- The source reviews are internal AI reviews. They are not independent human
  expert review, publication readiness or external scientific acceptance.

## 7. Provenance and coordination

The manuscript target is theorem `labelsize` in
[observation.tex](../observation-thresholds/observation.tex), together with
the actual observation bridge needed for its physical interpretation.
The packet is stacked on [PR26](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/26).
Its exact base is `e0c9fee2894bab389770d179f208c4fb07064a35`, the completed
PR26 evidence head; the inherited real-label mathematical source is pinned
to `e215e5e7b592105079254634c57e9bf46d420b02`. All 56 earlier provenance rows
are preserved, and all 14 prior-round mathematical modules are added as exact
pins. The old label-size audit is not imported as a mathematical dependency.
No earlier proof packet, verifier, manuscript or submitted edition is edited.

Branch: `formalize/2026-12-14-four-lab-label-lower`.
The bounded [task](../tasks/2026-12-14-four-lab-label-lower.json) and
[brief](../briefs/2026-12-14-four-lab-label-lower.json) carry the root's
coordination and evidence updates. The initial fetched preflight was
`2026-12-14T19:48:15Z`. The before-publishing preflight at
`2026-12-14T20:26:38Z` observed the completed repetition-tensor head
`a48eff648186edf222e1e59e0f755e69595140fe`, the disjoint repetition-types
reservation `5a643c3e49af25fef9aad3ea118488a7f1c3ffa2`, and the Bell
strong-converse reservation `00d46c528ad2d6e9f7ef441a19d1f791540be220`.
This branch and its base were unchanged. The other workstreams retain those
tasks; no overlapping unpublished work is claimed to have been inspected.

Willy Nilsson directs and orchestrates the research. ChatGPT performs the
mathematics, formalization, verification and internal reviews. The supervisor
retains integration, scientific assessment, publication readiness and all
external submission decisions.
