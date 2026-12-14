# Verified cubic label optimality and actual four-frame threshold

## Outcome and exact source

The matching cubic label bound and its physical sharpness clause are complete
for the precise complementary coded-label construction. The final theorem
`Extensions.ObservationPhysicalLabelOptimality.exists_fourLab_exact_threshold_with_matching_bounds`
takes only `n>=1` and `k>=3`. It chooses the code and labels internally and
returns the same actual quantum pair's full inherited operational certificate,
actual four-frame blindness through k, first signal at k+1, and matching lower
and upper label/helper-size orders.

- Proof source: `c832b4ba6f676325a2af6d11d8016a1d9c134c1b`.
- Proof tree: `65355845fde9aea23d91846f62c6bc4ed420f3b8`.
- Base: `e0c9fee2894bab389770d179f208c4fb07064a35`, the completed PR26 evidence head.
- Branch: `formalize/2026-12-14-four-lab-label-lower`.
- Review: [PR28](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/28), stacked on PR26.

An evidence-only child registers these completed checks. No mathematical
source, dependency pin, verifier input or workflow is changed by that child.
The exact source hash above identifies the mathematical result; the evidence
child is its separate durable checking record.

## Exact mathematical scope

For every `k>=3`, `0<delta<=1/4`, and finite strictly positive normalized label
family with false mass at most delta and signed moments 2 through k zero,

```text
k^3/(2048*delta^2) <= card(L).
```

The actual Chebyshev cutoff, squared vanishing polynomial, interval estimates,
finite moment identity, restricted Cauchy--Schwarz step and integer rounding
are proved inside the argument. There is no supplied polynomial-witness or
cardinality premise. Both algebraic minima, with and without a nonzero next
moment, are attained and each lies between the displayed lower bound and
`131072*k^3/delta^2`. Their numerical equality and optimal numerical constants
are not asserted.

For a fixed binary full-row-rank coded core with a nonempty terminal-bit type,
positive normalized complementary labels, `falseMass<=delta<=1/4`, and
**k>=5**, actual persistent four-frame blindness through k is equivalent to
vanishing signed moments 2 through k. Literal four-copy and five-copy tests
recover moments two and three; the actual C marginal, normalization factors
and nonzero code contrast are derived. Higher necessity uses the previously
verified opposing-cycle observable. The forward proof derives its stable
range from the moment conditions and proves the C-only/four-frame Haar bridge.

Both physical feasible-count definitions use actual averaged-state equality;
the exact version additionally requires actual inequality at k+1. They do not
assume moments or a label-count bound. For every fixed such core, `k>=5` and
`0<delta<=1/4`, both physical minima are attained with the same uniform cubic
bounds. This is optimality within this complementary-label construction.

For the same internally selected quantum family, `d=2^n`, `n>=1`, `k>=3`,

```text
k^3*d^4/2048  <= number of labels <= 131072*k^3*d^4,
k^3*d^12/2048 <= dim(C)           <= 131072*k^3*d^12,
dim(D) = d^8.
```

The inherited certificate still supplies literal positive trace-one sources,
global unitary equivalence and equal spectra, identical reductions on every
proper subset of the four laboratories, the stronger C-only blindness, and an
invariant Hermitian witness at k+1. The actual high finite local protocol has
squared Bell fidelity at least `1-d^-2`; the actual low reset protocol gives
`1/d`; every CP/TP/completely-PPT-preserving channel on `BD | A(label,C)` has
low fidelity at most `(1+(81/128)^n)/d+d^-2`. The proved finite local grammar
and recursive integral closure are covered. The displayed intervals imply a
strict numerical gap for n>=2; the n=1 upper bound alone is too coarse.

Observation uses unknown local bases held fixed across the copies. Conversion
is the separately specified known-source task. Construction and algebraic
optimality remain valid at k=3,4; the physical reverse bridge is stated for
k>=5. See [CLAIM_MAP.md](CLAIM_MAP.md) and [claims.json](claims.json) for the
precise manuscript mappings, predicates and fully qualified theorem names.

## Actual completed verification

| Check | Local execution | Separate GitHub execution |
| --- | --- | --- |
| Strict source rebuild and declaration/type audit | 93 modules, all exit 0; 365.405 s | 93 modules, all exit 0; 299.915 s |
| Fresh imported-proof kernel replay | Exit 0; 1052.660 s | Exit 0; 622.331 s |
| Direct ConstantInfo-body audit | Exit 0; 143.111 s | Exit 0; 136.653 s |
| Main mathematical/configuration inputs | 98, bound to the exact proof source | All 98 identical |
| Supplemental verifier/workflow inputs | Three, bound to the same source | All three identical |
| Public theorem inventory | 1,124 records: 127 new, 997 reused | JSON bytes identical |
| Raw proof graph | 2,619 roots, 61,845 reachable declarations | Identical summary |

The environment audit lists 2,623 declaration records. The raw auditor
deduplicates actual roots by name: `ObservationRealLabelConditions.signedMoment.eq_1`
appears in four module metadata lists, and `ObservationLabelGrid.coefficient.eq_1`
in two. These account for the four repeated entries. The raw graph has zero
unsafe and zero partial declarations; its reachable axioms are exactly
`propext`, `Classical.choice`, and `Quot.sound`.

The local raw audit ran while the fresh replay was still running. Its original
receipt preserves that fact. The final fresh replay subsequently passed, and
[the source-binding record](verification/source-binding.json) checks both
completed outcomes separately. It also checks the actual compiled project
artifacts, source snapshots, log hashes, runtime entry-point hashes, and all
nine dependency revisions and tracked-source cleanliness after the replay.
No original receipt was edited to add a source binding or a successful status.

Hosted run: [49386536518](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49386536518).
Job: `151999001892`. Artifact: `16809615398`.
The downloaded ZIP has SHA-256
`3e265405e2dd20ff94b48e0e6d944313062114564e6df08998a0ec9c16a31c07`;
all 101 files are retained verbatim. GitHub checked synthetic merge
`184df755c0efd0c24c3d1812df8ed5972f3ad2a1`, whose tree equals the frozen
proof-source tree. [The hosted binding](verification/hosted-check.json) records
that identity and the exact local/hosted comparisons. The original source
run's research, coordination and dedicated proof workflows all passed.

The source reviews identify who reviewed which authors' work and the exact
hashes. The [completed evidence review](reviews/completed-evidence-independent-review.md)
independently examines the actual logs, receipts, source bindings and artifact.
The repository suite passed 153 tests, and exact finite-example checks and
coordination/history/dashboard gates passed. These tooling checks do not
replace the mathematical proof replay. The `labelsize` theorem and complete
lower proof were compared with the discovery and current research revisions;
the named manuscript block is byte-identical across those versions.

## Reproduction and trust boundary

The full commands are in [README.md](README.md). Check out proof source
`c832b4ba6f676325a2af6d11d8016a1d9c134c1b`, keep its verification inputs fixed,
and use fresh output directories. Run the packet's `verify.py` followed by
`verification-extra/run_raw_audit.py` with the exact source SHA. The verifier
rebuilds the whole 93-module closure with strict flags, audits the actual
import/declaration inventory and replays the imported safe proofs from an
empty environment. The raw runner separately authenticates the source and
checks stored types/bodies without relying on exported axiom metadata.

All 70 inherited mathematical modules retain their original source pins.
Lean is 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib
is `0df444a360eaa60ab8c11dca51a86af692955474`; all nine package revisions are
locked. Compiled external imports were reused rather than every dependency
being rebuilt and authenticated from source. The same Lean kernel implements
the separate fresh replays. The raw auditor's implementation, runtime and
imported declaration representation remain trusted. Entry-point hashes do
not authenticate the entire compiler/cache distribution. These are machine
proof checks and independent AI reviews, not independent human peer review
or an independently implemented proof kernel.

## Completion boundary and coordination

The cubic label-count problem, its stated k>=5 physical sharpness, and their
same-family quantum composition are complete. Unrestricted quantum dimension
optimality, physical necessity at k=3,4, a fixed-error discrimination guarantee,
a representation theorem for every jointly measurable adaptive policy, exact
type-one erasure attainment and later estimation claims remain separate.
No whole-manuscript completion or publication-readiness claim follows from
this packet alone.

The latest other-chat handoffs and public reservations were checked before
work and publication. Repetition-types and the Bell strong converse remain
with their current researchers. Previous proof/evidence packets, manuscripts,
main and the registered-claims-only proof queue remain unchanged. This result
is registered through P1 issue12, the bounded task/brief, and the explicit
packet claim register with the exact source and evidence.

Willy Nilsson directs and orchestrates. ChatGPT performed this formalization,
verification and internal review, preserving the original research sources.
The supervisor retains integration, scientific assessment and external
publication decisions.
