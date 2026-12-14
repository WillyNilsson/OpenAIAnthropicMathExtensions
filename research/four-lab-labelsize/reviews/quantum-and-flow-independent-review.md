# Independent semantic review: real-label flow and quantum composition

Date: 2026-12-14. Reviewer: `coded_core_design`.

This is an AI semantic review, not a human expert review and not a fresh
kernel-replay receipt. The reviewer did not author the ODE, Flow, PerturbationSums, Counts,
Assembly, Conditions, Quantum, or final certificate modules reviewed here.
The reviewer did author `ObservationLabelGrid` and
`ObservationLabelLagrange`; those files are therefore excluded from this
review's independence claim and have a separate review by another agent.

## Finding

No mathematical defect or unsupported scientific premise was found in the
reviewed construction. The final declaration
`ObservationFourLabPolynomial.exists_fourLab_polynomial_separation`
selects both the code and the real labels internally. Its external hypotheses
are exactly `n >= 1` and `k >= 3`. The real-label existence result supplies
positivity, normalization, exact moments, a nonzero next moment, false-label
mass, and both cardinality bounds; these are not assumed by the final
existence theorem.

The intended physical interpretation is consistent with the manuscript's
`allorders` theorem and the upper-bound construction in `labelsize` and
`movelabels`. The operational and continuous-policy scope qualifications below
remain necessary. No claim is made here that every theorem in the manuscript
has been formalized.

## Sources inspected

Paths below are relative to `research/four-lab-labelsize/Extensions`.

| Source | SHA-256 of inspected bytes |
|---|---|
| `ObservationLabelODE.lean` | `0e0628242213d92794945c1389f44c7407f7a24ee068f2e1ba588b7bcb49e600` |
| `ObservationLabelFlow.lean` | `7ebb395806014fb975d82a646e6836a4f7ccd0c039e6303416ac5c9adaa9507a` |
| `ObservationLabelPerturbationSums.lean` | `c4db4895839fe8631885c94a7447eff421fa57201e946eac031f77b187795c89` |
| `ObservationLabelCounts.lean` | `5f6d0d5202b575cc9d4cc571e56f5408e8ea31fb7019bd4e96c99ec1c7a15228` |
| `ObservationRealLabelAssembly.lean` | `0b8f4ddce9e35d3d4243e0aa878cc239cc4d4f5f325ff98a21e1e49bd82cc7ba` |
| `ObservationRealLabelConditions.lean` | `62a53bd9562951cc89dd46b19b43a4ba809fd10ace7f479bddea92af2077c4ba` |
| `ObservationRealLabelQuantum.lean` | `33da6739208dcd8c9efe96eedcf49edeeed0de66b8092cf6ff4793bde9c783cb` |
| `ObservationRealLabelExistence.lean` | `12aac49a5ce8e6dd1b7ba00c299837e64b284b6740ad56ae4e78c9211dd5c322` |
| `ObservationFourLabPolynomial.lean` | `115a437ade45bfe3d8aad35a6cbbebe97e023fce4b2d47cca999036acc1c46a2` |

For all nine rows, the reviewer recomputed the hashes and confirmed
that the local strict-build success markers match these exact bytes. This
does not substitute for the complete clean build, axiom audit, or fresh
imported-closure replay. The final aggregation now has a matching successful
strict-build marker and an empty success log. Its finite-function cardinal
normalization changes no theorem statement or scientific premise. The nine
hashes also agree with `build/proof-source-freeze.json`. The separate complete
clean build and fresh imported-closure replay were still running at this
review checkpoint; this review does not assert their completion.

The reviewer also inspected the inherited, unchanged
`ObservationOperationalDecoder`, `ObservationFiniteLOCC`,
`ObservationLabeledCover`, `ObservationCodedFidelity`, and
`ObservationFourLabBlindness` interfaces, and the manuscript statement and
construction in `research/observation-thresholds/observation.tex`.

## Bounded flow

`ObservationLabelODE.exists_bounded_solution` extracts the actual fixed point
from mathlib's `ODE.FunSpace`. It exports the range bound retained by that
construction, rather than merely obtaining a solution of a totalized rational
vector field. The global real-parameter curve is extended by the interval
projection; the ODE is claimed only within the actual interval. The extension
does not supply an unjustified differential equation outside the interval.

The joint `C¹` hypothesis is used on the compact convex time-box to derive a
finite uniform Lipschitz constant. The construction imposes the speed bound
times interval length condition required by `IsPicardLindelof`. It does not
silently assume a small Lipschitz constant times interval length.

The actual flow has node space `Fin (k-1) -> Real`, with its ordinary supremum
norm. Consequently the componentwise velocity estimate introduces no extra
factor of `k`. `scaledField` divides the literal moving-node equation by
`h * sqrt(i)`. Its regularity proof derives every nonzero denominator from
positive multiplicities, positive node scales, positive nodes, and injectivity
inside the closed box. Its speed estimate is

\[
 M=64/(h^2k^3)=1024k^3/\delta^2,
 \qquad M/N\le1/64.
\]

Here `N` is the actual natural ceiling from the manuscript. Rescaling the
Picard curve gives the literal equation

\[
 y_i'=-Nt\,\ell_i(t;y)/(L_i y_i)
\]

and retains `NodeBox` at every time. The unconditional existence wrapper
applies the proved coefficient estimate on `0 <= t <= 1/N <= h/128`.
There is no remaining flow-existence, noncollision, or coefficient-bound
hypothesis in `exists_real_labels`.

The independent review also checked the actual finite reindexings in
`ObservationLabelPerturbationSums.denominator_sum_bound`. The lower nodes
reflect bijectively to `1,...,i-1`, giving the harmonic contribution at most
`4*rho`. The upper nodes shift bijectively to `1,...,m-i`; monotonicity of
the square root bounds them by the inverse-three-halves contribution at
most `6*rho`. Their disjoint union is exactly the original erased interval,
including the boundary cases. Thus the exported `10*rho` bound does not
omit any denominator or rely on an infinite-series convergence assumption.

## Literal labels, normalization, and count

The label type is exactly

```text
Fin N + ((Sigma i : Fin (k-1), Fin (L_i)) x Bool).
```

Each repeated weight has its own orthogonal classical label. New labels have
raw weight `T=1/N` and color `true`; moving nodes have weight `y_i(T)` and
color `true`; fixed nodes have weight `x_i` and color `false`. The normalizer
is the sum of all these weights. Its proved lower bound `1 <= Z`, together
with strict positivity, is sufficient; a separate proof of `1 < Z` is not
needed for the target conclusion.

The assembly proves literal finite-sum identities for total mass, false
mass, and every signed power. In particular normalization divides the
degree-`j` signed moment by the same nonzero `Z^j`. Exact cancellation and
the nonzero next moment therefore survive normalization. Only degrees
`2,...,k` are required to vanish. No first-moment cancellation is inserted.
The next-moment interface is `!= 0`, which correctly permits the parity
orientation of the moving-node remainder.

The count proof uses actual natural ceilings, not arbitrary supplied
multiplicities. It deliberately uses the loose estimate
`sum i^2 <= k^3`, yielding fixed raw negative mass at most `delta` with the
unchanged scale `h=delta/(4*k^3)`. This is sufficient for the manuscript's
claim and does not change any final parameter. The resulting bounds are

\[
 k\le N\le |L|=N+2\sum_i L_i
 \le131072\,k^3/\delta^2.
\]

The lower cardinality bound is proved from `N`; it is not added as an
unjustified Haar-dimension premise. Reindexing onto `Fin(card L)` preserves
the literal weights, colors, signed moments, and both bounds.

## Same physical sources throughout

The quantum module uses the inherited coded density matrices, with the
orthogonal label retained in laboratory C. `realHighSource` assigns core
type zero to `c=true`; `realLowSource` reverses only this assignment, leaving
each weight and its label unchanged. This matches the analytic construction:
the high source places type zero on mass at least `1-d^-2`, while the low
source places type zero only on the small false-label mass.

The same `H`, `p`, and `c` occur in positivity, unit trace, explicit global
unitary conjugation, characteristic-polynomial equality, every proper
four-party reduction, all lower-copy averaged states, the first distinguishing
signal, and the operational inequalities. The global conjugating unitary is
a spectrum certificate; it is not presented as a local conversion protocol.

The lower-copy Haar average retains all other systems and integrates one
unitary on the entire enlarged C laboratory, reused at every copy. Its
dimension premise is derived from `m <= k <= card L` and the nonempty
quantum helper. The first signal uses the full C cycle and opposite full D
cycle, with the actual terminal pair swaps, and the proved nonzero label
moment. Its distinguishing Hermitian observable commutes with every product
of persistent local frames. No supplied witness gap or equality of actual
averaged matrices appears in the final existence hypotheses.

The good binary code is selected by the existing proved full-rank existence
theorem. The actual register dimensions are

\[
 d=2^n,\qquad \dim D=d^8,\qquad
 \dim C=|L|d^8\le131072\,k^3d^{12}.
\]

The C estimate includes the full quantum register and its orthogonal label;
it is not merely a bound on the number of labels.

## Operational interpretation and remaining scope

`bellOverlap` is the expectation of the normalized rank-one projector onto
the full dimension-`d` Bell state. Thus it is the unconditional squared
fidelity used by the manuscript. Every outcome is included in the decoder,
reset channel, and trace-preserving converse. No success-conditioned branch
or smaller Bell target is substituted.

The high decoder measures C, communicates that record, measures D, and
applies the announced phase correction at B. The inherited exact
`leftDecoderKraus_apply` and `cutDecoderKraus_factor` identities make its
four-laboratory local form explicit; A is unchanged. The typed
`FiniteLOCC` membership is expressed on the grouped `BD | AC` input cut.
The low reset protocol is also an actual complete local map. The final
certificate proves an achievable high overlap at least `1-d^-2` and an
achievable low baseline exactly `1/d`.

The upper bound quantifies over all finite-dimensional completely positive,
trace-preserving, completely PPT-preserving channels on the same
`BD | A(label,C)` cut. The explicit `labelCut` equivalence retains the label,
and its transpose identity is the actual B,D partial transpose. This is a
larger operational class than separate-laboratory local protocols. The
inherited finite adaptive Kraus-instrument grammar is included by a proved
theorem; its branch-dependent finite dimensions allow finite ancillary memory.
The resulting channel-level bounds entail the corresponding supremum bounds
for that encoded class, without an assertion of optimal-protocol attainment.

The following are not established by this packet:

- Representation of every abstract continuous-outcome, globally measurable
  adaptive policy. `LocalIntegralClosure` remains the explicitly delimited
  recursive integral converse class, not an exact language for all such
  policies.
- The exact type-one erasure-achievability equality in `codefidelity`, or
  exact weighted optimal-fidelity identities. The proved majorant upper
  bound and concrete high/reset maps suffice for the present inequalities.
- The matching lower bound in the manuscript's `Theta(k^3/delta^2)` label-size
  theorem, or a lower bound for unrestricted quantum constructions.
- A finite-error discrimination guarantee from the nonzero `k+1` signal,
  an optimal success probability at that order, or numerical evaluation of
  the real label weights.

These are scope limits, not counterexamples to the proved upper-dimensional
construction. This review found no scientific change to the original grid
parameters or the four-laboratory inequalities.
