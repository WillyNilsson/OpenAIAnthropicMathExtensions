# Scientific claim map: real labels and polynomial helper dimension

## Source and target

The source is `research/observation-thresholds/observation.tex`, specifically
the upper-bound proof of `labelsize`, equation `movelabels`, and the conclusion
of `allorders`. The source was reviewed at inherited revision
`08f9402f9e7ddcdc691978c0353fa164b61276c7`; the original P1 request is issue 12.
The target mathematical statements were already compared against discovery
revision `0ea48977eb5831fd03b8fa08d5ce628e680fb21a` in the preceding packet.

The label theorem is uniform in every integer `k >= 3` and every real
`0 < delta <= 1/4`. It constructs strictly positive normalized real weights
and a Boolean assignment on an actual finite type. With negative mass `b`
and signed moments `s_j`, its conclusions are

```
b <= delta
s_j = 0 for 2 <= j <= k
s_(k+1) != 0
k <= number_of_labels <= 131072 * k^3 / delta^2.
```

The lower cardinality condition here discharges the stable-dimension
condition in the Haar argument. It is not the matching cubic lower bound
from the manuscript's separate optimality argument.

## Exact source-to-proof correspondence

| Obligation | Formal source and exported endpoint | Interpretation |
| --- | --- | --- |
| Literal half-integer-square nodes and integer multiplicities | `ObservationLabelGrid`: `baseNode`, `nodeMultiplicity`, `addedMultiplicity`, `NodeBox` | `x_i = h(i-1/2)^2`, `L_i = ceil(k^3/(i^3 sqrt(i)))`, `N = ceil(65536 k^3/delta^2)`, `h = delta/(4k^3)` |
| Noncollision, positivity, and separation from new weights | `box_distinct`, `box_pos`, `t_lt_node` | Every denominator in the actual field stays nonzero inside the literal closed box. |
| Initial and moving Lagrange coefficients | `ObservationLabelLagrange.base_coefficient_bound`, `coefficient_bound` | The actual products satisfy `abs(ell_i) <= 8/i` uniformly on the box and time interval. No coefficient bound is supplied as a premise to the final construction. |
| Quantitative finite sums | `ObservationLabelElementary`, `ObservationLabelPerturbationSums` | Exact finite telescoping and product inequalities replace the manuscript's exponential estimates. |
| Bounded differential equation | `ObservationLabelODE.exists_bounded_solution_of_contDiffOn`, `ObservationLabelFlow.exists_node_curve_of_coefficient`, `ObservationRealLabelExistence.exists_node_curve` | Joint smoothness, compact-box Lipschitz control, the sup-norm speed bound and the time budget give an actual curve. The final wrapper supplies the proved coefficient estimate. |
| Exact cancellation | `ObservationLabelInterpolation.sum_coefficient_mul_pow`, `ObservationLabelMomentsExact.momentDifference_eq_zero` | Differentiation gives the literal Lagrange interpolation residual, which is exactly zero in all required orders. |
| First nonzero moment | `first_remainder`, `signed_first_remainder`, `signed_nextMoment_pos`, `nextMoment_ne_zero` | The next residual is the nodal polynomial. Its parity-oriented derivative is strictly positive in the interval interior, giving a nonzero endpoint. |
| Actual repeated labels and normalization | `ObservationRealLabelAssembly.assembled_label_conditions` | The finite sum type expands every multiplicity. Normalization preserves all exact power-sum statements and reduces the negative mass. |
| Mass and count estimates | `ObservationLabelCounts.base_mass_le`, `addedMultiplicity_ge`, `label_count_le` | Integer ceilings and finite sums give the original parameter scale and explicit absolute constant `131072 = 2^17`. |
| Uniform label existence | `ObservationRealLabelExistence.exists_real_labels`, `exists_fin_real_labels` | All mass, moment, positivity, cardinality, coefficient and ODE obligations are discharged internally. |
| Quantum interpretation | `ObservationRealLabelQuantum.RealFourLabCertificate` | The same actual coded source matrices have the state, spectrum, proper-marginal, observation, protocol and PPT-converse properties. This intermediate composition visibly takes the exact label contract as input. |
| Complete polynomial-dimension endpoint | `ObservationFourLabPolynomial.exists_fourLab_polynomial_separation` | Only `n >= 1` and `k >= 3` are premises. Both the actual good binary code and actual real labels are selected internally. |

## The actual quantum endpoint

For `d = 2^n`, the final certificate uses a full-rank binary `n` by `4n`
code and one pair of literal four-laboratory density matrices throughout.
It records positivity and trace one; an explicit global unitary conjugation
and equal characteristic polynomials; equal reductions on every proper
subset of laboratories; equality of the C-only persistent-Haar experiment
through `k` copies; a difference of the four-frame experiment at `k+1`;
and an invariant Hermitian witness for that difference.

The actual high finite local protocol has Bell overlap at least `1-d^-2`.
The actual reset protocol on the low source has overlap exactly `1/d`.
Every completely positive, trace-preserving, completely PPT-preserving
channel across the `BD | A(label,C)` cut has low-source overlap at most

```
(1 + (81/128)^n)/d + d^-2.
```

The stated fidelity inequalities hold for n >= 1. They guarantee a strict
numerical gap for n >= 2; at n = 1 the displayed upper bound alone is too
coarse for that conclusion.

The natural-number dimensions are `dim(D) = d^8` and
`dim(C) <= 131072*k^3*d^12`. The quantum dimensions and the fidelity
statements use the same labels, code and source pair.

## Proof changes and limits

The parameters and original coefficient constant are unchanged. The proof
uses finite product estimates and a bounded Picard fixed point instead of
exponentials followed by continuation. It proves the sufficient displacement
bound `rho`, without needing the manuscript's sharper `rho/2` intermediate
estimate. The false raw mass is bounded by `delta` using the sufficient
finite sum `sum i^2 <= k^3`. These changes preserve all endpoint claims.

This packet proves the upper construction. It does not formalize the
matching `Theta(k^3/delta^2)` label-count lower bound, a universal lower
bound on arbitrary quantum constructions, representation of all jointly
measurable continuous adaptive policies, exact type-one erasure attainment,
full-rank perturbation consequences, or the later estimation corollaries.
The selected real labels are mathematical existence witnesses; this is not
an executable numerical ODE solver or an approximate moment certificate.

## Evidence boundary

The verifier prints actual theorem types, recompiles all project modules in
one isolated closure, audits recursive axioms, and invokes a fresh kernel
replay. A separate direct-body audit traverses the actual imported
`ConstantInfo` expressions instead of trusting exported axiom metadata.
Only completed receipts and their source bindings establish which checks
have passed. Read `HANDOFF.md` and the retained evidence for the frozen
commit, actual outcomes, and remaining toolchain/cache trust assumptions.
