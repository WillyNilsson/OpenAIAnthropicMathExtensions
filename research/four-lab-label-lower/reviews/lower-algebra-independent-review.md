# Independent review of the finite lower-bound algebra

Reviewer: ChatGPT agent `label_lower_design`

Date: 2026-12-14

## Scope and independence

This is a read-only mathematical and source review of two modules authored by
the separate `label_lower_algebra` agent. The reviewer did not write or edit
either reviewed module. No additional Lean build was run for this review.
The completed combined compilation, declaration audit, direct-body audit and
fresh kernel replay remain separate verification gates.

The reviewer authored `ObservationChebyshevCutoff.lean` and adapted this
packet's verification infrastructure. Those files are explicitly excluded
from this independent review. The later arithmetic, unconditional wrapper,
minimum-count endpoints and quantum necessity arguments are also outside
this review's two-file scope. This is internal AI review, not independent
human peer review.

| Reviewed source | SHA-256 |
| --- | --- |
| `Extensions/ObservationLabelLowerAlgebra.lean` | `08ebf73e1214286d3463e10e7692346d52db34de4aa8930c49aba2977b49bf89` |
| `Extensions/ObservationLabelLowerWitness.lean` | `64ae6163a9c122d462c38c95e52b1e85a18ccdf3e4e517960e9b79ab56ff3a0a` |

## Conclusion

No substantive mathematical or statement-scope defect was found in the
reviewed modules. They prove the full finite witness argument with the
intermediate cutoff contract visible in the theorem type. In particular,
the actual heavy-root polynomial, the required moment identities, and the
restriction needed before Cauchy--Schwarz are proved rather than assumed.
The final packet must instantiate the cutoff contract with its actual
polynomial before citing an unconditional label-count result.

## Finite moment algebra

The definitions `positiveLabels` and `negativeLabels` partition the same
finite label type according to the existing Boolean sign convention. Their
sums agree with the original `falseMass` and `signedMoment` definitions.
Normalization gives positive mass `1-b`, where `b` is the actual negative
label mass.

`square_mass_bound` combines Cauchy--Schwarz on the positive labels, exact
equality of second power sums, and the inequality between the sum of
negative-weight squares and the square of their sum. Its bound uses the
total number of labels, which is at least the positive-label count. The
argument needs only nonnegative weights. It also proves `falseMass_pos`:
if `b=0`, normalization and the square bound would imply `1<=0`.
Consequently later division by `b` is not justified by an extra positivity
premise silently added to the label problem.

`signed_eval_eq_zero` expands an actual polynomial into its coefficients.
The zeroth and first coefficients are explicitly zero; every other
coefficient lies at a degree between two and `k`, where the supplied signed
moment is zero. This proves `polynomial_moment_eq` without requiring a
zeroth- or first-moment cancellation.

`polynomial_mass_identity` applies that lemma to `X*(J-1)`. The condition
`J.eval 0=1` gives the required vanishing linear coefficient, and
`J.natDegree+1<=k` bounds every remaining moment. The resulting signed sum
of `p_i*J(p_i)` is exactly `1-2*b`. The first mass difference is preserved
as the stated nonzero quantity.

## Heavy-root and cutoff witness

`heavyLabels` contains exactly the negative labels with `p_i>a`, and
`vanisher` is the literal product of `(1-X/p_i)^2` over those labels.
The proof establishes all properties needed later:

- Evaluation at zero is one, including an empty heavy-label set.
- Evaluation is nonnegative on the whole real line because every factor is
  a square.
- Evaluation is at most one on `0<=x<=a`.
- Each heavy negative weight is an exact root; the inverse is legitimate
  because `a>0` and `p_i>a`.
- With `a=b/h`, the heavy-label count is at most `h`, obtained from its
  actual total weight, so the polynomial degree is at most `2*h`.

For `h>=1` and `4*h<=k`, the supplied cutoff has degree at most `h-1`.
Thus `W=Q*V^2` has degree at most `4*h-2`, `J=(1-X/a)*W` satisfies
`J.natDegree+1<=k`, and `X^2*W` has degree at most `k`.
The constant and linear coefficients of `X^2*W` are proved zero. These
degree bounds use only the exact moment range available in the hypotheses.

The cutoff bounds are required only on `[0,a]`. Outside that interval,
the proof uses the global nonnegativity of the squares and the sign of
`1-x/a`; it does not extend an interval estimate to all real arguments.

## Restricted Cauchy--Schwarz and the final bound

On negative labels, `p_i*J(p_i)` is nonnegative: small weights have
nonnegative factors, and heavy weights are killed by `Q`.
On positive labels above `a`, the term is nonpositive. Therefore the proof
first restricts the positive sum to the explicit finite set
`small = positiveLabels.filter (p_i<=a)`.

This restriction is essential. The manuscript's compressed displayed
Cauchy--Schwarz argument is justified here by separate `hrestrict`,
`hgap`, `hgap_sq` and `hCS` steps. The squared sum is bounded by the count
of small labels times their sum of `p_i^2*W(p_i)`. Nonnegativity then allows
enlarging that sum to all positive labels and the count to the total label
count.

The polynomial moment identity transfers the full positive-side sum to the
negative side. Heavy negative terms vanish. For the surviving terms,
`Q<=1` and the actual cutoff contract bound `x*V(x)^2<=a/h^2` give the
total bound `b*a/h^2`. Substituting `a=b/h` yields exactly

```
(1 - 2*b)^2 <= (Fintype.card L : Real) * b^2 / (h : Real)^3.
```

All denominators are justified by the internally proved `b>0` and the
explicit `h>=1`. The bound `b<=1/4` ensures the mass gap is nonnegative
before it is squared. The special `k=3` case and conversion to a uniform
constant in `k^3/delta^2` belong to the subsequent arithmetic and wrapper
modules; this conditional witness alone is not represented as the completed
uniform theorem or a theorem about unrestricted quantum constructions.
