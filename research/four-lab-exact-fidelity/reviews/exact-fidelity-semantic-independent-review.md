# Independent semantic review of the exact quantum fidelity endpoints

Date: 2026-12-14 (the research session's client date).

Reviewer: the `label_lower_algebra` research agent. This reviewer did not author
any of the five new modules reviewed below. The reviewer owns the new
`ObservationErasureAlgebra.lean` and `ObservationErasureProfile.lean`, and those
modules are **excluded** from the independent source-review coverage of this
record. The reviewer also authored the earlier label-lower Algebra/Witness
modules; this record does not replace the separately retained independent
review of those inherited proofs.

## Status and source binding

**Semantic review outcome: no substantive mathematical defect found in the
five source files at the hashes below. Complete machine verification remains
pending.** This is a read-only review of the mathematical statements, source
identities, hypotheses, and proof structure. It is not a successful clean build,
fresh theorem replay, raw-axiom audit, or hosted verification receipt.

At review time the working checkout's Git HEAD was
`9297d8b9b7246f7eb8759945275d5eb6bacfb95f`. The reviewed working files are bound by
SHA-256 below; this HEAD is not used to assert that all of these new files were
already committed. A later source checkpoint must bind the same bytes, or
receive a hash-specific review addendum.

| Independently reviewed source | SHA-256 |
| --- | --- |
| `Extensions/ObservationExactDecoder.lean` | `e45daf98ed9eafa53248cdc1badb8346074f733e43218f457597167b2c9532e6` |
| `Extensions/ObservationExactIntegralDecoder.lean` | `25fcdf7ed282db0ddfab2e8335613484bbb3ecf96eefd7a6137f75acb7091037` |
| `Extensions/ObservationExactCoreOptimum.lean` | `c30ee435640751d15adeedf5cf9e002aceb62be3f070221ff9b2bc0be9938aa2` |
| `Extensions/ObservationExactLabelFidelity.lean` | `e882becf8abc59641173a7ca62a93591f4fde1508415c594c4a1b1e5ed4722e3` |
| `Extensions/ObservationExactFourLab.lean` | `630df7c1bd056e35354a35e96572844cedd4d26854f438a87b57303a1d907e80` |

The ExactDecoder author reported an earlier strict development pass for the
listed Decoder bytes. This reviewer has not independently replayed that pass in
this review. Later new imports, including an import-only diagnostic in another
agent's work, stalled without diagnostics. At the coordinator's request the
reviewer stopped its own pending compiler with observed exit code 130 and
paused new compilation. The failed/timed-out/interrupted development attempts
are not successful verification evidence. In particular, this record does not
promote the still-pending full packet into a machine-verified result.

## 1. Literal decoded state and the exact code fidelity

`ObservationExactDecoder` retains the existing complete computational-basis
measurement and announced phase correction. It computes the actual
unconditional complex matrix output. It does not replace that output with a
supplied guessing probability.

The local calculation has the correct normalization. For an inactive binary
transpose-code coordinate, the correction character is one and the local
operator is the identity; all sixteen local helper outcomes contribute one.
For an active coordinate, the announced flag character cancels the flag signs
of the type-one operator. The remaining diagonal entry is precisely the
indicator that the two measured data bits agree. There are four flag choices
and two equal-data choices, so exactly eight of the sixteen local outcomes
contribute. This is the factor `16 * bitWeight z`, with `bitWeight 0 = 1` and
`bitWeight 1 = 1/2`.

`corrected_raw_diagonal_sum` factors the complete actual helper sum over raw
coordinates by the existing regrouping equivalence. `character_forward`
transfers the terminal correction character to the transpose-code word
`codeWord H u`. Consequently `decode_type_one_core_apply` asserts the literal
matrix entry

\[
(\operatorname{decode} W_1)_{(a,a),(b,b)}
  =d^{-1}\,\operatorname{wordWeight}(H,a+b),
\]

with all terminal entries outside the paired-diagonal support equal to zero.
Here `d = card (Bits I)`, and the normalized raw helper dimension cancels in
the calculation. The proof uses the actual `codedCore_apply` formula.

The Bell projector contributes another factor `d^{-1}` in the trace.
Translation by a binary word is a bijection on `Bits I`, so the sum over the two
terminal words becomes `d` copies of the full code-weight sum. Thus the scalar
endpoint is exactly

\[
\operatorname{bellOverlap}(\operatorname{decode} W_1)
 =\operatorname{totalWeight}(H)/d.
\]

The type-zero case uses the previously established equality of the decoder
output with the full Bell projector. The unified endpoint gives type zero
value one and type one value `totalWeight H / d`. The explicit raw-bit
preparation counterpart uses the inherited proved equality with `codedCore`.
No full-row-rank or nonempty-index hypothesis is needed for these identities;
empty raw or terminal index sets have the expected one-dimensional cases.
The overlap is the inherited real trace against the complete Bell projector,
which is squared fidelity to that pure target.

## 2. Concrete local channel and the exact universal upper bound

`ObservationExactCoreOptimum` uses the literal unlabelled source through
`coreCut`; it does not rely on an unproved identification with a labelled source
having a trivial label. The input grouping is BD | AC and the output order is
BA. `coreDecoderKraus_factor` and `coreMap_coreCut` track the exact regrouping and
output swap. The inherited swap invariance of the Bell overlap justifies
`coreMap_overlap`.

The concrete protocol measures C's actual helper register, then measures D's
helper register and applies the announced correction at B. All outcomes enter
the sum. The local factors retain the identity action on the other terminal
register. Hence the displayed attaining map is the same physically local
protocol whose matrix output is computed in the decoder module.

The converse applies to actual complex-linear CP, TP, completely PPT-preserving
channels on the stated cut. The source is not an abstract trace-norm variable:
`typedCover_add_posSemidef` and `typedCover_sub_posSemidef` provide positive
majorants of the partial transpose of the literal `codedCore`. The cover is
regrouped by `coreCut`, and its exact inherited trace gives one in the type-zero
case and `totalWeight H / d` in the type-one case. The universal PPT upper and
the concrete decoder value therefore concern exactly the same input/output
experiment.

`coreBellValues` is defined only by achievable channel outputs. It does not
build the claimed bound into the feasible-value set. `codedCore_maximum`
separately supplies an attaining member and the upper bound. Its abstract
operational-class version explicitly requires membership of the concrete
attainer and inclusion in the proved PPT class. The following finite-LOCC,
finite-depth integral-closure, and PPT specializations discharge those class
conditions. The class names refer to the explicitly defined channel grammars
and cut, not an independently established representation theorem for every
possible continuous adaptive policy.

## 3. Finite decoder membership in the integral closure

`ObservationExactIntegralDecoder` embeds complete finite instruments with a
common local output space into the existing integral constructors using
counting measure on the finite outcome type and the discrete measurable space.
The local instrument and continued-channel integrability obligations are
discharged by finite summability. The equality between each integrated step and
its literal finite sum is proved by applying the integrated map to arbitrary
matrix inputs and using the counting-measure integral.

This produces depth one for `afterC` and depth two for `highMap`. Completeness
comes from the inherited actual Kraus-completeness identities. The statement
concerns these concrete finite instruments and the explicitly defined
finite-depth closure. It does not assume or establish a representation of all
dependent finite protocols or all jointly measurable adaptive policies. The
module's scope comments accurately retain this distinction.

## 4. Exact complementary weighted values and attained maxima

`ObservationExactLabelFidelity` evaluates the actual label-measurement decoder
by linearity and the exact value of both core types. `highMap_exact` then uses
the inherited identity with `labelDecode` on the correctly grouped actual
source. The upper bound is the existing exact labelled cover bound, applied to
the same source and the same PPT-channel class.

The generic `labelled_exact_optimum` allows arbitrary nonnegative real weights,
including zero weights. Without normalization it is a homogeneous statement
about positive operators; its value need not lie in the state-fidelity interval.
The physical high/low state wrappers additionally require `sum p = 1`. With
`b = falseMass p c` and `f = totalWeight H / d`, those normalized wrappers state
exactly

\[
F_+=1-b(1-f),\qquad F_-=f+b(1-f).
\]

The Boolean complement is handled consistently: true original labels carry
type zero in the high source; the complement reverses the two types. The
weighted identities do not discard the nonnegative type-one contribution, so
they improve the earlier coarse bounds to exact values.

`ExactBellOptimum` contains a concrete finite decoder, its depth-two integral
membership, its exact value, and a universal PPT upper. The construction theorem
proves every field internally. The subsequent `IsGreatest` statements derive
attained maxima of independently defined achievable-value sets. There is no
assumed decoder value, supplied operational converse, or optimum inserted into
the feasible set.

## 5. One constructed quantum family, full threshold, and the n=1 gap

`ObservationExactFourLab` extends the inherited optimized certificate on the
same code, weights, colours, label type, and source matrices. Its existence
proof selects them through the previously verified
`exists_fourLab_exact_threshold_with_matching_bounds`. It preserves the
inherited spectral/proper-marginal geometry, normalized states, actual
persistent-frame threshold, same-family dimension bounds, and internally
selected good code. The new exact high/low optima are then supplied for those
same matrices by the normalized weighted theorem.

The additional quantitative gap is mathematically sound. The difference of
the exact values is `(1 - 2*b) * (1 - f)`. The inherited bounds
`b <= 1/d^2` and `d*f <= 1 + (81/128)^n`, together with `d >= 2` for `n >= 1`, give

\[
0<\left(1-\frac2{d^2}\right)
   \left(1-\frac{1+(81/128)^n}{d}\right)
\le F_+-F_-.
\]

Both factors in the lower bound are strictly positive. In particular the
formula also proves strict separation at `n = 1`, where the numerical lower
bound is `47/512`. This is a genuine strengthening of the earlier independent
coarse high/low intervals, which did not themselves establish the n=1 gap.
The proof assumes no unproved code rank, moment cancellation, erasure formula,
decoder value, or operational bound; those ingredients are supplied by the
inherited certificate and the new exact-optimum construction.

The existence range remains `n >= 1, k >= 3`. The statement is the inherited
actual first nonzero averaged signal at order `k+1`, with blindness through k.
It is not a fixed-error discrimination or fidelity-estimation copy-complexity
result, and it does not assert unrestricted quantum helper-dimension
optimality.

## 6. Erasure boundary and remaining checking obligations

The reviewer-owned erasure files define a separate finite classical experiment:
uniform unknown erased bits, their literal phase fibers, and the uniform
expectation over erased subsets. Their planned quantum connection is equality
of that optimal scalar value with the actual decoder's Bell overlap. Equality
of scalar values does not by itself identify all joint quantum helper
measurement outcomes with a conditional erasure posterior. That stronger
joint-law identification is unnecessary for the exact quantum optimum, because
the actual quantum output is computed directly in `ObservationExactDecoder`.
The erasure sources themselves require another author's independent review.

Before reporting completion, the source checkpoint must be strictly compiled,
replayed and audited with the actual verification evidence attached. This
record supplies the semantic review for exactly the five hashes above and
nothing beyond that source-review coverage. No proof source, configuration,
checker, dependency cache, claim registry, or external application was modified
by this review.
