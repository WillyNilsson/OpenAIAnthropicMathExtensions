# Independent analytic review of the real-label construction

Date: 2026-12-14. Reference: the upper-bound proof of `labelsize` and equation
`movelabels` in `research/observation-thresholds/observation.tex`, manuscript
SHA256 `ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`.

## Scope and conclusion

I found no substantive mathematical or interpretation defect in the reviewed
construction. Its new central result is uniform existence, for every `k >= 3`
and `0 < delta <= 1/4`, of finite strictly positive real label probabilities
with total one, negative mass at most `delta`, vanishing signed powers two
through `k`, a nonzero power `k+1`, and

\[
k\le |L|\le 131072\,k^3/\delta^2.
\]

`ObservationRealLabelExistence.exists_real_labels` supplies every field of
`LabelConditions` internally. In particular, its public assumptions contain
no supplied coefficient estimate, ODE solution, moment equality, noncollision
condition, normalizer, or cardinality estimate. The finite enumeration endpoint
preserves these properties by an actual equivalence.

The independent portion of this AI review covers other authors'
`ObservationLabelGrid`, `ObservationLabelLagrange`,
`ObservationLabelInterpolation`, `ObservationLabelMomentsExact`, and
`ObservationRealLabelExistence`. I also checked the assembly/count interfaces
used by the last theorem, without claiming their separate full review here.
I authored `ObservationLabelODE`, `ObservationLabelFlow`, and
`ObservationLabelPerturbationSums`; my discussion of those is **author
self-review**, not an independent review of my own implementation. The
coded-core specialist is separately reviewing those sources.

## Exact grid and uniform coefficient estimate

The node numbering is literally `i.val + 1`; the nodes are the manuscript's
half-integer squares. `NodeBox` uses the actual coordinate deviations with
radius `rho*h*sqrt(i)` and `rho = 1/64`. Its lower-node and strict-order
theorems establish positivity and injectivity throughout the closed box. The
time bound implies every node is strictly greater than the current time,
including at the endpoints. Totalized real division is therefore not being
used to conceal a collision or zero node.

The coefficient is the literal product over all other nodes. Its original-grid
formula is obtained by factoring differences of squares and reindexing the
left and right distance products into factorials. The proof does not replace
this product with a separately assumed estimate. Boundary indices one and
`m`, including their empty side-products and zero factorials, are retained by
the finite-set identities.

The uniform perturbation estimate keeps the constants of the manuscript but
uses finite product inequalities instead of logarithms and exponentials.
Numerator errors sum to at most `12*rho = 3/16`; denominator errors sum to at
most `10*rho = 5/32`. Hence the numerator product is at most `16/13` and the
denominator complement product is at least `27/32`. Their ratio is below two.
The positive denominator lower bound justifies the reciprocal comparisons.
Combining this with the original-grid bound `4/i` proves the unconditional
`coefficient_bound` with conclusion `8/i` for every finite node count.

The denominator-sum dependency uses finite interval reflection below the
distinguished index and finite interval shifting above it. It contributes
`4*rho + 6*rho`; neither an infinite summation assumption nor numerical
sampling occurs. This dependency was authored by this reviewer and is
identified accordingly above.

## Full-interval flow and scaling

The field in `ObservationLabelFlow` is exactly the original equation after the
change of variables `y_i = x_i + h*sqrt(i)*z_i`. Its denominator contains the
actual natural multiplicity, the actual moving node, and the actual coordinate
scale. The unscaling proof cancels these factors only after proving their
nonvanishing.

The standard finite-function norm is the supremum norm, so its closed ball is
the required coordinate box. The component estimate gives speed
`M = 64/(h^2*k^3)` with no additional factor from the number of nodes. The
actual ceiling defining `N` supplies `M*T <= rho` and `T <= h/128`.

The full-interval construction uses the pinned bounded Picard fixed-point
theorem. Joint `C^1` regularity on the convex compact time-box supplies one
uniform Lipschitz constant; no bound `K*T < 1` is introduced. The returned
curve retains its proved closed-ball range, continuity, initial condition,
and differential equation. Its clamped extension outside the interval remains
in the box, but the ODE is asserted only within `[0,T]`.

This is a valid change of proof route from the manuscript's local existence
and continuation argument. The sharper displacement `rho/2` is not used or
claimed. The closed-box construction already gives the strict node separation
and positivity required for the theorem. The final existence module supplies
the coefficient premise of the reusable Flow wrapper with the proved
unconditional coefficient theorem.

## Exact moments, endpoints, and sign

`eval_basis_eq_coefficient` connects the actual product to the Mathlib
Lagrange basis. Powers strictly below the number of nodes are reproduced
exactly. For the first missing power, the proof interpolates `X^m - nodal`:
equal monic leading terms lower its degree, and its values at the nodes are
the desired powers. Evaluation gives exactly the nodal-product remainder.

The differentiated object is the literal expression

\[
D_j(t)=Nt^j+\sum_i L_i\bigl(y_i(t)^j-x_i^j\bigr).
\]

For `j=q+2`, the derivative is the original interpolation residual multiplied
by `(q+2)*N*t`. The proof never divides by time, so it remains valid at zero.
Coordinate nonvanishing and multiplicity nonvanishing are explicit in the
abstract calculus theorem and are supplied by the actual construction.

For `q<m`, zero derivatives on the closed interval, together with the actual
initial value, imply exact moment cancellation. `uniqueDiffOn_Icc` is used
with a proved strictly positive endpoint time. No two-sided derivative at the
right endpoint is silently assumed.

For the next moment, the parity-oriented derivative is

\[
\frac{d}{dt}\bigl((-1)^mD_{m+2}(t)\bigr)
=(m+2)Nt\prod_i(y_i(t)-t)>0\quad(0<t<T).
\]

Strict monotonicity requires positivity only on the interior and continuity
at the endpoints, exactly as supplied. The zero derivative at the left
endpoint is harmless. The theorem exports nonzero without imposing an
incorrect parity-independent positive sign. In the final substitution
`m=k-1`, the preserved powers are exactly two through `k` and the next power
is exactly `k+1`.

## Assembly and scientific interpretation

The constructed type is `Fin N + ((Sigma i, Fin (L_i)) * Bool)`. It assigns
positive sign to all new weights `T` and to the moving copies `y_i(T)`, and
negative sign to the fixed copies `x_i`. Repeated equal numerical weights
remain distinct classical labels, so the cardinality is the dimension of
the actual orthogonal label register rather than the number of distinct
probability values.

The positive normalizer is the total of this literal finite family.
`N*T=1` gives a normalizer at least one, sufficient for the negative-mass
bound. The assembly identity divides the entire signed degree-`j` moment by
the same nonzero `Z^j`; therefore both exact cancellation and the strict next
moment survive normalization. The final theorem invokes proved mass and
ceiling/count estimates. It derives `k <= |L|` from the constructed number of
new labels, so the existing Haar library's dimension gate is not a hidden
assumption.

The sign convention agrees with the quantum contract: `true` has positive
sign and selects core type zero in the high source; the false-label mass is
the error parameter used by the operational bounds. The separate quantum
review is responsible for the complete actual-source and protocol mapping.
With `delta=d^(-2)` and the existing fourfold code, the label upper bound is
the missing input to `dim C <= 131072*k^3*d^12` while `dim D=d^8`.

This packet proves the upper construction needed for the optimized helper-C
dimension. It does not by itself prove the matching lower bound in the full
`Theta` statement of `labelsize`, a numerical procedure for producing all
weights, a fixed-error sample-complexity theorem, an exact type-one optimum,
or a representation theorem for every abstract measurable LOCC policy.

## Source binding and checking boundary

| Independently reviewed module | SHA256 |
| --- | --- |
| `ObservationLabelGrid` | `ad02a2bd03e7e8a9b1cb144a15f2d9873cf8ba852269c0626157ea0a514a43bc` |
| `ObservationLabelLagrange` | `26430d76a11f1b5336a6c7f8916a7c47e8cd39259b6a399c68abafcc85cb6816` |
| `ObservationLabelInterpolation` | `a28df14ff654bc850712e953776f36645ac1e842396509c2fe2aedd1622117a2` |
| `ObservationLabelMomentsExact` | `273f895be4bd28de5ca33d0c4512808c39a858522b7defa8662775c95d5fce69` |
| `ObservationRealLabelExistence` | `12aac49a5ce8e6dd1b7ba00c299837e64b284b6740ad56ae4e78c9211dd5c322` |

| Author self-reviewed dependency | SHA256 |
| --- | --- |
| `ObservationLabelODE` | `0e0628242213d92794945c1389f44c7407f7a24ee068f2e1ba588b7bcb49e600` |
| `ObservationLabelFlow` | `7ebb395806014fb975d82a646e6836a4f7ccd0c039e6303416ac5c9adaa9507a` |
| `ObservationLabelPerturbationSums` | `c4db4895839fe8631885c94a7447eff421fa57201e946eac031f77b187795c89` |

Every hash above matched its successful strict development build marker at
review time. An optional separate compilation of the five independently
reviewed modules was started with isolated source snapshots and outputs, then
**interrupted at the supervisor's request** to avoid suspected resource
contention with the main verification work. The execution tool returned exit
code 130 while the first module was still running; no module completion was
recorded in this optional run. `build/analytic-review/interruption.json`
records that intervention explicitly, and its receipt is marked interrupted,
not passed. The isolated snapshots and logs were retained.

This document provides an independent semantic read-review, alongside the
reported strict development builds. It does not claim that the full-source
rebuild, combined raw axiom audit, or local/hosted fresh kernel replays have
already passed. Those claims require their own completed receipts.
