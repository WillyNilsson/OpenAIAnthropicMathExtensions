# Completion release: local coefficients, capacity limits and the frontier

13 December 2026. Research direction: Willy Nilsson. Mathematical
development, formalization, implementation, writing and internal review:
ChatGPT.

This release extends the previously published research commit
`9c85e817994522f61e912f7466e802c373ce39f5`. It closes the principal
capacity asymptotics and the exact local state coefficient in Lean, and
proves the remaining internal-contrast saturation conjecture in the written
frontier argument. The full frontier theorem still has the explicit
formalization boundary described below.

## The connected result

Average information alone does not determine how uneven or extreme its
event-by-event behavior can be. The common argument reweights events by
their nonnegative contribution to relative entropy, then identifies the
resource that constrains the resulting law. In classical channels that
resource comes from capacity optimality and alphabet size. In quantum
channels it comes from dimension. For faithful quantum states it comes
from both the background spectrum and the contrast between preparations.

The three manuscripts preserve this chain:

- [Information budgets](publication/Information_Budgets.pdf) develops the
  common argument and the actual family connecting the physical and
  capacity results.
- [Fixed-capacity Rényi envelopes](publication/Fixed_Capacity_Renyi_Envelopes.pdf)
  proves the channel bounds, constructions and matching limits.
- [Physical information resources](publication/Physical_Information_Resources.pdf)
  proves the physical bounds, exact local and large-background regimes,
  finite-copy consequences and the written variational frontier reduction.

## What is newly complete in Lean

| Result | Precise conclusion |
|---|---|
| Full classical strictness | The finite alphabet envelope is strict at every positive capacity and every `0<t<=1`, for every actual global optimizer, including zero priors and unused outputs. |
| Classical large alphabets | Uniform upper and actual erasure lower constructions have the same leading constant, with the extra erasure output accounted for. |
| Quantum large dimensions | Actual Fourier channels attain exactly the prescribed capacity and supply the matching lower constant for the previous uniform upper theorem. |
| Quantum small capacity | In every fixed dimension at least two, the sharp moment excess has matching upper and lower constants, including exact-capacity constructions. |
| Supercritical classical orders | On a fixed alphabet and at exactly fixed capacity in the stated range, actual globally optimal channels exceed every proposed moment ceiling for `t>1`. |
| Exact local state coefficient | In all finite dimensions, the limiting optimum is `B/tanh(B/2)` for `B>0`, and two at `B=0`. Both necessity and sufficiency above the limiting coefficient are proved. |
| Noncommutative matrix calculus | Actual exponential differences, Duhamel derivatives, trace gradients and canonical curvature are connected to normalized density matrices. |
| Frontier interfaces | Actual matrix dimension and block-normalization theorems, a boundary minimum principle from the Frechet Hessian, and scalar/probability-measure saturation inequalities are proved. |

The local upper proof avoids BMV. It obtains a dimension-independent
operator-norm neighborhood, controls the canonical curvature there, and
uses the exact trace-exponential remainder. Actual qubits prove that the
limiting coefficient cannot be reduced. The result concerns a limiting
optimum; it does not assert that the limiting coefficient itself works
throughout a positive contrast neighborhood.

## The written frontier is now a two-variable maximum

For positive background and contrast allowances, the all-dimension
variance/relative-entropy frontier equals an attained maximum over two
bounded real parameters of an exceptional qubit block. The new
[saturation proof](FRONTIER_SATURATION.md) shows that the block can always
use the full allowed internal contrast. The remaining two variables
specify the interval position and its orientation relative to the
background.

Attainment is for the exceptional block. Normalized state pairs approach
its value through dilution into a shared background. The zero-background
case has a separate scalar formula; zero contrast admits no distinct
normalized pair. The two-variable maximizer has not been reduced to a
closed elementary expression.

## Verification and the remaining formal boundary

The [verification ledger](VERIFICATION.md), [claim registry](claims.json),
[local receipt](evidence/lean-local-receipt.json) and
[hosted receipt](evidence/hosted-ci-receipt.json) identify the exact proof
inputs, compiled declarations, accepted standard axioms, fresh-kernel
replay and checked GitHub commit. The registry contains 42 claim groups:
36 formal groups and six written-proof groups. These groups, and the
supporting theorem count, are not counts of independent discoveries.

The completed release gate checks **666 public theorems in 44 modules**
against **78 hashed proof inputs**, using the pinned Lean 4.33.1 toolchain.
The strict build, recursive axiom audit, claim validation, fresh-kernel
replay and final hash recheck passed locally. The independent
[hosted run](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49168220473)
passed for source commit `e5900af18b338b9b95fa8eee762286a640919f43`.
Its complete compiled statement catalogue and input manifest match the
local run exactly. The evidence-packaging commit preserves these same
proof inputs and archives both original GitHub artifacts.

A separate [formal-scope review](reviews/FORMAL_SCOPE_REVIEW.md) checked
the new registry statements against their actual compiled Lean types.
It also reviewed the saturation proof's degenerate and boundary cases.
Three missing parameter qualifications were corrected before the final
proof freeze. A PDF review found an equation-renumbering bug that altered
some mathematical arguments; the converter now treats parsed mathematical
expressions separately from prose equation references.

The remaining full-frontier interfaces include optimizer stationarity
and spectral restrictions, simultaneous irreducible decomposition,
varying-dimension dilution, Lieb concavity, the specialized cubic
trace-exponential/divided-difference calculation and the log-concave
varentropy theorem. The final saturation step also needs the actual BMV
representing measure. The sharp finite-contrast canonical bound and the
stated sharp channel counterparts remain written proofs. The diagonal
quantum embedding of the supercritical classical example is also a
written consequence without a dedicated Lean export.

These distinctions are retained in the abstracts and verification tables.
The internal reviews are AI-agent reviews. GitHub publication makes the
work inspectable; it does not establish mathematical priority or external
scientific acceptance.
