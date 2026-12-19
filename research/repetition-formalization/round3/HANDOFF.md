# Two Tests at a Time: finite statistics and Werner continuation

## Current source and responsibility

This is the separate Specialist II continuation on
`formalize/2026-12-14-repetition-types`. The original central tensor and physical
repetition packet remains preserved at proof source
`19d94001873ab44b8525d5d090843b60299c9afa`, with final prior evidence at
`a48eff648186edf222e1e59e0f755e69595140fe` (PR20).

The complete public mathematical proof source is
`8982b76e3b2a03fbbd4a1190c58167ebd1cba105`, tree
`d2580f9a193ba59696d3a64bb8b40825862fbf3a`. All 185 proof/configuration inputs
match this immutable public tree. The earlier development checkpoint
`f458d5f63bf9773ada67a616ddb6ab26c6f20589` is retained as a predecessor.
The local execution names freeze `b3cbf8c33efd8517d0ff895ed010707eb30ad179`;
its ancestry is explicitly separate from public ancestry. The clean combined
build, recursive axiom audit and full fresh kernel replay passed. The separate
public-content binding preserves that distinction.

The supervisor owns integration and external publication. This branch neither
merges main nor submits the paper externally. Mathematical formalization and
verification work were performed by ChatGPT under Willy Nilsson's direction.

## Completed mathematical endpoints

The new statistical theorems use actual finite positive measurement effects in a
common product basis, with transpose-invariant effects and sum at most the
identity. Complete real POVMs are a special case. Laboratory input vectors and
states remain complex. Inputs are separable across laboratories, with unrestricted
entanglement across copies inside each laboratory and arbitrary classical mixing.
Every occupied target outcome must have a nonzero effect.

Let `Q_n` be the actual physical Born output set, let `r` be a probability vector,
and let

```
Y(v) = sum_a exp(v_a) M_a
K(v) = (1/2) log h(Y(v) tensor Y(v))
J(r) = sup_v [sum_a r_a v_a - K(v)].
```

The final rate is identified with this literal physical support expression by
`RepetitionPOVMOptima.rate_eq_physical_support_dual`.

### Uniform relative-entropy remainder

`RepetitionTypeLaw.bounded_relative_entropy` proves that one finite `C >= 0`
works for every natural copy number:

```
n J(r) <= minCost_n(M,r) <= n J(r) + C.
```

`minCost` is the infimum of all finite supported classical KL costs of actual
physical outputs. A faithful physical reference proves that this domain is
nonempty. Target distributions may have zero coordinates. Exact support-face
identities transport both the physical output set and the KL objective, without
renormalizing the restricted reference laws. The theorem includes both parities
and the finite initial range of copy numbers.

### Exact empirical types

`RepetitionTypeLaw.type_probability_bounds` proves, for target support size `s`,
that some `C >= 0` and `n0` satisfy

```
exp(-n J(r) - ((s-1)/2) log n - C)
  <= typeMaximum(M,k)
  <= exp(-n J(r))
```

whenever `n >= n0` and the actual natural histogram has `k_a = n r_a`.
`typeMaximum` is an attained maximum over all actual physical outputs. The
support-size prefactor gives the manuscript's logarithmic exact-type correction.
Zero target coordinates are included by exact histogram-face transport.

### The full physical two-copy variational minimum

`RepetitionPOVMOptima.physical_pair_variational_minimum` proves an attained
minimum over every physical two-copy reference law and every pair probability
law whose average marginal is `r`:

```
J(r) = min_(mu,Q2) (1/2) KL(mu || Q2).
```

The support condition for finite KL is explicit. Competing `mu` are not required
to be symmetric or positive semidefinite. The positive Gram family supplies an
attaining witness; a universal physical Gibbs bound proves the lower bound over
the entire larger reference domain. The earlier theorem restricted to the Gram
family is retained with that precise scope.

### Physical Werner consequences and exponent sharpness

For dimension `d >= 2`, put `c_d = (d-1)/(2d)`. The new Werner bridge proves

```
h_sep(P_minus tensor (2m)) = c_d^m
lim_n h_sep(P_minus tensor n)^(1/n) = sqrt(c_d)
lim_n -(1/n) log h_sep(P_minus tensor n) = (1/2) log(2d/(d-1)).
```

The even-copy optima include actual attaining normalized complex product inputs
and grouped-separable states. For the tilted antisymmetric test, the even-copy
support is `Phi_d(u)^m`, where `Phi_d(u)=1` for `u<=0`, and for `u>=0`,

```
Phi_d(u) = max( ((1+exp u)/2)^2, 1-c_d+c_d exp(2u) ).
```

The all-copy root and logarithmic limits include the odd subsequence; no exact
odd-copy optimum is asserted.

`RepetitionWernerSharpness.exists_larger_coefficient_counterexample` proves that
every proposed dimension-independent coefficient `alpha > 1/2` fails on an
actual two-copy antisymmetric test in a sufficiently large finite dimension.
It retains the actual single-copy support `1/2`, effect bounds, separable input
and physical threshold-one tail probability.

## How the remaining proof obligations were discharged

The positive pair optimizer is constructed from actual matrix and state-space
compactness. A purification argument proves attainment by positive local
coefficient matrices. A compact minimax argument, with explicit coercivity,
constructs the score and tilted pair law with the prescribed target marginal.
The positive Gram property gives the diagonal atoms needed by the count proof.
The support-face argument works with sub-POVMs and raw subprobabilities and
recovers the original full-score dual by finite off-face scores tending downwards.

The count argument uses an explicit diagonal/residual mixture, an actual finite
latent product law, a good environment of probability at least one half, parity
completion by a bounded number of singleton letters, and exact multinomial
coefficients. The factorial estimates supply a Gaussian-scale local lower bound.
The final entropy argument uses exact iid count means and variances. It controls
the exterior region by a global faithful-iid comparison, so no unproved local
limit or concentration statement appears as a theorem premise.

Independent finite block preparation and uniform shared permutations are proved
to produce the literal comparison law from actual quantum input states. The
remaining site and alphabet transports identify those constructions with the
conventional `Fin n` statement and arbitrary target support.

## Verification status and trust boundary

All 40 new proof modules passed the final clean combined verification under
pinned Lean 4.33.1 and the unchanged mathlib revision. The source union has
182 Lean modules and 185 proof/configuration inputs. Its audit inspected 6,372
local declarations and found 2,286 combined public theorem records. The scoped
Repetition packet contains 1,251 exported theorems: 498 added in this round,
647 from round two and 106 foundations. The 71 reused Observation theorem records
are attributed separately. These counts do not measure scientific completeness.

The clean build passed in 367.631 seconds, the recursive axiom/type audit in
11.778 seconds, and the complete imported-closure fresh replay in 789.540 seconds.
The local project was rebuilt without importing existing local project object
files. The imported-module inventory was complete; the audit module was compiled
separately. The only reachable theorem axioms were `propext`, `Classical.choice`
and `Quot.sound`. The unchanged seal matched all 185 inputs, all nine dependency
pins and all 1,251 packet statements against the compiled register.

The supplemental raw-body scanner is adapted from Specialist I's PR24 auditor.
It preserves the upstream traversal logic with only import and namespace
substitutions. It passed in 150.909 seconds over all 182 modules: 6,366 unique
local declaration roots, 6,372 metadata occurrences, and 71,606 reachable
declarations. It included four partial declarations and found no unsafe local
declarations or axioms beyond the same standard three. The primary receipt's
SHA-256 was unchanged before and after the supplemental audit.

The guarded explicit display passed in 5.494 seconds. It prints all 14 selected
flagship theorem types and 43 actual definition bodies, checks each theorem row
against the primary register, and preserves every proof, object-file and receipt
hash. The display is supplementary evidence rather than another proof replay.
The original receipts and logs are archived under `verification/`; large text
logs are compressed losslessly with original and archive hashes in
`verification/log-archive.json`. `verification/source-binding.json` matches the
exact public proof source and supporting verifier/auditor/register bytes.

All local gates for this bounded packet are complete. The hosted workflow now
runs the same clean build, seal, raw-body audit and explicit export on the actual
public checkout. Its later outcome is recorded separately in the pull-request
conversation, without rewriting the local receipts.

Pinned compiled external dependencies are reused for the build. They are
identified exactly, and the fresh kernel replay covers their imported closure.
This is not a rebuild of every external dependency from source, an independently
implemented kernel, an external peer review, or evidence of scientific priority.
Local freeze receipts will be explicitly distinguished from the later public
source binding. Hosted execution uses the actual checked-out public commit.

The existing 153 repository tests passed. The isolated standard-library numerical
replay reproduced the existing tables with numerical record SHA-256
`f2f2c896af2e7e67e81222258ac77ad274fcfb53c89d83932406a74311a7ebcd`.
Those examples are separate from the new symbolic proofs.

## Coordination and integration

The other specialists' ownership was checked before this round and again before
publication. `PREPUBLICATION_COORDINATION.json` preserves the latest observation,
without rewriting the earlier refreshes: four-laboratory PR28 is now at
`7798edf53cd771b2f7e9a16eedace03331efe3b0` (proof source `c832b4ba...`), and the
Bell strong-converse branch is at `7e0b199527c5195601f765d355ff02ea159f1349`.
Their published briefs describe completed cubic coded-label bounds and the
actual Bell operational strong converse, respectively; both preserve repetition
ownership. Their new proof modules are not claimed as part of this source union.
PR20's four observed final-head workflows passed.

Supervisor PR27 has merged into main at
`5ff749079546be5a2c661268cf4ef59a209e6a31`, placing six older Repetition foundation
modules at root. This continuation deliberately retains the reviewed PR20 scoped
layout and ancestry. When integrating both, the supervisor must reconcile module
destinations before running the combined verifier. Duplicate destination rejection
remains enabled; no checker exception is introduced to hide that collision.

The shared release registry and published manuscripts remain unchanged here.
The accompanying integration proposal identifies the completed statistical claim
and the exact theorem selections for a later coordinated release.

## Remaining paper-level boundaries

This packet completes the finite supported `stat:main` and `stat:pairvar` claims.
It does not register whole-paper completion. Separate obligations remain:

- The explicit extended-real convention for a target occupying a zero effect.
- The standalone irrational binary-threshold limit in `stat:binary`.
- The memory/recovery/resolvent/pinching/CEMI chain.
- The full quantum separable Werner relative-entropy interpretation.
- The stronger random-projector sharpness assertion at every prescribed pair of thresholds.
- Any additional second-order asymptotic appendix claims not named in the theorem register.

Read `STATISTICAL_ENDPOINT_REVIEW.md`, `COUNT_NOTES.md`,
`PAIR_OPTIMIZER_NOTES.md`, `POVM_NOTES.md`, `WERNER_NOTES.md` and the exact theorem
register before extending these scopes. Verification and publication are distinct
from mathematical novelty assessment.
