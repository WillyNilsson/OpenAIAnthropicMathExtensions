# Independent semantic review of the coded-state converse

Date: 2026-12-14. Reviewer: `coded_core_design` (AI research agent).

## Scope and conclusion

I reviewed the mathematical statements, definitions, and proof dependencies
of the eight modules listed below against `allorders`, `codedphase`,
`codefidelity`, and `weightedf` in
`research/observation-thresholds/observation.tex`. The manuscript was read
at worktree commit `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3`, with source
SHA-256 `ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`.
The converse worktree base was
`66d900668a6b94171c56b0e743d039fbd4ca5cae`; the new files were uncommitted,
so the exact reviewed versions are identified by their hashes below.

No unresolved substantive discrepancy was found in the exact
finite-dimensional statements reviewed. Operational interpretation
errors in the measured-instrument drafts were identified, reported,
and addressed before publication. The final API is named
`ObservationMeasuredLOCC.LocalIntegralClosure`: it is explicitly a
recursive integral converse class, not a complete measurable-policy
language. The corrected definitions and scope were independently reread.
The full manuscript theorem, including its optimized helper-C dimension,
is not certified by this review.

This is an AI semantic source review, not human expert review and not a
fresh Lean replay. The source authors reported strict compilation of these
versions; the supervisor's separately recorded clean replay must supply
the verification evidence. I implemented `ObservationCodedCover.lean`, so
this report does not count as an independent review of that module.

## Mathematical and operational checks

### Actual full-rank code existence

`ObservationCodeExistence` averages over all actual binary matrices,
using the explicit bijection between matrices and lists of columns. For
every nonzero character, the one-column expected factor is `3/4`.
Consequently the finite average of the nonzero-word weight is
`(2^n - 1) * (3/4)^(4*n)`. A finite minimizer gives an actual matrix;
the estimate is not an assumed code property.

The estimate by `(81/128)^n < 1` for `n >= 1` is correctly normalized.
If the transpose had a nonzero kernel vector, that vector alone would
contribute one to the nonnegative weight sum. The contradiction and
rank-nullity prove the literal matrix equation `H.rank = n`.
`exists_good_fourfold_code` therefore has the required existential
quantifier and derives both full rank and
`totalWeight H <= 1 + (81/128)^n` internally. The codeword convention is
`H.transpose * u`, consistently with the manuscript.

The final pre-freeze addition `wordWeight_eq_hamming` was also reviewed.
Its `hammingWeight` literally counts the nonzero coordinates using a
finite-set filter. Splitting the product into zero and nonzero coordinates
gives `wordWeight H u = (1/2)^(hammingWeight (codeWord H u))`, with no rank
or nonempty-column assumption. The zero word and empty column set give
one on both sides. This connects the cover's product formula to the
manuscript's Hamming-weight expression without changing the existence
argument.

### Universal PPT bound and complete channels

`ObservationPPTBound` uses an actual complex-linear channel with complete
positivity at every finite ancilla, trace preservation on every matrix,
and complete positivity of `Gamma_out o F o Gamma_in`. Input dimensions
may differ; the output is the full `K x K` Bell target.

The supplied cover conditions are concrete matrix inequalities
`Q + pt rho >= 0` and `Q - pt rho >= 0`. Their positive-minus-positive
decomposition and the pulled-back Bell test derive the bound
`rt(bell * F rho) <= rt Q / card K`. No fidelity bound, trace-norm
monotonicity axiom, or unnamed operational class is assumed. The Bell
projector is normalized, so the scalar is unconditional squared fidelity
with the pure full-dimensional target. No postselection renormalization
is present. The general scalar theorem does not need a density-state
premise; the actual source applications prove positivity and trace one
separately.

`ObservationLocalOperations` proves complete positivity of rectangular
Kraus sandwiches, sums, and compositions. Total Kraus completeness gives
trace preservation. Partial-transpose conjugation of a product branch
conjugates the first local Kraus matrix entrywise, with the second
unchanged. This matches the chosen first-factor transpose. The module
does not identify arbitrary product-Kraus channels with LOCC.

### Finite adaptive protocols and the actual high decoder

`ObservationFiniteLOCC` has explicit finite local instruments, operator
completeness, all-outcome sums, and outcome-dependent continuations and
finite memory dimensions. CP, TP, and completely PPT-preserving behavior
are proved inductively. There is no supplied PPT or fidelity premise in
the protocol constructors. Finite branching of the inductive grammar
gives finite adaptive protocols.

The cut used for the converse is `BD | A(label,C)`. Allowing joint
operations within those grouped sides gives a valid relaxed class for
the upper bound; it is not itself a definition of four separate local
laboratories. `ObservationOperationalDecoder` additionally identifies
its branches with the existing four-local decoder: C announces its
measurement, D measures, and B applies the phase correction. It proves
the exact unconditional matrix action, not merely product-Kraus
membership. The terminal order becomes `BA`, and the separately proved
Bell-overlap swap invariance handles that order change.

### Labels, transpose cut, and mixture normalization

`ObservationLabeledCover` proves the literal block identity
`labelledCore H p c = labelBlocks p (fun l => codedCore H (!(c l)))`.
Thus `c = true` selects type zero. Its transpose swaps B and D indices
and leaves the C label intact. The explicit regrouping sends
`((a,b),((l,c),d))` to `((b,d),(a,(l,c)))`, and the equality with
`Third.pt` is proved rather than assumed.

The cover trace is exactly
`sum_l p_l * (if c_l then d else totalWeight H)`. The general bound is
homogeneous and only requires nonnegative weights. Normalization is
established when the rational probability family is substituted.
Reversing the tags places type zero at the small negative-tag mass.
The resulting bound is `f_H + 1/(R-1)`, and `R = d^2 + 1` gives
`f_H + d^(-2)`. The relaxation only uses nonnegativity of `f_H`; it does
not insert an unjustified upper bound on it.

## Continuous outcomes: finding and correction

The first `ObservationMeasuredLOCC` version required integrability of
the local effect and of the *continued* branch Choi density. These did
not imply measurability of the intermediate local operation. For
example, choose I or Z according to a set that is not measurable even
up to a null set, then let the continuation apply the inverse unitary.
The effect is constantly I and the continued map is constantly the
identity, while the intermediate local CP map is nonmeasurable. The
first version also allowed dependent output types without a measurable
common-output interface. This is a counterexample to its claimed node
interpretation, not to the derived PPT bound or evidence that the final
channel has no valid LOCC realization. The identity channel in this
example certainly does.

The first repair requires a common
finite local output type at each continuous node and integrability of
the actual uncontinued local Choi density
`choi (sandwich (L omega))`, or the right-local counterpart. This excludes
the fixed-node counterexample. Integrability of the effect and continued
Choi density, and the actual equation `integral L^dagger L = I`, remain.
The natural-number construction-depth bound is retained. CP/TP/PPT are still derived,
not added as final-map premises. Measurability of the CP map is the
appropriate condition: an irrelevant nonmeasurable Kraus phase need
not be excluded when its sandwich map is measurable.

A further joint-history issue remains if those nodewise requirements are
called a complete protocol language. Take an outer identity-density
outcome `omega`, then singleton-outcome operations `U_omega` and
`U_omega^dagger`, with the same nonmeasurable I/Z dependence. Each fixed
node has an integrable local Choi density, and the composite continuation
is constantly the identity. Pointwise continuation membership does not
require the subtree choices to be jointly measurable in prior history.
Again, this concerns a policy description; the resulting identity channel
has a measurable realization and the PPT conclusion remains sound.

Before final freeze, the inductive API was therefore renamed to
`LocalIntegralClosure`, retaining the file/namespace
`ObservationMeasuredLOCC`. Its documentation now explicitly identifies a
recursive channel/integral converse class with nodewise local densities
and pointwise continuations, rather than a certified language of globally
measurable adaptive policies. The final hash below covers this rename
and corrected scope. A globally measurable policy representation theorem
has not been claimed or proved.

`ObservationInstrumentIntegral` supplies the actual Choi integral,
its action on matrices, and CP/TP/PPT closure. Operational endpoints
include integrability, so the totalized integral's zero value on
nonintegrable functions does not create a channel-completeness loophole.
The more general dependent-dimension helper lemmas remain sound
algebraic bounds. Their scope is explicitly distinguished from the
recursive closure. The author records the superseded sources,
both counterexamples, corrections, and module checking command in
`measured-instrument-repair.md`.

## Explicit remaining boundaries

- The rational labels do not establish the optimized
  `dim C = O(k^3 d^12)` claim. The real-label existence and continuation
  argument is a separate remaining target. The helper-D dimension follows
  from the actual `4*n` coordinates.
- The upper bounds do not prove the type-one erasure decoder attains
  `f_H`, nor the exact optimized equalities in `codefidelity` and
  `weightedf`. They suffice for the advertised separation inequalities
  when combined with the explicit high protocol and a product-output
  baseline. The newly supplied reset module provides the latter; this
  review does not certify its separate replay or final integration.
- The finite protocol grammar and the local integral converse closure
  have finite local quantum spaces. Representation of every abstract continuous CP
  instrument, joint measurable adaptive policy, or convention allowing
  infinite-dimensional ancillary spaces has not been proved. The
  universal finite-dimensional PPT-channel converse remains valid
  independently of that representation question.
- These modules prove concrete achievable lower bounds and uniform
  channel upper bounds. They do not prove existence of an optimizer for
  an independently defined unrestricted LOCC set, or identify such a set
  with all product-Kraus or PPT channels.
- The explicit cover certifies the required two-sided PSD inequalities
  and its trace. It should not be registered as a proved equality with
  the matrix absolute value or an exact trace norm without that extra
  theorem.

## Exact reviewed sources

All paths below are under `research/four-lab-converse/Extensions/`.

| Source | SHA-256 |
|---|---|
| `ObservationCodeExistence.lean` | `714b6ced96ed0d5232480ff59d8f0acc62eb15833a1ccca4135f4cdaa0f22742` |
| `ObservationPPTBound.lean` | `ccf20f72b64af67ec5a2a9fa7ef4dcbf2a9677b9cc995eedb9e9ef91f46b3dee` |
| `ObservationLocalOperations.lean` | `f2a8cdf3ec33af6e385b8a07717d4c62c4c25e8bdb7440fb9500053713c8b672` |
| `ObservationFiniteLOCC.lean` | `41f1d9660d9e94a232577bb0021b0e5e5ca8ae8bd744b25d7345d6814e53ca1a` |
| `ObservationLabeledCover.lean` | `c1f1ed6ffced23e8f732cdef71ecdac40f2625f663c14fe5f2373b4ae2056049` |
| `ObservationOperationalDecoder.lean` | `ec07ce7f6e3154c24110b22bf11582a8f84f9696aed3953d9636cfc994951caa` |
| `ObservationInstrumentIntegral.lean` | `7a78ceb1409ba1947e7cc5dc09116c8c9819ff3275872376dfc5efd477137336` |
| `ObservationMeasuredLOCC.lean` (`LocalIntegralClosure`) | `5f2e504471a93c1c55f8f7b430f486894c0004cd78ddeb560474436bf13e57c8` |

The reviewer's own, non-independently-reviewed cover version was
`ObservationCodedCover.lean`, SHA-256
`e04e9ae8a4e5a02feae5ae2c621daa2bb5cbda3c85fd7b0ac7028c5901b7f74d`.
