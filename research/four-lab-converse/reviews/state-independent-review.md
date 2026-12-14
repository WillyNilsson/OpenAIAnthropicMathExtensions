# Independent semantic review of the coded-state converse

Date: 2026-12-14

Reviewer: `coded_preparation_witness`.

## Bounded conclusion

**Semantic review passed for the source snapshots listed below.** I found
no substantive error in the new helper and core covers, the labelled-state
converse, the good-code existence argument, the operational decoder or
reset identities, or their final aggregation. The final existence theorem
uses the same actual source matrices for geometry, observation, high
conversion fidelity, the low product-output baseline, and the universal
PPT upper bound. Its only numerical premises are `n ≥ 1` and `k ≥ 3`.

This is a source-level mathematical and interpretation review of other
authors' new components. It is not a new kernel replay. My five newly
authored generic bound/operation/integration modules are excluded from
this independent review; they were reviewed by `coded_core_design`.
Earlier preparation and decoder modules are used as explicit dependencies
and checked here only for the state and register conventions being
composed. The supervisor's combined audit and fresh replay remain a
separate registration requirement.

## Reviewed source identity

All Lean paths in this table are under
`research/four-lab-converse/Extensions/`.

| Source | SHA-256 |
|---|---|
| `ObservationHelperCover.lean` | `5fe6464fc355c6c56cebe33d157cdbc0c5d49d2acd6dca27ca4fe89786e4923b` |
| `ObservationCodedCover.lean` | `e04e9ae8a4e5a02feae5ae2c621daa2bb5cbda3c85fd7b0ac7028c5901b7f74d` |
| `ObservationLabeledCover.lean` | `c1f1ed6ffced23e8f732cdef71ecdac40f2625f663c14fe5f2373b4ae2056049` |
| `ObservationCodeExistence.lean` | `714b6ced96ed0d5232480ff59d8f0acc62eb15833a1ccca4135f4cdaa0f22742` |
| `ObservationOperationalDecoder.lean` | `ec07ce7f6e3154c24110b22bf11582a8f84f9696aed3953d9636cfc994951caa` |
| `ObservationResetProtocol.lean` | `0cad659a1de9a5e95dce068033c29e41774ec7d9ed742a95450ce180d612edde` |
| `ObservationFourLabConverse.lean` | `800404ee83619832919683b122003f70efdec432abf84b0a9d1fcd6c806d24ce` |

The manuscript comparison used
[`observation.tex`](../../observation-thresholds/observation.tex), SHA-256
`ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`,
especially `allorders`, `codedomega`, `codefidelity`, `weightedf`, and the
BD partial-transpose argument in `ratehidden`. I also checked the declared
scope in
[`NEXT_CORE_TARGET.md`](../../four-lab-formalization/NEXT_CORE_TARGET.md).

The aggregation author reported strict compilation with exit code 0 for
the final snapshot. I inspected its development log: the main existence
theorem, actual reset endpoint, and local-integral-closure corollary each
report only `propext`, `Classical.choice`, and `Quot.sound` as axioms.
This report does not substitute that development evidence for the fresh
combined verification gate.

## 1. Actual helper operator and code-weight identity

`flagsData` is an explicit basis equivalence from
`((flagC,dataC),(flagD,dataD))` to flags followed by data. It does not
identify different physical operators by notation. The active cover is
the identity on the four-dimensional flag pair tensored with the
**unnormalized** two-qubit data Bell projector. The latter is proved to be
a vector outer product. Therefore an active coordinate contributes trace
8 and an inactive coordinate contributes trace 16, exactly as required.

`partialTranspose_localOperator_true` transposes the actual D flag and
data indices. It replaces the data swap by the unnormalized Bell matrix
while retaining the flag signs. `partialTranspose_localPower_one` and
`partialTranspose_codedMatrix_one` then factor the actual transposed
type-one helper operator as the type-zero sign operator times the
explicit positive cover. Commutation of those factors is proved. The
finite coordinate product uses the imported immutable product-matrix
library and is regrouped back into the original C/D laboratory basis.

The code word is literally `Hᵀ u`, through `codeWord H u j = Σ_i H i j * u i`.
`wordWeight_eq_hamming` identifies the product of active-coordinate
factors with `(1/2)^hammingWeight (codeWord H u)`. Thus `totalWeight H`
is the manuscript's `d f_H`, including the zero word. No code-profile
variable is substituted for an actual binary matrix.

## 2. Full-state transpose, normalization and positive cover

`partialTransposeBD` changes precisely the B and D row/column coordinates
of the original `((A,B),(C,D))` matrix. `coreCutEquiv` changes its index
order to `(B,D)|(A,C)`, and `coreCut_partialTransposeBD` proves that this
literal operation agrees with `Third.pt`, which transposes the first
factor. The cut is a basis regrouping for the analysis; it is not an
extra operation granted to the laboratories.

After the BD transpose, the terminal indices are exchanged. The selected
helper block is still indexed by the binary sum of the terminal words.
`phaseSwap` combines this terminal exchange with the actual type-zero
helper operator. Its Hermiticity, square identity, and commutation with
the cover are proved. The two positive inequalities follow from the
explicit factorization

\[
Q\pm W_1^{\Gamma_{BD}}
=\tfrac12(I\pm V)Q(I\pm V)^\dagger.
\]

The normalization is the actual state factor `1/(d L)`, with
`L = 16^|J|`. The terminal anchor sum contributes `d`; the helper trace
contributes `L` times its code weight. Their cancellation in
`coreCover_trace_re` leaves `totalWeight H`, not an extra factor of `d`.
The type-zero cover is the normalized identity on the full four-party
space and has trace `d`. Neither cover is asserted to be a density
matrix of trace one.

These cover statements do not need full rank. Full rank is used later
for the strict observation witness and is obtained from the selected
code. The underlying core is the previously proved matrix equal to the
uniform phase-Bell/record preparation, with independently derived PSD
and trace-one properties.

## 3. Label placement, signs and Bell target

`labelFront` retains the C label as an orthogonal block index.
`labelPartialTransposeBD` leaves both the label and the C helper
untransposed. `labelCutEquiv` is exactly
`(B,D)|(A,(label,C))`, with unequal input dimensions handled by the
imported operational PPT theorem.

The boolean convention is consistent throughout:

- `codedCore H false` is type zero, decoded perfectly by the phase
  protocol.
- A true assignment in `labelledCore` selects `codedCore H false`.
- `rationalCorePlus` uses `choice`, so the large positive-sign label mass
  selects type zero.
- `rationalCoreMinus` uses `!choice`, so only the small negative-sign
  label mass selects type zero.

The cover uses exactly the same negated boolean assignment as the state.
Its normalized trace gives the weighted bound with type-zero contribution
1 and type-one contribution `totalWeight H / d`. The estimate by
`f_H + b_*` is an explicit relaxation of that weighted bound; it is not
misrepresented as an equality or an optimality statement. The rational
probability distribution and bias supply `b_* ≤ 1/(R-1)`, and the actual
choice `R=d²+1` gives the displayed `d⁻²` term.

`phaseBell_zero_eq_bell` identifies the two libraries' normalized **full
dimension-d** target projectors. `bellOverlap_eq_rt` connects the earlier
decoder objective with the generic operational objective. On a density
output this is `Tr(Φ_d ρ)`, the squared fidelity with the pure Bell target;
it is not root fidelity or the fidelity of a smaller target.

## 4. The exhibited high protocol remains four-local

The grouped `highMap` first applies a right-local instrument that reads
C's entire `(label,helper)` record while retaining A. It then applies the
selected left-local instrument that reads D and corrects B. Its local
completeness identities are proved, and `highMap_finiteLOCC` constructs
the protocol using actual finite-instrument constructors.

This grouping does **not** hide a joint quantum operation between B and
D or between A and C. The inherited `labelDecoderKraus_local_form` is
literally

\[
I_A\;\otimes\; Z_B(x(c,d))\;\otimes\;
\langle l,c|_C\;\otimes\;\langle d|_D.
\]

The basis bras are separate local measurements. Their classical outcomes
determine the phase applied at B; A is unchanged. C and D can announce
their results to B, which then applies its correction. No joint quantum
communication or additional shared entanglement is needed for this
exhibited channel.

`cutDecoderKraus_factor`, `highMap_apply`, and `highMap_labelCut` prove
that the grouped channel is exactly the sum of those original four-local
branches. Every outcome is included. The grouped output order is BA
rather than AB. `bellOverlap_swap` proves invariance of the actual Bell
overlap under that explicit swap for every output matrix, so this order
change is accounted for rather than silently ignored.

The observation experiment's unknown basis belongs to the observer's
information model. The conversion experiment knows the source and its
basis, as in the manuscript. The decoder's use of the known label and
record bases therefore introduces no new information assumption.

## 5. Reset baseline and actual good code

`resetKraus` is the matrix unit that reads one input basis word and
prepares the zero terminal word. Its complete family is proved to sum to
the identity effect. The two-step `resetMap` is constructed in the finite
local grammar, and `resetMap_apply` proves its output on every matrix is
`trace X • productZero`. Hence it has Bell overlap exactly `1/d` on every
normalized input. For the actual BD/AC source basis these basis reads
factor into the individual laboratory basis reads, and both terminal
outputs are fixed zeros. This baseline does not use a postselected event
or a probability-one assumption supplied by the caller.

`exists_good_fourfold_code` evaluates an exact finite sum over all actual
binary matrices. Nonzero characters give the single-column average
`3/4`; independent columns yield the fourth-power estimate. A matrix is
selected with nonzero-word weight below one. A nonzero vector in its
transpose kernel would itself contribute one, so full row rank follows.
The final existence theorem therefore does not assume either the desired
weight profile or full rank.

## 6. Final composition and limits of the result

`RationalFourLabCertificate` is first assembled over generic finite index
types and then instantiated at `Fin n` and `Fin (4*n)`. Its
`terminalBits` and `terminalDimension` fields explicitly identify the
actual terminal dimension with `2^n`. The final
`exists_fourLab_rational_separation` keeps the same H and same labelled
pair in every field. Its observation fields specify C-only Haar equality
through k and four-independent-frame Haar inequality at k+1, matching the
literal experiments in the manuscript. Equality at zero copies is also
included, which causes no weakening of the positive-copy statement.

The high-source lower bound is achieved by the explicit decoder. The
low-source lower baseline is achieved by the reset map. The low-source
upper bound quantifies over every actual CP/TP/completely PPT-preserving
channel on the stated cut, and a separate corollary covers every channel
in the finite adaptive local grammar. There is no abstract fidelity or
trace-norm premise in the final existence statement. The helper D
dimension is proved to be `d^8`.

The following statements remain outside this packet's result:

- The exact type-one erasure decoder and its optimal fidelity `f_H`, and
  the two exact weighted **optimal** fidelity identities. A proved upper
  bound and the product baseline are not those attainment theorems.
- The optimized real-label construction and the simultaneous bound
  `dim C = O(k^3 d^12)`. The current rational label is finite and sufficient
  for the certified threshold and operational inequalities, but it does
  not establish that size claim.
- Representation of arbitrary abstract continuous instruments by Kraus
  densities, and globally measurable adaptive-policy representation.
  `low_source_localIntegralClosure_bound` is explicitly a further
  converse for the recursive integral class, not an assertion that it
  characterizes all such policies. The interpretation errors and final
  correction are recorded in
  [`measured-instrument-repair.md`](measured-instrument-repair.md).
- A fixed-error sample-complexity guarantee from the nonzero observation
  signal, or the k≥5 necessity direction of the moment criterion.

I requested one minor wording correction while reviewing the evolving
aggregation: its finite-protocol corollary does have a supplied code-weight
estimate, which the final existence theorem subsequently discharges.
The final source states that distinction explicitly. No reviewed proof
file was changed as part of this state audit.
