# Actual quantum conditional mixtures for OAME-014

## Completed module

`Extensions/RepetitionQuantumMixture.lean` connects the actual finite POVM,
actual coordinate marginals, and actual conditioned density matrices to the
classical empirical-mixture theorem. Its main endpoint is
`block_mixture_approximation`. No quantum realization of a classical vector
is assumed: the positive matrices realizing the conditional vectors are
explicitly constructed and their Born identities proved.

The module imports the frozen tomography, classical, conditioning, selection,
and trace-norm modules. The subsequent uniform selection/epsilon/Ramsey
assembly belongs to `RepetitionDeFinetti`, owned by the other agent.

## Main endpoint

Let `J` be a finite block type, `L` a finite nonempty site type, and `H` a
finite nonempty local basis. Put `Q = RepetitionTomography.Outcome H`.
Let `rho` be an actual positive trace-one matrix on `(J × L) -> H`.

`sampleEmbedding t` retains the sites `j |-> (j,t j)`. The explicitly
averaged one-site-per-block state is

\[
\bar\rho=\frac{1}{|L|^{|J|}}\sum_{t:J\to L}
  \rho_{\{(j,t_j):j\in J\}}.
\]

Choose distinct helper and target blocks `j1,j2 : J`. The module constructs
the finite ensemble `blockWeights rho j1`, indexed by complete helper words
`z : L -> Q`, and one-site matrices
`blockConditionalState rho j1 j2 hne z`. The weights are nonnegative and
sum to one. Every matrix is positive with trace one.

Suppose the actual joint Born distribution
`p = tensorProbabilities rho` satisfies

\[
|\Pr_p[O_s=O_t]-c|\leq\delta\quad(s\ne t),
\qquad c,\delta\geq0.
\]

Then `block_mixture_approximation` proves

\[
\left\|\bar\rho-\sum_z w_z\sigma_z^{\otimes J}\right\|_1
\leq K(J,H)\,2|J|\sqrt{|Q|\left(\frac2{|L|}+4\delta\right)}.
\]

The norm is exactly `RepetitionMarginal.traceNorm`, and `K(J,H)` is the
strictly positive finite constant proved in the tomography module. The
mixture uses actual finite sums and literal tensor matrices.

The hypothesis `j1 != j2` ensures that the conditioned helper block and the
retained target site are disjoint. The uniform de Finetti assembly handles
the small-copy cases separately and supplies two distinct blocks in the
nontrivial case.

## Constructing the actual conditional density

The proof uses the **complete helper outcome word** as the conditioning
label. This simplifies the quantum implementation while preserving the
classical estimate: the empirical helper frequency remains measurable with
respect to the complete word, so the same conditional Jensen argument
applies.

For each target position `l : L`, `targetHelperEmbedding` retains the
target site `(j2,l)` together with the entire helper block `(j1,L)`.
`targetHelperWords` identifies this retained word space with the literal
bipartite basis `H × (L -> H)`. The corresponding actual reduced density is
`targetHelperState`; its uniform average over `l` is
`targetHelperAverage`.

For the actual product POVM effect `tensorEffect z` on the helper block,
apply `RepetitionConditioning.conditional` to this averaged bipartite state,
then normalize. Null branches use the already constructed maximally mixed
density. Positivity comes from the actual square-root instrument proved in
the conditioning module.

The key exact numerator theorem is `targetHelperAverage_jointLaw`:

\[
\operatorname{Tr}\bigl[R\,(E_a\otimes E_z)\bigr]
=\sum_{\omega:\,\omega|_{j1}=z}p_\omega V_{j2}(\omega)_a,
\]

where `R` is the averaged target/helper state. Summing over `a` gives
`targetHelperAverage_mass`, identifying the normalization mass with the
actual helper-word probability. Thus `blockConditionalState_probabilities`
proves that the Born vector of the constructed density is exactly

\[
\Pr_{\sigma_z}[a]=\mathbb E_p[V_{j2,a}\mid \omega|_{j1}=z],
\]

with the same physical fallback on zero-mass fibers. The independent-fallback
classical theorem is essential here: it does not require the empirical
reference vector itself to be realizable by a quantum state.

## Sampling and measurement identities

The arbitrary-coordinate partial trace and the POVM are connected by exact
identities:

- `coordinateMarginal_pairing` is trace duality with the actual lifted test
  `coordinateLift`.
- `tensorEffect_split` factors the tensor POVM under the actual
  selected/omitted word equivalence.
- `tensorProbabilities_coordinateMarginal_event` identifies marginal Born
  probabilities with the literal finite pushforward of the full outcome law.
- `coordinateMarginal_expectation` gives the same identity for any outcome
  statistic.
- `sampledAverage_probabilities` identifies the actual averaged quantum
  state with the exact `RepetitionClassical.selectedLaw`.
- `densityPowerMixture_probabilities` identifies the actual quantum
  density-power mixture with the exact classical product mixture.

The final trace-norm inequality follows by applying the classical
`empirical_bound_fiberMixture` and the proved tomography reconstruction
estimate to these exact identities.

## Pair homogeneity interface

`agreement_pair_eq` accepts any injective `e : Fin 2 -> J × L` and proves

\[
\Pr_p[O_{e(0)}=O_{e(1)}]
=\operatorname{Re}\operatorname{Tr}
 \bigl(E_{\rm equal}\,\rho_e\bigr).
\]

Here `E_equal` is the actual `RepetitionTraceNorm.equalOutcomeEffect`.
That module proves `0 <= E_equal <= I` and its sharp trace-norm test bound.
Consequently, the ordered two-site marginal homogeneity supplied by Ramsey
implies the scalar agreement hypothesis of the block endpoint. Reversing a
pair is handled by the already proved classical symmetry of agreement.

## Lean interface and continuation details

The exported block definitions retain explicit `DecidableEq J`,
`DecidableEq L`, and, where needed, `DecidableEq H` parameters. This permits
specialization to the canonical finite ordinal instances used by the final
ordered selection proof.

The classical module internally constructs some function-space `Fintype`
instances with classical decidable equality. Their enumerations need not
reduce definitionally to the corresponding concrete instances. The bridges
prove equality of their universal finite sets extensionally; a private
cardinality-irrelevance lemma transports the uniform normalization factor.
These are proved equalities, not casts justified by assumptions.

For generic partial-trace pairing, identity matrices on a word complement
likewise use an explicitly aligned classical equality instance. This avoids
expensive definitional reduction of different finite equality procedures.
No heartbeat or linter setting was weakened.

## Verification

The strict pinned build succeeded:

```sh
env LEAN_NUM_THREADS=2 lake build Extensions.RepetitionQuantumMixture
```

The final module build took 5.3 seconds. A separate axiom audit checked all
49 public theorem declarations. Every one depends only on `propext`,
`Classical.choice`, and `Quot.sound`.

Frozen source identity, 677 lines:

- SHA256: `dbd611399d3e47e6eacdfebfdfc8d4b10854c3afae01fe79fe0fc65b6fcfd74f`
- Git blob: `3f01367c985bc385c490dc66c74b14240ba9730c`

The parent owns the combined exhaustive declaration audit, fresh kernel
replay, registry/documentation updates, and GitHub integration.
