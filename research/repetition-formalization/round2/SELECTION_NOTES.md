# Actual uniform ordered marginal selection

## Verified modules

`Extensions/RepetitionStateSpace.lean` defines the actual density-matrix set
by positive semidefiniteness and complex trace one. It proves that each density
lies below the identity, has operator norm at most one, and that the state
space is closed and compact. For every positive tolerance it constructs a
fixed finite total coloring of matrices whose density-matrix cells have
diameter strictly below that tolerance in the literal trace norm
`Re Tr(sqrt(E†E))`. The proof uses compact metric covers and the proved norm
comparison from `RepetitionTomography`.

`Extensions/RepetitionSelection.lean` defines `coordinateMarginal e` for an
actual injection of finite coordinate sets. `splitIndex` partitions the
original coordinates into selected labels and their literal complement;
`splitWords` reassembles the two words. The marginal is exactly the sum over
omitted words. Positivity and trace preservation are proved. The module also
proves exact composition of two selections, finite sums and real scaling,
the marginal of an arbitrary tensor product including all omitted trace
factors, and the normalized tensor-power marginal identity.

Its central theorem `uniform_ordered_marginal_homogeneity` gives, for fixed
arities `r` and `2`, selected size `M`, positive tolerance, and a finite
dependent family of local basis types, a threshold uniform over all input
states and every larger number of sites. It returns one increasing embedding
`Fin M ↪o Fin n` such that every pair of ordered `r`-site marginals is close
and every pair of ordered two-site marginals is close, simultaneously for
all laboratories. The finite color maps are constructed before the input
states; the color type is their dependent finite product. The theorem uses
the proved `RepetitionRamsey.finite_homogeneous_two_ordered` theorem.

`uniform_selected_state_homogeneity` states the same conclusion directly on
the selected `M`-site density matrices, using exact marginal composition.
No permutation symmetry is assumed.

## Exact trace-norm infrastructure

`Extensions/RepetitionTraceNorm.lean` proves the sharp estimates used to
propagate the selected-state errors. Its central spectral argument proves
that `A ≤ B` and `-A ≤ B`, with `A` Hermitian, imply
`traceNorm A ≤ Re Tr B`. This is a trace inequality; it does not assert
operator monotonicity of the matrix absolute value.

Consequences proved in the module include:

- The exact trace-norm triangle inequality for Hermitian matrices.
- Absolute homogeneity under real scalar multiplication.
- Finite nonnegative mixture bounds and errors between two finite mixtures.
- Distance from a fixed Hermitian matrix to a probability-weighted average,
  including the uniform-diameter bound with constant one.
- Exact trace-norm invariance under simultaneous equivalent reindexing of
  rows and columns, for arbitrary complex matrices.
- Trace-norm contraction of Hermitian inputs under every positive,
  trace-preserving real-linear matrix map.
- Sharp contraction for the actual bipartite partial trace and the actual
  injective-coordinate marginal, including differences of density matrices.

The contractivity theorem is specialized to verified positive trace-preserving
maps, so no channel or norm property is supplied as a substitute for the
desired marginal estimate.

The module also constructs the actual two-site equal-outcome POVM effect,
proves that it lies between zero and identity, identifies its exact Born
event probability, and proves its error bound with constant one.

## Completed central finite-mixture selection

`Extensions/RepetitionDeFinetti.lean` now proves the manuscript's actual
`tn:selection` statement as `uniform_common_tensorPower_mixture`. For every
finite dependent family of nonempty finite local basis types, every `r >= 2`,
and every positive tolerance `eta`, it supplies one threshold `N` such that
for all `n >= N` and all families of density matrices on the literal `n`-site
word spaces, there is one common increasing embedding `Fin r ↪o Fin n` and
one finite density ensemble per laboratory. Each selected marginal is within
`eta` of the corresponding actual finite mixture of identical one-site
density tensor powers.

`DensityEnsemble` records an explicit `Fin size` alphabet, nonnegative real
weights summing to one, and actual positive matrices of trace one. Its
`tensorMixture` is the literal finite weighted matrix sum. The output is
stronger than an unspecified probability-measure representation in that it
supplies finite ensembles directly.

The final composition proves each previously separate interface:

1. One block length and positive cell tolerance are chosen uniformly across
   the finite family, before invoking Ramsey or receiving any input state.
   A reciprocal sequence and continuity of the complete error expression
   justify the parameter choice.
2. The selected `r * ell`-site state is identified with successive blocks by
   an actual full coordinate selection through `finProdFinEquiv`.
3. Each one-site-per-block sample is an increasing embedding in the original
   selected order. Exact partial-trace composition identifies its state.
4. Pair-marginal homogeneity yields the actual equal-outcome agreement bound.
   Reverse-order pairs use only symmetry of the scalar equality event; no
   swap symmetry of the two-site state is assumed.
5. `RepetitionQuantumMixture.block_mixture_approximation` supplies actual
   conditional one-site densities, their finite helper-word probabilities,
   and the reconstruction estimate. These probabilities and states are
   repackaged by a finite equivalence without changing the matrix mixture.
6. Exact trace-norm convexity bounds every ordered sample's distance from
   the sampled average. The triangle inequality and the preselected scalar
   parameters give the requested tolerance. The same ordered sample is used
   in every laboratory.

The conventional physical dimension assumption is explicit: each local basis
type is nonempty. The theorem covers arbitrary positive finite local
dimensions and finite dependent lists; it does not supply a numerical Ramsey
threshold.

## Verification and remaining global theorem

All four modules build under pinned Lean 4.33.1 with `autoImplicit=false`
and `warningAsError=true`. The central printed axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`.

The complete finite-mixture selection theorem is proved. The paper's global
positive-operator tensor theorem additionally requires the insertion-family,
Gram, prefactor, and ordered-limit assembly owned by the supervisor. That
global result must be reported separately from this completed selection lemma.
