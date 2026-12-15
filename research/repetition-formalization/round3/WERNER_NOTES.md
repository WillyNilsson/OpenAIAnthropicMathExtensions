# Werner repetition and uniform half-exponent sharpness

## Completed source

The new source is in four modules, with all inherited files unchanged:

- `RepetitionWernerBridge`: actual coordinate and product-score equivalences, positivity and reality, physical tensoring of attained pair inputs.
- `RepetitionWernerValues`: attained pair values at every real tilt and at the antisymmetric endpoint.
- `RepetitionWernerRate`: exact attained even-copy optima over pure product vectors and convex separable states, full root and logarithmic limits, explicit tilted moment.
- `RepetitionWernerSharpness`: one-copy antisymmetric support, accepting-effect bounds, and a literal finite binary-measurement counterexample to every dimension-uniform coefficient above one half.

Each module passed development compilation with the pinned Lean toolchain, `autoImplicit=false` and `warningAsError=true`. The development build reuses the already compiled previous packet. It is not the final clean build, axiom audit or kernel replay; those receipts must be supplied by the round-three release process.

## Actual model and endpoints

`embed` reindexes a bipartite matrix on `D × D` by the exact equivalence `finTwoArrowEquiv D`. Every laboratory vector remains complex. `copies_embed_two` proves that two grouped copies become the literal `WernerQuantum.columnTensor`. `productScores_embed_twoColumn` proves equality of the complete product-score sets, with norm-preserving reshaping in both directions. The original finite Werner optimum is reused at its full physical scope.

Let `d = card D`, with `d ≥ 2`, and `c = (d-1)/(2d)`. The following endpoints have no additional optimization or repetition hypotheses:

- `RepetitionWernerRate.antisymmetric_separable_even_optimum`: the actual maximum of `rt(ρ * P_-^(2n))` over grouped separable states is `c^n`, attained by an actual state for every natural `n`.
- `RepetitionWernerRate.tendsto_antisymmetric_root`: the full sequence of optimal roots tends to `sqrt c`, including odd lengths.
- `RepetitionWernerRate.tendsto_antisymmetric_decayRate`: the actual negative logarithmic acceptance rate tends to `log(2d/(d-1))/2`.
- `RepetitionWernerRate.tilted_separable_even_optimum`: exact attained even-copy optimum for every real tilt `u`.
- `RepetitionWernerRate.tendsto_tilted_explicitMoment`: the full logarithmic rate equals zero for `u ≤ 0`, and otherwise the maximum of `log((1+exp u)/2)` and `log(1-c+c*exp(2u))/2`.

The existence of the attaining even-copy state is proved by tensoring an actual attaining pair input, not by asserting an optimizer exists. The trace score on every resulting convex mixture is the literal Born score. `separableStates_density` from the inherited packet proves positivity and trace one for this state class.

## Uniform sharpness

`RepetitionWernerSharpness.exists_larger_coefficient_counterexample` states that for every real `α > 1/2` there are a natural finite dimension `d ≥ 2` and an actual two-copy grouped separable density `ρ` such that:

- The score is the actual real antisymmetric accepting effect, with `0 ≤ P_- ≤ I`.
- Its actual one-copy separable support is exactly `1/2`.
- Its actual binary threshold-one tail is strictly greater than `exp(-2*α*D_bin(1 || 1/2))`.

This closes the first, dimension-uniform coefficient assertion in Proposition `op:sharp`. It does not close the stronger construction for every prescribed fixed `0 < s < t ≤ 1`. That part of the manuscript needs the random-projector/Gaussian/net argument and remains separate.

## Scope boundaries

No quantum relative-entropy, twirling or CEMI premise is imported. The support and acceptance-rate results do not by themselves establish the full separable Werner entropy curve. That interpretation still requires the exact type theorem and the actual quantum twirl/relative-entropy reduction. The module states no exact odd-copy optimum. The existing all-copy root-limit theorem controls those intervening lengths.

The incomplete first development elaborations were ordinary proof-development errors involving coordinate simplification, coercions and normalization. No proof placeholders, axioms or relaxed proof checks were introduced.

Willy Nilsson directed and orchestrated the research. ChatGPT performed the new Lean proof development and this internal semantic review.
