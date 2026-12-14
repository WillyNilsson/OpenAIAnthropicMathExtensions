# Bell mean-constrained operational cost: completion handoff

Willy Nilsson directed this work. ChatGPT performed the mathematical, formalization, implementation and review work. This is a continuation of PR21, with the two other Lean specialists checked before the new scope was reserved.

## Result

For every plus probability in the full interval from zero to one, the cost of preparing the actual i.i.d. Bell tensor states under completely PPT-preserving trace-preserving quantum channels equals the infimum, over positive finite block lengths, of the normalized natural logarithm of the minimum Fourier budget among probability laws with the correct count mean.

The direct exported statement is:

```lean
Extensions.BellMeanAttainment.iid_quantumCost_eq_iInf_finite_minimum
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
  quantumCost (fun n => BellTensorPower.groupedTensor p (n+1)) =
    ⨅ n : ℕ,
      ((Real.log (minimumBudget p (n+1)) /
        ((n+1 : ℕ) : ℝ) : ℝ) : EReal)
```

The left side uses actual complex-linear CP/TP/PPT maps, literal global matrix trace distance, and an extended-real limsup of the resource rank's normalized natural logarithm. The tensor target is defined independently from one-copy matrix entries and then identified with its product sign mixture. The right side uses actual normalized finite sign laws; the inner minimum is proved to be attained.

## What closes the proof

The forward direction repeats an arbitrary mean-correct finite block, selects an actual count atom by a proved variance bound, applies an explicit nonnegative Dirichlet filter, adjoins an independent clipped reserve and averages over coordinate permutations. It proves the full law's error and Fourier budget, constructs an actual allowed preparation channel, and handles all positive integer target lengths. A fixed integer accuracy parameter is sent to infinity after the output-length limit. Neither concentration nor convergence nor a rate inequality is supplied as a substitute for this construction.

The converse appends an actual independent product reserve that corrects the mean exactly. Its Bernoulli parameter is proved to be valid. A finite total-variation bound controls the mean defect and makes the extra cost vanish. Deterministic endpoint laws are handled separately, with exact cost log two. Compactness and continuity prove that each fixed-size mean-constrained minimum exists, and the final module formally matches the manuscript's nested minimum/infimum notation.

The new manuscript proposition states the fixed-accuracy construction's exact error and rate bounds. The written polynomial-error proof now uses the checked binomial discrete derivative and explicit adjacent-shift bound.

## Scope that remains written

The explicit potential-theory curve, its half-pair value, the positive-polynomial approximation interface and exponential strong converse remain written arguments. The earlier polynomial-error and square-root/logarithmic schedules are separate written quantitative refinements; the generic finite filter/error/budget bounds and the alternative all-length cost proof are formalized. No optimum finite block length, computable block-size convergence rate, independent human review or exhaustive novelty determination is claimed.

The [semantic and primary-literature review](semantic-literature-review.md) records ten primary sources, known prior channel/exact-cost results, the precise novelty boundary, and which modules were reviewed independently of their authors. The [paper review](../../reviews/bell-formation.md) and generated theorem registry report the same limits.

## Verification state

The clean combined root build, ordinary kernel replay, compiled theorem-type/axiom audit and fresh imported-environment replay all passed. The project contains 1,578 registered public theorem declarations across 123 modules; this continuation adds 381 declarations in 13 modules. All transitive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`. Counts are an inventory, not a coverage percentage. All 154 unit tests, numerical replay, bibliography, manuscript compilation and release-hash checks passed. The 22-page Bell PDF was visually inspected, including its abstract, fixed-accuracy proposition, proof scope and generated evidence appendix. Exact checked bytes and gate logs are recorded in [the local verification receipt](verification/ROOT_VERIFICATION.json) and [proof-freeze.json](proof-freeze.json). Hosted PR checks are recorded separately after publication.

The enlarged whole-project theorem catalogue required a bounded local review-index compatibility repair. The complete Bell manuscript plus all formal sources exceeds the existing single-packet model-review limit and is explicitly rejected before reservation or transport. No proof material is truncated and no model/token/spending limit was increased. [The tooling review](release-tooling-review.md) records the exact sizes and regression tests; a future bounded multi-part review needs its own design.

## Coordination and publication

The isolated branch starts at PR21 head `3127d504abc02b52dba5cd654d51ef3941842b35`. The [coordination record](COORDINATION.md) identifies both specialists' inspected handoffs: the four-laboratory low-source converse and repetition universal covariance remain their assignments. Their proof paths are unchanged here.

The immutable scientific source is [`8054afc58e2d115229e8b27283ba157a9c6488a8`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8054afc58e2d115229e8b27283ba157a9c6488a8), tree `1a57beda900f3d49b99f1dac7b142f5db742cab0`. Its 128 proof inputs, manuscript and PDF bytes exactly match the checked files. The following metadata-only handoff binds this source in the verification receipt, brief and appended publication-intake observation. The continuation is prepared as a stacked ordinary research PR against PR21. The supervisor retains integration into main and any new external scientific edition decision. The earlier publication ledger, submitted files, PR21 head and hosted evidence remain unchanged. Hosted checks and their exact checked head/tree are recorded separately after completion.
