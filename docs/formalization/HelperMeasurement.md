# Helper-measurement formalization handoff

This work supplies a concrete finite-dimensional helper instrument for the finite pure-ensemble domain already used by the graph-entropy development. It is an operational bridge, not a new-paper or originality claim. The isolated module passed strict compilation, an axiom/type audit and imported-environment replay. The combined release requires the supervisor fresh aggregate replay.

## Mathematical construction

Let `p` be a nonnegative diagonal table and let `v_z(e) = sqrt(w_z) u_z(e)`. The ensemble premise requires equality of every complex matrix entry with the desired diagonal state. Its diagonal entries imply `sum_z normSq(v_z(e)) = p(e)`. Therefore every `v_z(e)` is zero wherever `p(e)` is zero.

The helper starts in the explicit canonical purification with coefficients `sqrt(p(a))` on `a=e` and zero elsewhere. Its reduced state is proved to be `diag(p)`, and its squared norm is one when `sum p=1`.

For each original outcome, the Kraus bra has coefficient `v_z(e)/sqrt(p(e))`. For each zero-support coordinate an auxiliary computational-basis bra completes the operator identity. These added outcomes have zero probability on the canonical input. Completeness is proved on the entire helper space, not merely the support of the input. No strict-positivity assumption on source entries or outcome weights is introduced.

The contraction of this actual helper operator with the canonical input is exactly `sqrt(w_z) u_z`. When the supplied branch vectors are normalized, the Born probability is exactly `w_z`. Conversely, completeness implies the same ensemble density identity. This proves an equivalence between actual realization and the existing all-entry covariance condition.

The module also defines the ancilla extension explicitly, with matrix entries representing identity on the ancilla and the Kraus bra on the helper. Its mixed-state update is `T_z rho T_z^*`. Positive inputs produce positive outputs for every finite ancilla, and completeness preserves total trace. The matrix update is proved to agree with the pure coefficient-level branch operation. The real outcome traces are nonnegative and sum to one on a normalized positive input.

Finally, the finite physical score set with supplied Schmidt data equals the existing `StarMeasure.scores` set. The established greatest-score/least-price theorem transports through that equality. A further composition with the current `StarGraph` theorem connects the physical score to the stable-set graph entropy on the occupied cells.

## Scope that must remain explicit

The modeled helper operators have scalar output and rank at most one. Optimization uses finite outcomes, a canonical purification, and explicitly supplied Schmidt data on the common finite alphabet used by the existing theorem. General Schmidt/SVD existence, padding unequal alphabets, arbitrary-purification equivalence, refinement of higher-rank outcomes, adaptive LOCC and asymptotic claims remain outside this proof. The result is not a formalization of the entire graph manuscript or portfolio.

## Integration

Only the new `Extensions/HelperMeasurement.lean` file belongs in the helper commit. The root supervisor owns umbrella imports, claim registration, papers and their generated appendices. The exact upstream `StarGraph` source from commit `234f86f39e462611e107a285548735833094d173` is a temporary local build dependency; it must not be duplicated in the helper commit. The integrated supervisor head, which already contains that upstream change, is the self-contained release source.

All authored public theorems must be covered by the final registry fragment. Use the actual compiled audit for exact types and axiom dependencies. Preserve the final clean build and replay results, and distinguish imported-environment replay from a fresh replay of all dependencies. The parent supervisor performs the combined release replay.

The conceptual review by the separate ChatGPT reviewer is AI review. It is not independent human expert review. Mathematical and technical work: OpenAI ChatGPT. Research direction and orchestration: Willy Nilsson.

## Exact source and validation

Local implementation commit: `f9c2c0df4c07443c686acf879daa33ac1b59f21c`. Integrated source hash: `e6cb285a292b464a9a215dc8f8d69cfee349deda7f2b74734bde2a74c9e7e99f`. The implementation contains 27 authored public theorems. The audit inspected all 80 imported project declarations and found only `Classical.choice`, `Quot.sound` and `propext`. This count includes inherited dependencies and does not attribute those dependencies to the new module.

The strict build used Lean 4.33.1 with the unchanged repository dependency pins. The aggregate workflow publishes the exact statement types, proof-input hashes and fresh replay separately. See the [theorem index](../theorems.md) and graph paper claim map for the final integrated evidence.

## Reproduce the integrated result

Use the [repository reproduction commands](../../README.md#reproduce-the-results) on the final supervisor source. They build the whole project, audit every compiled declaration and perform the fresh combined kernel replay. The individual worktree paths and commit IDs above record the local implementation history; the integrated public proof-source checkpoint is `f4d69b3f452b3076ad7751a4fef406797318388c`. The final release receipt records the exact source hashes and combined validation.
