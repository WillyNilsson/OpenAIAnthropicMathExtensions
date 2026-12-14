# Bell formation: full operational exponential strong converse

Willy Nilsson directed and orchestrated this continuation. ChatGPT performed the mathematical work, Lean implementation, manuscript revision, literature comparison and internal AI cross-reviews. This extends the existing Bell paper, OAME-015, and the verified mean-cost theorem in PR25.

## Result

For the state

\[
\rho_c=\frac{1+c}{2}|\Phi_+\rangle\langle\Phi_+|
       +\frac{1-c}{2}|\Phi_-\rangle\langle\Phi_-|,
\qquad 0\le c\le1,
\]

consider any sequence of actual completely PPT-preserving, completely positive, trace-preserving preparation channels. The input is a maximally entangled state with integer rank `M_n >= 1`. If

\[
\limsup_n \frac{\log M_n}{n}<C_{\mathrm{PPT}}(\rho_c),
\]

then there is one `gamma > 0` such that, at every sufficiently large integer copy length,

\[
T(\rho_c^{\otimes n},\sigma_n)\ge1-2e^{-\gamma n},
\qquad
F_{\rm sq}(\rho_c^{\otimes n},\sigma_n)\le4e^{-\gamma n}.
\]

The final public endpoint is `Extensions.BellStrongConverse.operational_strong_converse`. Separate endpoints prove the actual limits `T -> 1` and `F_sq -> 0`. Its Lean parameter is `p=(1+c)/2` in `[1/2,1]`, and the indexing `n+1` covers all positive copy lengths. Fixed-rate versions choose the exponent before the length, input rank and channel, and hold at every positive length obeying that rate cap. The sequence theorem uses the actual extended-real limsup.

The output can be an arbitrary complex quantum state on the entire bipartite space. There is no Bell-diagonal, target-support or output-convergence hypothesis. Trace distance is the literal global matrix trace distance. Squared fidelity is the supremum of squared overlaps over all finite common-ancilla purifications. Its witnesses, boundedness and measurement inequality are proved. The pure Bell endpoint is handled directly; the strict below-zero-cost premise at the separable endpoint is impossible.

## Direct proof from finite mean costs

The earlier written converse used the potential-theory curve. The new proof uses only the already verified identity between the actual operational cost and the infimum of finite exact-mean Fourier costs. It therefore establishes a strong converse at the true cost without first evaluating that cost analytically.

Repeating a finite law and correcting its mean proves local regularity of the cost. Mixing with the uniform law turns a lower mean constraint into an exact one without increasing Fourier budget. A positive exponential tilt then bounds every budget-limited output count tail by splitting on its actual tilted mean. The low-mean case uses Jensen and the original subnormalization; the high-mean case uses the finite mean-cost lower bound. A zero tilt normalizer forces the original sublaw to vanish.

The independent target passes a fixed count test with exponentially high probability by a proved binomial exponential moment. The actual sum of Bell projectors defines that quantum test, with all off-support mass in the rejection outcome. Its probability difference gives the trace-distance bound. Matrix Cauchy--Schwarz, applied to all purifications and the two test effects, gives the squared-fidelity bound. The pure endpoint follows from Fourier inversion and `M/2^n`.

## Manuscript and literature

The manuscript now states and proves the finite tilted bound, cost regularity, uniform finite-rate converse and sequence theorem. Its fidelity convention is explicit and cites Uhlmann's original transition-probability definition. The separate analytic achievability estimate retains its normalization denominator, improving the written tilted rate from `e_b+x` to `e_b+x/2-h_b(x)`.

The [analytic review](analytic-review.md) reconstructs the remaining potential-theory bridge and compares the recent general formation-converse literature. The [semantic review](semantic-review.md) checks all six new modules, actual compiled types and the revised manuscript. The [paper review](../../reviews/bell-formation.md) and generated registry preserve the same formalization boundary. The primary-source comparison distinguishes PPT vanishing-error formation, zero-error preparation, LOCC formation and PPT distillation. It supports a candidate contribution, not an exhaustive priority determination.

## Verification state

The six frozen modules contain 98 new public theorem declarations. Each has strictly compiled, and a separate read-only compiled-type audit checked all 98 types and their transitive axioms. The only observed axioms were `propext`, `Classical.choice` and `Quot.sound`. The source hashes are in [proof-freeze.json](proof-freeze.json).

The clean combined root passed strict compilation, ordinary replay, the compiled type/axiom audit and fresh imported-environment replay: 1,676 public declarations in 129 modules, including these 98 additions. All 1,578 earlier compiled names, types, modules and axiom lists are unchanged. The 134 proof inputs match the frozen checked bytes. Both numerical replays, all 154 unit tests, reference consistency, full PDF typesetting, selected-page visual inspection, release hashes and coordination checks passed. The actual logs and their hashes are preserved in [ROOT_VERIFICATION.json](verification/ROOT_VERIFICATION.json). The declaration count is an inventory, not a percentage of mathematical coverage. Hosted verification is a separate subsequent observation.

## Remaining scientific scope

The explicit analytic cost curve, its half-pair value, the positive-polynomial approximation interface and two sharper quantitative filtering schedules remain written arguments. The analytic review found no invalidating gap, but it does not replace a formal proof or independent human expert review. The strong-converse result does not provide an optimal exponent or a computable rate for convergence of the finite-block cost infimum. The new theorem covers the manuscript interval `0 <= c <= 1`; no additional formal sign-flip symmetry outside the exported plus-probability interval is claimed.

The most useful next analytic target is the normalized positive-polynomial limit lemma: sector mass control and weak zero-measure convergence must imply convergence on the positive ray and the required moving-point upper bound for logarithmic potentials. The supplied analytic review identifies the branch, boundary, reflection and normalization obligations for a full formal treatment. Supplying the extremal inequality as a hypothesis would leave that question open.

## Coordination and publication

The [coordination record](COORDINATION.md) identifies both other Lean chats' inspected sources. Their four-laboratory and repetition proof scopes are preserved. This branch is stacked on PR25 head `5e3d3870e17c5ede1f4ab29a64a677d5d8cf2d0f`; its reservation is `00d46c528ad2d6e9f7ef441a19d1f791540be220`. The successor authenticated scientific source `7e0b199527c5195601f765d355ff02ea159f1349` against all frozen proof and manuscript bytes. The [source-binding receipt](../bell-converse-publication/source-binding.json) preserves the original local checkout qualification, and the [publication continuation](../bell-converse-publication/HANDOFF.md) records the separate hosted-verification handoff.

This handoff is an ordinary authorized public source update. The supervisor owns integration into main and any new external scientific edition. Previous submissions, publication ledger entries, branch heads and evidence archives remain unchanged. No external acceptance, independent human validation or whole-paper formal certification is asserted.
