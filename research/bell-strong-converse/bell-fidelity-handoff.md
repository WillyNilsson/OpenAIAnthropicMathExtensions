# Bell fidelity bridge handoff

**Date:** 14 December 2026. **Owner:** ChatGPT/Codex under Willy Nilsson's direction. **Source:** `Extensions/BellFidelity.lean`. **SHA-256:** `71e69b904a33bf0135c7f87095e510264e20e179f2400a35a9dc801323a0e868`.

## Result and physical meaning

The new module defines squared Uhlmann fidelity by the supremum of squared overlaps of all finite purifications. Its defining set is

\[
\left\{\left|\operatorname{Tr}(AB^\dagger)\right|^2:
k\in\mathbb N,\ A,B\in\mathbb C^{I\times k},\
AA^\dagger=\rho,\ BB^\dagger=\sigma\right\}.
\]

The entries of `A` encode the pure vector on system `I` and ancilla `Fin k`; its system marginal is exactly `AA†`. The trace in the overlap is the complex conjugate of one common inner-product convention, with the same modulus. The supremum permits every finite `k`, including ancillary dimensions larger than the system. The theorem `purificationOverlap_mem` explicitly reindexes any finite ancillary type to `Fin(card K)`, preserving both marginals and the overlap. Positive semidefinite states have common purification witnesses from their matrix square roots. The entire value set is bounded by the product of the state traces, independently of `k`.

For every finite system, positive semidefinite `rho,sigma` and actual binary effect `0<=E<=I`, the module proves

\[
F(\rho,\sigma)\le
\left[\sqrt{\operatorname{Tr}(E\rho)\operatorname{Tr}(E\sigma)}+
\sqrt{\operatorname{Tr}((I-E)\rho)\operatorname{Tr}((I-E)\sigma)}\right]^2.
\]

For trace-one states it further proves

\[
F(\rho,\sigma)\le2\left[\operatorname{Tr}(E\sigma)+
\operatorname{Tr}((I-E)\rho)\right].
\]

The proof applies `Third.trace_cauchy` to `sqrt(E)A,sqrt(E)B` and to `sqrt(I-E)A,sqrt(I-E)B`. Cyclicity of the actual matrix trace identifies their squared norms with the corresponding measurement probabilities, and their complex overlaps add to the original overlap. The triangle inequality, square-root estimates and supremum finish the proof. Neither fidelity monotonicity nor a supplied scalar probability inequality is assumed.

## Integration API

Import `Extensions.BellFidelity`. The principal endpoint is

```lean
Extensions.BellFidelity.squaredFidelity_le_twice_test_error
  rho sigma E hrho hsigma htrho htsigma hE hE1
```

with assumptions `0<=rho`, `0<=sigma`, `Third.rt rho=1`, `Third.rt sigma=1`, `0<=E`, and `E<=1`. The target is `rho`; the attempted output is `sigma`. Thus the count test supplied by `BellConverseEndpoints` has the correct orientation: output acceptance plus target rejection.

The sharper endpoint is `Extensions.BellFidelity.squaredFidelity_binary_test`. No projectivity, full rank, positive lower eigenvalue, nonempty support, or fixed ancilla dimension is required. The lemma also applies to subnormalized positive matrices, with the first displayed bound; the second bound requires trace one as stated.

## Exact formal scope and limits

This module closes the fidelity passage from an actual binary distinguishing test to squared Uhlmann fidelity using the purification definition itself. It does not merely define a classical overlap and label it quantum fidelity. The alternate closed formula `Tr(sqrt(sqrt(rho)*sigma*sqrt(rho)))^2` and the general channel-monotonicity theorem are not proved here and are unnecessary for this endpoint. The manuscript should specify its squared-fidelity convention and the formal purification definition.

The Bell count projection, binomial tail, arbitrary-channel Fourier budget and asymptotic rate arguments are separate modules. This file alone does not establish exponential decay or the explicit potential-theory curve.

## Verification actually performed

The source strictly compiled against the pinned Lean `4.33.1` and Mathlib imports using `-DautoImplicit=false -DwarningAsError=true`. The accompanying `bell-fidelity-audit.lean` was separately compiled; its output is in `bell-fidelity-audit.txt`. It checks the principal theorem types and audits all 13 public theorems. Every listed theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

These are local module and compiled-import checks. The root owns the combined source rebuild, registration, fresh imported-environment replay and final manuscript comparison. A separate agent was given the frozen source hash for semantic review. No combined-root verification or independent human review is claimed in this handoff.

## Public theorem registry

All names below have prefix `Extensions.BellFidelity.`:

1. `purificationOverlap_nonneg`
2. `purificationOverlap_le`
3. `purificationOverlap_mem`
4. `purificationValues_nonempty`
5. `purificationValues_bddAbove`
6. `purificationOverlap_le_squaredFidelity`
7. `squaredFidelity_nonneg`
8. `squaredFidelity_le_trace_product`
9. `squaredFidelity_le_one`
10. `effect_probability`
11. `purification_binary_test`
12. `squaredFidelity_binary_test`
13. `squaredFidelity_le_twice_test_error`

Two implementation lemmas are private: `reindex_amplitude_product` and `amplitude_sandwich_trace`. Definitions are `purificationOverlap`, `purificationValues`, and `squaredFidelity`.
