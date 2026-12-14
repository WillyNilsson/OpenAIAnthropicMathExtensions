# Finite PPT distillation: Rains operational equivalence

## Brief

The known finite Rains semidefinite test is now connected to arbitrary actual completely PPT-preserving CPTP maps in Lean. Input laboratories have independent finite dimensions `A` and `B`; no equality of those dimensions is assumed. For every density matrix and target rank `M ≥ 2`, a feasible test and an actual channel attain equal maxima of the squared Bell overlap. The converse pulls the Bell projector back through the channel's proved Heisenberg dual. The constructive direction tests the effect and prepares the Bell projector or its normalized orthogonal complement; the signed partial-transpose bounds prove positivity of its actual transposed Choi matrix. Rank one is handled separately by constant preparation and the identity test. Strict compilation, standard-only axioms and focused kernel replay passed for the two owned modules. The root coordinator owns combined release verification. This formalizes an established finite foundation; it does not prove the manuscript's proposed analytic envelope, inverse approximation, probability boost, asymptotic exponents or computability. Willy Nilsson directs the research; ChatGPT/Astra performed this work with the dual-map and compactness workstreams.

## Frozen sources

| Source | SHA-256 |
| --- | --- |
| [PPTDistillationChannel.lean](../../Extensions/PPTDistillationChannel.lean) | `159b7bfd246b8b82b65492cda092f46eee0ee227e2da7c5684eb27ad6f1882c8` |
| [PPTDistillationFinite.lean](../../Extensions/PPTDistillationFinite.lean) | `cc1e37f732f4f693e98accf2dd68a1039f949d5428b5035695a2fa965d1b26c8` |

The checked files are working-source bytes on the isolated completion branch. The observed reservation head is `8d5f80ba0a41dad7210025764b77349a00d7f411`; the root coordinator must attach the final source commit and combined verification evidence. The earlier frozen Bell norm and formation sources were hash-checked unchanged after this task.

## Exact main statement

`Extensions.PPTDistillationFinite.rains_finite_optimum` takes arbitrary finite types `A` and `B`, every integer `M ≥ 2`, and every positive semidefinite complex matrix `rho` on `A × B` with ordinary trace one. It produces an actual effect `T` satisfying

\[
0\preceq T\preceq I,\qquad
-M^{-1}I\preceq T^\Gamma\preceq M^{-1}I,
\]

and a complex-linear map from matrices on `A × B` to matrices on `Fin M × Fin M`. The map is completely positive on every finite ancillary space, trace preserving on every complex input matrix, and completely positive after actual input/output partial-transpose conjugation. Its squared target overlap equals

\[
\operatorname{Tr}\bigl(\Phi_M F(\rho)\bigr)
=\operatorname{Tr}(T\rho)\in[0,1].
\]

The theorem compares that common value with every feasible test and every map in the full operational class. Both maxima are attained; neither maximum is replaced by an unspecified supremum. The trace is unnormalized. Real parts in the formal `Third.rt` notation represent the real value of these Hermitian positive pairings.

This is the established finite criterion credited to Rains in [the manuscript's finite upper-bound section](../../notes/ppt-distillation.tex). The contribution here is a checked finite operational interface and its reusable matrix/channel infrastructure, not a new Rains theorem or a proof of the paper's proposed asymptotic characterization.

## Physical and algebraic connections

The channel has the explicit Choi matrix

\[
J_T=T^{\mathsf T}\otimes\Phi_M+
    (I-T^{\mathsf T})\otimes\frac{I-\Phi_M}{M^2-1}.
\]

The ordinary transpose on the input effect is essential: the proved Choi-action convention then gives `Tr(T rho)` as the acceptance weight. Positivity, trace preservation and the Bell-overlap identity are derived from this matrix. Partial-transpose conjugation is defined on four independent local index types; its equality with the partial transpose of the actual Choi matrix is proved by entrywise reindexing.

For `Q=(T^Γ)ᵀ`, the partially transposed Choi matrix is the sum of the two positive swap sectors

\[
\frac{I+M Q}{2M(M+1)}\otimes(I+\mathsf F)
+\frac{I-M Q}{2M(M-1)}\otimes(I-\mathsf F).
\]

The signed test constraints prove positivity of both input factors. Complete positivity of the actual map at every finite ancillary dimension follows from the existing Choi square-root Kraus theorem, not an assumed positive-Choi criterion.

For the converse, [PPTChannelDual.lean](../../Extensions/PPTChannelDual.lean) defines the actual dual from matrix units and proves the full complex trace pairing. Positivity follows from the Choi square-root Kraus expansion; trace preservation implies unitality. The proved partial-transpose dual identity turns the bounds on `Phi_M^Γ = swap/M` into the signed test bounds. Thus no test-feasibility or fidelity inequality is assumed for an arbitrary operational channel.

[PPTTestCompactness.lean](../../Extensions/PPTTestCompactness.lean) proves that the literal feasible matrix set is closed and operator-norm bounded, hence compact in finite dimension. The trace objective is continuous, and the zero test is feasible for every nonnegative parameter. Its `exists_maximizer` theorem supplies the maximizing effect used by the principal endpoint.

## Endpoint distinction

`rank_one_optimum` proves that at `M = 1`, the identity test and an actual constant-preparation channel attain fidelity one for every density input. It also bounds every admissible test and channel by one. This construction never divides by `M²-1`.

The all-values equivalence `operational_fidelity_iff` deliberately requires a nontrivial target index type, hence `M ≥ 2`. It must not be weakened to `M ≥ 1`: at rank one, the zero test has objective zero, whereas every normalized output in the one-dimensional target space has Bell overlap one. The maxima still agree, as the separate endpoint proves.

## Exported theorem inventory

There are **19 authored public theorems** in these two modules. The complete compiled statements and axiom lists were supplied in `work/quantum_completion_checks/ppt_distillation_registry.json` for root registration.

### `Extensions.PPTDistillationChannel` — 13 theorems

```text
pptChoi_action
transposeConjugate_fromChoi
orthogonalState_nonneg
orthogonalState_trace
bell_mul_orthogonalState
testChoi_nonneg
testChoi_normalized
testMap_action
testMap_overlap
testChoi_ppt
channel_of_test
constantMap_action
constant_channel
```

### `Extensions.PPTDistillationFinite` — 6 theorems

```text
bell_partialTranspose_bounds
test_of_channel
operational_fidelity_iff
objective_mem_unitInterval
rains_finite_optimum
rank_one_optimum
```

The main finite claim should cite `rains_finite_optimum`, with `rank_one_optimum` documenting the endpoint. `operational_fidelity_iff` gives the stronger equality of all attainable values for nontrivial targets. The other theorems are supporting interfaces; their counts must not be treated as percentages of the full manuscript.

## Verification actually performed

The inherited pins remain Lean `4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Both owned files compiled with `-DautoImplicit=false -DwarningAsError=true` and produced their compiled objects.

The exhaustive owned-module environment audit checked **46 declarations**, including **38 theorem constants** after generated and private constants are counted, and found **19 authored public theorems**. Every declaration's transitive axiom dependencies were checked. Only `propext`, `Classical.choice` and `Quot.sound` occur; no local axiom or proof placeholder was introduced.

The focused kernel replay passed:

```bash
lake env leanchecker -v Extensions.PPTDistillationChannel Extensions.PPTDistillationFinite
```

This replay checks the new declarations against their retained imported environment. It is not a fresh replay of the whole combined import closure. Local records are `ppt_distillation_audit.log`, `ppt_distillation_kernel.log`, `ppt_distillation_registry.json` and `ppt_distillation_verification.json` in `work/quantum_completion_checks/`. Combined strict build, complete registry audit, fresh replay and publication status are owned by the root coordinator.

A separate read-only AI semantic review of this chain found no mismatch in the local dimensions, transpose conventions, operation class, target normalization or overlap objective. It confirmed the necessity of the rank-one/all-values distinction above. This is AI review, not independent human expert review.

## Remaining manuscript scope

The finite operational Rains foundation is closed by these modules. No theorem here asserts the completeness of the matrix envelope, holomorphic inverse approximation, Gaussian coefficient positivity, the smoothing/localization probability boost, fidelity-exponent limits, a stopping algorithm or computability of general asymptotic PPT distillation. Their written or partial status must remain explicit when integrating this finite result.
