# Finite Bell formation: norm and operational completion

## Brief

The exact finite Bell formation minimum is now represented and checked in Lean for every positive copy number, every probability law on Boolean signs, and every positive integer resource dimension. The objective uses the actual trace of the matrix absolute value, including all probability outside the Bell-sign support. The theorem quantifies over arbitrary complex-linear completely positive, trace-preserving maps whose conjugates by input and output partial transposes are completely positive on every finite ancillary space. Both the Fourier-program minimum and the quantum minimum are attained and equal. The zero-error specialization agrees with the Fourier-budget criterion and is a known-result consistency check, not a novelty claim. Strict compilation, an exhaustive axiom audit of the two owned modules, and focused kernel replay passed. The root coordinator must run the combined release gates. The asymptotic formation curve, filtering, potential theory and strong-converse limits remain separate written obligations. Willy Nilsson directs the research; ChatGPT/Astra performed this formalization in collaboration with the Walsh and channel workstreams.

## Frozen sources

| Source | SHA-256 |
| --- | --- |
| [BellTraceNorm.lean](../../Extensions/BellTraceNorm.lean) | `1b685a20b6045e1783095d233dfe5788286da67bc57b88624b930d4486efdbc9` |
| [BellFormationOptimum.lean](../../Extensions/BellFormationOptimum.lean) | `0e4f366651907ccdedd38d5879c255b7255bb144dc953ed393aac8dd84babfd1` |

These are source hashes of the checked working files, not a claim that the uncommitted source already belongs to a publication commit. The branch was based on `aa8d588`; the observed reservation commit at handoff is `8d5f80ba0a41dad7210025764b77349a00d7f411`. The root coordinator owns subsequent integration, registration and publication.

## Principal endpoint and exact meaning

`Extensions.BellFormationOptimum.operational_finite_optimum` takes:

- An integer `n` with `0 < n`.
- An integer Schmidt rank `M` with `1 ≤ M`.
- Every real law `p : (Fin n → Bool) → ℝ` satisfying pointwise nonnegativity and total mass one.

It produces a real subprobability `q` and an actual complex-linear map from matrices on `Fin M × Fin M` to matrices on the two Boolean word registers. The map is completely positive, trace preserving on every complex input matrix, and completely positive after conjugation by the actual input and output partial transposes. The theorem proves

\[
 T\!\left(\sum_s p_s |\Phi_s\rangle\langle\Phi_s|,
          F(|\Phi_M\rangle\langle\Phi_M|)\right)
 =\frac{\sum_s |p_s-q_s|+1-\sum_s q_s}{2}.
\]

The law `q` satisfies nonnegativity, mass at most one, and the literal unnormalized Boolean Walsh budget at most `M`. The displayed value is no larger than the objective of any other feasible law and no larger than the actual trace distance of any other completely PPT-preserving CPTP map. Thus the statement includes both attained minima; it is stronger than an equality of unattained infima.

The companion `operational_finite_error_iff` proves exact feasibility equivalence for every real error threshold. `operational_zero_error_iff` proves that an operational map achieves zero actual trace distance exactly when the target's Fourier budget is at most `M`. The latter is a benchmark against the known exact-cost setting; it does not establish a new priority claim.

The restriction `n ≥ 1` is the manuscript's restriction. In the zero-copy, one-dimensional output space there is no orthogonal complement in which to place missing mass. Exact per-law completion for an arbitrary subprobability would be false there. Resource dimension `M = 1`, by contrast, is covered through the existing constant-channel endpoint.

## What connects the matrices to the scalar program

The following dependencies are actual proved interfaces, not caller-supplied physical assumptions.

| Interface | Compiled content |
| --- | --- |
| Actual norm | `BellTraceNorm.traceNorm_eq_sqrt` identifies the definition with `Tr sqrt(Aᴴ*A)`; `traceNorm_eq_sum_abs_eigenvalues` proves its Hermitian spectral interpretation. `traceNorm_eq_zero_iff` and `traceDistance_eq_zero_iff` prove definiteness. |
| General measurement lower bound | `measurement_l1_le` and `submeasurement_l1_le` establish finite POVM contraction, retaining the complement outcome. `traceDistance_measurement_lower` gives the full finite objective for an orthogonal projector mixture and an arbitrary density matrix. |
| Exact completion error | `abs_weighted_sub_orthogonal` identifies the actual positive matrix absolute value. `traceNorm_weighted_sub_orthogonal` and `traceDistance_completion` compute the exact error with positive orthogonal filler. |
| Arbitrary-channel necessity | `BellChannelNegativity.arbitrary_channel_decomposition` derives a positive-minus-positive decomposition of the partially transposed output with total trace `M`. `BellSwapWitness.fourier_budget_of_channel` derives the observed Fourier budget. `channel_born_feasible` assembles the actual Born law, subnormalization and budget. |
| Literal Boolean target | `BellWalsh` proves character orthogonality, Bell-projector normalization and products, the equal-word projector sum, Born probabilities and the Fourier/coefficient identities. No orthogonality or uniform-row hypothesis survives in the final endpoint. |
| Physical sufficiency | `BellWalshChannel.formation_channel` derives the existing matrix completion and produces a CP/TP/PPT channel with the prescribed law and positive orthogonal added mass. `feasible_error_achievable` proves its actual trace distance equals the finite objective. |
| Full operation class | `BellChannelRepresentation.operational_iff_represented` proves both directions between positive-Choi representations and arbitrary maps satisfying complete positivity, trace preservation and complete positivity after partial-transpose conjugation. The final theorem quantifies over the arbitrary maps. |
| Attainment | `BellProgramCompactness.exists_minimizer` proves compactness and nonemptiness of the exact finite feasible set and continuity of its objective. |

The norm layer also proves `positive_trace_preserving_contracts` on every Hermitian input and `channel_traceDistance_contracts` for the actual channel action. Its assumptions are positivity and trace preservation; it does not assume the desired trace-norm inequality.

## Verification actually performed

The inherited pins are Lean `4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Both owned modules compiled with `-DautoImplicit=false -DwarningAsError=true`, and their compiled objects were written for dependent modules.

An exhaustive environment audit of the two owned modules found **66 declarations**, including **62 theorem constants** after generated and private constants are counted. The human-authored exported theorem count is **29**: 19 in `BellTraceNorm` and 10 in `BellFormationOptimum`. These categories must not be added together or described as percentages of mathematical completeness. All 66 declarations were checked for local axioms and transitive axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occur.

A focused kernel replay of the two compiled modules passed:

```bash
lake env leanchecker -v Extensions.BellTraceNorm Extensions.BellFormationOptimum
```

This focused replay retained the imported environment. It was **not** a fresh replay of the entire combined import closure. The root coordinator owns the combined strict build, complete registry audit and fresh replay before changing release status.

The exact local audit rows, theorem types, axiom lists and focused replay log were supplied to the root coordinator in `work/quantum_completion_checks/`, including `bell_norm_operational_registry.json` and `bell_norm_operational_verification.json`. The final release should reference its integrated evidence and exact publication commit.

## Registry guidance and remaining scope

The main finite claim should cite `operational_finite_optimum`, with `operational_finite_error_iff` as its equivalent threshold formulation. The zero-error benchmark should be separately labelled as a known-case validation. The generic norm and channel lemmas are supporting components; every one of the 29 exported declarations still needs registration under the repository conventions.

The exact finite optimal-error equality is closed by this endpoint. Exchangeable-law permutation/count reduction is owned separately by `BellSymmetry`; this handoff does not pre-certify its final statement. The asymptotic Fourier variational formula, mean-to-product filtering, potential-theoretic extremal analysis, limiting formation curve, half-pair asymptotic identity and strong converse are not proved by these modules. Their existing written status must not be upgraded through the finite result alone.
