# Semantic review: complete finite Bell formation chain

## Finding and evidence category

No channel-class narrowing, vacuous premise, trace normalization error, missing output-support term, or resource-dimension-one defect was found in the reviewed finite theorem. The current formal statements express the actual finite Bell formation problem for `n ≥ 1`, resource dimension `M ≥ 1`, and arbitrary normalized nonnegative real Bell-sign laws. The central result quantifies over all complex-linear completely positive, trace-preserving maps whose conjugates by input/output partial transpose are completely positive on every finite ancillary space.

This is a read-only mathematical/semantic AI review, separate from the root-owned combined build and fresh kernel replay. The reviewer authored the Walsh and symmetry modules and the earlier completion/channel modules, so this is not an independent review of those authored portions. The reviewer did not author the new trace norm, operational representation, universal converse or optimum assembly. This report is not independent human expert review and does not upgrade the asymptotic analytic theorem.

## 1. Operational class and Choi correspondence

`BellChannelRepresentation.CompletelyPositive` is defined by the actual identity amplification: each ancillary matrix block is sent through the linear map. It quantifies over every finite ancillary type. `choi F` uses the ordinary matrix units `E_ij`, and `fromChoi_choi` proves reconstruction on every complex matrix by the matrix-unit expansion.

Necessity of Choi positivity follows by applying complete positivity to the actual unnormalized maximally entangled vector projector `omega`. The proof explicitly identifies its blocks with `E_ij`. Trace preservation on all matrices gives output partial trace equal to the identity. Conversely, the earlier Choi core derives complete positivity through a square-root Kraus factorization, not by inserting CP as an assumption.

`choi_transposeConjugate` identifies the doubly partially transposed Choi matrix with the Choi matrix of `Γ_out ∘ F ∘ Γ_in`. Therefore `operational_iff_represented` establishes both directions of the channel-model correspondence. The final `operational_finite_optimum` quantifier is over arbitrary linear maps `F` and `G`; it is not restricted to measure-and-prepare maps or maps real in the computational basis. Measure-and-prepare appears only in one sufficient construction.

The square local dimensions in this theorem match the resource `Phi_M` and target Bell-sign register of size `D×D`, `D=2^n`. They are the dimensions of this formation problem, not an asserted general theorem about unequal local input or output spaces.

## 2. State and norm normalization

`BellChannelInput.bell` is `M⁻¹` times the outer product of the unnormalized equal-index vector. Its positivity, unit trace, projector identity and partial transpose `swap/M` are proved. The main operational theorem explicitly requires `M ≥ 1`, so no empty-input normalization or inverse-zero convention is used.

The target projectors are `D⁻¹ |v_s><v_s|`, where the entries of `v_s` are the literal Boolean characters on equal words. Positivity, trace one, orthogonal products and completeness on the equal-word subspace are proved from Boolean orthogonality. Consequently a nonnegative law of mass one gives the actual normalized target density matrix, and its Bell measurement returns the supplied law.

`BellTraceNorm.traceNorm A` is `Re Tr(CFC.abs A)`. `traceNorm_eq_sqrt` unfolds this to `Re Tr sqrt(Aᴴ A)`, and `traceNorm_eq_sum_abs_eigenvalues` proves the usual spectral formula on Hermitian matrices. It is not a renamed scalar finite-program objective. `traceDistance` divides this norm by two. The zero-distance theorem proves equality of the actual matrices, so zero error is not merely equality of observed probabilities.

## 3. Universal converse and complex outputs

`arbitrary_channel_decomposition` constructs positive matrices `P,N` by applying the partially transposed channel to `(I+swap)/(2M)` and `(I-swap)/(2M)`. Their difference is the actual partially transposed output and their total trace is exactly `M`. The decomposition is derived from the channel; it is not supplied as a desired norm bound.

The weighted-swap witness has real, swap-symmetric coefficients of absolute value at most one, and its matrix bounds `-I ≤ W ≤ I` are proved. Its trace pairing with the actual partial transpose is the explicit real part of the equal-word coherences. `transform_born` is valid for arbitrary complex matrices. The sign witness therefore recovers precisely the real Fourier budget of the physical Bell measurement law. This allows arbitrary complex outputs and makes no support assumption.

`born_nonneg`, `sum_born_le`, and the normalized-output theorem yield nonnegative subnormalized laws. The objective lower bound measures all Bell projectors **and the actual positive complement effect**. Its final term is `1 - sum q`; omitted probability outside the Bell-sign subspace is retained. The final lower bound therefore applies to the complete channel output, including off-support population and coherences.

## 4. Sufficiency and exact error

For a feasible law `q`, the Walsh construction proves coefficient-matrix positivity, symmetry, constant diagonal, uniform absolute rows and the exact Fourier-budget equality. The caller supplies only nonnegativity, mass at most one and the resource budget. The completion construction uses the full physical two-register space.

The formal completion certificate contains both equal-word entries and the stronger off-diagonal shape. `BellWalshChannel.projector_mul_added_zero` uses those fields to prove that the positive difference `Y - mixture q` is annihilated by every Bell projector. Equal-word compression alone would not have justified this step; the required stronger shape is present and used.

The literal absolute-value identity for a signed orthogonal projector mixture plus positive orthogonal filler gives exactly

```text
Tr |mixture p - Y| / 2 = (sum_s |p_s-q_s| + 1 - sum_s q_s) / 2.
```

Thus the final upper bound is actual trace-distance equality. It is not just agreement of the Bell measurement probabilities.

## 5. Boundaries, nonvacuity and zero error

- **Resource dimension one:** `completion_one_ppt` derives equality of the positive cover and the normalized state from order and trace saturation. It then derives positivity of the state's partial transpose. The channel is constant preparation of that PPT state. The singular formula involving `M²-1` is confined to the `M>1` branch. The final theorem includes `M=1`.
- **Zero copies:** the per-law completion theorem requires `n>0`. In one-dimensional physical output space a subnormalized scalar law cannot be completed off support while preserving its Bell mass. The formal theorem does not claim that false per-law endpoint. Scalar Fourier and count identities still include `n=0`.
- **Zero error:** `operational_zero_error_iff` proves exact preparation iff the target Fourier budget is at most `M`. Its necessity uses definiteness of the actual trace norm, followed by the physical Born-law identity. Its sufficiency uses the same completion theorem at `q=p` and the proved error identity.
- **Consistency at M=1:** for a normalized law, the zero Fourier coefficient already equals one. Budget at most one therefore forces every nonzero Fourier coefficient to vanish; inversion gives the uniform law. Its Bell mixture is the separable equal-word diagonal state. This is the expected endpoint; this explanatory argument is not separately advertised as an additional compiled uniform-law corollary.
- **Feasible and operational sets are nonempty:** the zero law satisfies the classical constraints for nonnegative budgets. For `n>0,M≥1`, its explicit completion gives an allowed channel. Hence the final minima are not vacuous universal statements over empty feasible or channel sets.

## 6. Attainment and count reduction

`BellProgramCompactness.exists_minimizer` proves compactness of the literal finite feasible set and continuity of the exact error, then obtains a minimizing law. The physical construction attains the same error. The converse lower-bounds every allowed channel, yielding simultaneous attained quantum and classical minima.

`BellSymmetry.exists_count_minimizer` is a further exact finite reduction. Coordinate averaging preserves feasibility and cannot increase error for an exchangeable target. Equal-weight words lie in a common coordinate-permutation orbit, shell cardinalities are `choose(n,k)`, and the shell transform is evaluated by its generating polynomial. The plus-count wrapper gives exactly `[z^r](1+z)^j(1-z)^(n-j)` and the manuscript's binomial sum. The reconstruction theorem proves feasibility in both directions. The count objective retains lost mass and, for normalized targets, equals one minus the total overlap.

## Remaining claims outside this finite semantic finding

The asymptotic cost curve, harmonic/obstacle calculations, positive-polynomial approximation and finite-block-to-asymptotic conversion remain separate mathematical/formal obligations. Likewise this review does not certify general distillation or formation rate computability, entropy/privacy claims, literature novelty, or external publication readiness.

## Reviewed source snapshots

The root may legitimately add later independent corollaries; those additions are outside these exact snapshots unless rereviewed.

| Source | SHA-256 |
| --- | --- |
| `Extensions/BellChannelInput.lean` | `ba197b6889a460ca107dc0502448cbeece72cf85ebcbe01ca0b5560215e7dab6` |
| `Extensions/BellChannelCore.lean` | `8201d4a15655c4925986639f11cc38d762a73a0a7691e472a4cd369d6dde7107` |
| `Extensions/BellPPTChannel.lean` | `176b4b906ebfb51e055bf788681a9219b7d652991f95f9ab93c53216506eecff` |
| `Extensions/BellCoefficient.lean` | `4a71cb9d144e2136762066b913cc9e97447c341bf801b7c95bcc5c187bd6baa2` |
| `Extensions/BellCompletion.lean` | `ad32f48c1b9865851295ffe859cb1d19fef8618b95a79a11bfaf82945ed4cef4` |
| `Extensions/BellDilution.lean` | `8c481c45fcc040f62bd672c4eaddd6a8ac63d3eb0404980146f3cac32cbeefe4` |
| `Extensions/BellChannelRepresentation.lean` | `b2d41b4d5c0e6786fe67b88e1a3cae53a0520d304e780f4b45b7a3dd39e42c76` |
| `Extensions/BellChannelNegativity.lean` | `0587c92e93583f601f6ec85ae6aa37738aac477bff66bec8f4f2a7c6b57b6dee` |
| `Extensions/BellSwapWitness.lean` | `6481d5c2a8f89a6a1c7d035838bc8dc68911ba2fcd9d41dadd846ae8631301b6` |
| `Extensions/BellTraceNorm.lean` | `1b685a20b6045e1783095d233dfe5788286da67bc57b88624b930d4486efdbc9` |
| `Extensions/BellWalsh.lean` | `2ad7708c370f6186d1bd51bfc0fe17960d2a27b042ce40842827cb3f181aace2` |
| `Extensions/BellWalshChannel.lean` | `c1fc76f5ca339d6720de8c160d2fa5a2933407af0821e2bfcd10e171cccbaf14` |
| `Extensions/BellProgramCompactness.lean` | `0fe3cd5ea92bf4a0acdb15fff43d8c4626bd3cf15110e404636e64e51cc2e726` |
| `Extensions/BellFormationOptimum.lean` | `0e4f366651907ccdedd38d5879c255b7255bb144dc953ed393aac8dd84babfd1` |
| `Extensions/BellSymmetry.lean` | `f8fe141ba770ba4bf2d2db694416f2a00ee71b587213203e894b788f93da19ff` |
