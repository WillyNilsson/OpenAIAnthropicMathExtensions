# Independent semantic review of the Bell completion and channel bridge

**Date:** 14 December 2026. **Finding:** no mathematical or physical-model mismatch found in the finite completion and channel-sufficiency statements reviewed.

This review covers the six frozen source modules `BellCompletion`, `BellDilution`, `BellCoefficient`, `BellChannelCore`, `BellChannelInput`, and `BellPPTChannel`. It is a read-only semantic audit of their definitions, theorem hypotheses, and dependency chain. It does not replace the author's compilation/axiom audit or the combined repository kernel gate. No source was edited and no Lean command was rerun by this reviewer. The accompanying `bell_channel_review_hashes.json` records the inspected pre-port sources.

## What the final theorem actually guarantees

`BellPPTChannel.formation_channel` assumes a real coefficient matrix C on a finite output index set I with at least two elements. Its complex embedding is positive semidefinite; C is symmetric, has a common nonnegative diagonal entry a, and has uniform absolute row sums. It assumes subnormalized supported mass `card(I) * a ≤ 1` and entrywise budget `Σᵢⱼ |Cᵢⱼ| ≤ card(K)`. The resource index set K is nonempty, so every positive integer resource Schmidt dimension is allowed.

Under exactly those hypotheses, it constructs a finite complex-linear quantum channel from K×K to I×I. The channel sends the normalized maximally entangled resource to a positive trace-one output with equal-word entries C. Its additional mass is positive and diagonal outside the equal-word subspace. The ordinary channel and its partial-transpose conjugate are completely positive, and the original channel preserves trace on every input matrix.

The theorem therefore establishes actual physical channel sufficiency for this coefficient-matrix class. It does not assume the quantum channel properties it is intended to establish.

## Checks of the substantive interfaces

| Interface | Semantic finding |
|---|---|
| Finite output matrices | `core C`, `offAbs C`, the completed state, and the cover act on the literal bipartite word space I×I. Partial transpose is `Third.pt`, with explicit exchanged indices. |
| Coefficient bound | `BellCoefficient` derives the scalar Loewner bound from the absolute row sums using Gershgorin. The final theorem does not retain an unexplained spectral-domination hypothesis. |
| Completion | The high-budget construction normalizes the output with its explicit mixing weight and proves ordinary domination plus both partially transposed cover inequalities. The low-budget construction adds an unequal-word product projector and proves that the completed output is itself PPT. |
| Resource state | `BellChannelInput.bell` is the normalized rank-one maximally entangled projector. Positivity, trace one, idempotence, real transpose invariance, and the partial-transpose identity F/M are proved. |
| Ordinary complete positivity | `fromChoi` is proved equal to an explicit Kraus sum. `amplify` is the blockwise identity amplification on an arbitrary finite ancillary type; its factorization is the actual sum of `(I ⊗ K) ρ (I ⊗ K)*`. |
| Trace preservation | The output partial trace of the Choi matrix is the identity. The resulting trace equality is stated for every complex input matrix, rather than only normalized or real inputs. Positive output matrices with real trace one are explicitly shown to have complex trace one. |
| Complete PPT preservation | `pptChoi_action` proves that the map associated with the partially transposed Choi matrix is exactly `Γ_out ∘ Λ ∘ Γ_in`. Its Choi positivity is established from the two swap-sector inequalities, and its positivity under every finite ancillary amplification follows from the same proved Kraus construction. |

The Choi index convention is internally consistent. Its action sums `J_(i,a),(j,b) ρ_ij`; a tensor Choi term A⊗B acts as `Tr(Aᵀρ) B`. The resource projector is proved transpose invariant, so the prepare-on-acceptance channel has the intended measurement effect without a missing transpose or dimension factor.

The two positive sector conditions are exactly

\[
(M-1)\tau^\Gamma+Y^\Gamma\succeq0,
\qquad
(M+1)\tau^\Gamma-Y^\Gamma\succeq0.
\]

Their coefficients match the symmetric and antisymmetric sectors of the resource swap. Thus the channel belongs to the completely PPT-preserving CPTP operation class. This is not a claim that the channel is LOCC; the construction does not require that stronger property.

## Two points strengthened during this review

The final source resolves both issues raised in the initial pass.

First, `channel_of_completion` now includes resource dimension M=1. `completion_one_ppt` proves that trace saturation forces the positive cover to equal the output state, hence that the output is PPT. `constantChannel` then uses Choi matrix I⊗Y. The singular factor `1/(M²−1)` is never used at this endpoint.

Second, `CompletionCertificate` now retains `added_nonneg` and `off_diagonal`, and `formation_channel` returns them. Combined with `equal_entries`, they state that the added mass is positive, diagonal, and zero on equal words. This preserves the output's block structure through the abstraction. Equality of the equal-word compression alone would not have excluded cross terms, and would not by itself have justified an exact trace-distance identity. The strengthened final statement avoids that loss of information.

## Boundaries that must remain explicit

The inspected modules do not instantiate C from an arbitrary feasible Bell-sign/Fourier law. In particular, the passage from nonnegative law variables to the real positive coefficient matrix, its uniform absolute row sums, and its Fourier or Krawtchouk budget remains a separate formal interface.

They also do not prove the exact trace-distance objective, the necessity/converse reduction, or equality between the finite channel optimum and the finite linear program. The new off-support properties are useful inputs to a future trace-distance proof, but they are not that proof. The full finite optimal-error equality remains a central formalization obligation.

No analytic asymptotic cost formula, strong converse, mean-to-product filtering limit, or regularized operational rate is established by these modules. Their finite completion and completely PPT-preserving channel-sufficiency result is substantial and precisely delimited.

## Inspected source hashes

The following hashes identify the frozen scratch sources before the repository namespace/import port. A later port must pass its own combined verification gates.

| Source | SHA-256 |
|---|---|
| `BellCompletion.lean` | `d770837ab5d369b95069905f2ee1b65888af81da3c59a3fef8708123e72123b1` |
| `BellDilution.lean` | `417f8095d084a6ca7c882342c89b9d9650e8a1243187aec5e6434b478c9e3808` |
| `BellCoefficient.lean` | `ab92cfaa08616cb756dd17f9184367e09ec15836349f7003be0d911066c59b98` |
| `BellChannelCore.lean` | `04d808592ad252836d58e12a9668b16b59ce1a4896476cd3fd30413bda700209` |
| `BellChannelInput.lean` | `9b9b3925a484544fc6fe37f79444a49b826e0ce77a063e1f7c0ee07071ac5241` |
| `BellPPTChannel.lean` | `430d1e3ff3cfc822375a4faa0d260a5bcd1339fefbbe0be32fa93bb746cba2f2` |
