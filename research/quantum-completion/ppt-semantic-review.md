# Complementary semantic review: finite PPT distillation

**Date:** 14 December 2026. **Reviewer:** ChatGPT/Codex under Willy Nilsson's direction. This is a read-only AI review of the statement meanings and their mathematical interfaces. I did not author the reviewed Lean modules. It is not independent human review, a new compilation certificate, or an end-to-end verification of the asymptotic manuscript. The root owns the strict compile, axiom audit and kernel-replay evidence.

## Finding

No material semantic defect was found in the finite operational chain. The new theorem covers arbitrary independently chosen finite input laboratory dimensions, all complex-linear completely PPT-preserving trace-preserving channels to the normalized rank-`M` Bell target, and the actual squared target overlap. It proves attained equality of the quantum optimum and the finite semidefinite test optimum for `M>=2`; a separate theorem proves the correct equality-of-maxima endpoint at `M=1`.

The finite result is a formalization of the known Rains program, not a new analytic theorem. See E. M. Rains, *A semidefinite program for distillable entanglement*, IEEE Transactions on Information Theory 47 (2001), 2921–2933, [DOI](https://doi.org/10.1109/18.959270), [author archive](https://authors.library.caltech.edu/records/xc2ea-aag61). The manuscript's positive inverse, probability boost, fidelity exponent and computability results remain separate written claims.

## 1. Dimensions and the actual operational class

`PPTDistillationChannel.transposeConjugate` is defined on a map from `Mat (A × B)` to `Mat (C × D)`, with no equation between the four local spaces. The physical partial transpose is the coordinate permutation from `Third.pt`, acting on the first factor. The square-space version previously used for Bell formation is not silently reused for the general distillation input.

`BellChannelRepresentation.CompletelyPositive` applies the actual map to every matrix block and requires positivity after identity amplification on every finite ancillary space. The finite optimum quantifies over arbitrary complex-linear maps with this property, trace preservation on every complex input matrix, and the same complete-positivity property for the actual transpose conjugate. No supplied Choi matrix, measurement representation, real-entry restriction, or desired objective bound narrows the quantified converse.

The final target is `Fin M × Fin M`, as appropriate for the normalized maximally entangled target. The input dimensions are arbitrary and independent. The four-space transpose interface by itself should not be advertised as an optimum theorem for independently unequal target dimensions. Such embeddings are not part of the final compiled statement.

The source permits empty input index types in generic lemmas. In the operational optimum, positivity together with real trace one rules out the empty physical space. This is a harmless algebraic extension of intermediate lemmas, not a zero-dimensional physical-state claim.

## 2. Trace duality and the unrestricted converse

`PPTChannelDual.dual` is defined by matrix units. Its `trace_pairing` proves the full complex identity

\[
\operatorname{Tr}(F^*(E)\rho)=\operatorname{Tr}(E F(\rho))
\]

for every matrix. The explicit `dual_factor` identity is the usual sum of `K† E K` for a Choi square-root Kraus decomposition. Thus positivity of the actual dual is derived from complete positivity; it is not an extra premise replacing the channel condition. Trace preservation similarly yields `dual F I = I`.

`dual_partialTranspose` proves the correct input/output transpose-conjugation identity through this trace pairing. In `test_of_channel`, pulling the actual Bell projector back gives `0<=T<=I`. Applying the positive unital dual of the transpose-conjugated map to the signed swap bounds gives both inequalities `-I/M<=pt(T)<=I/M`. The same trace-pairing theorem identifies the test objective with the physical Bell overlap. This is a converse for every allowed channel.

## 3. Sufficiency, signs and normalization

The constructive map has the exact Choi matrix

\[
T^{\mathsf T}\otimes\Phi_M+
(I-T^{\mathsf T})\otimes\frac{I-\Phi_M}{M^2-1}.
\]

The transpose on `T` is essential for the source's Choi convention. `testMap_action` proves that its actual action uses `Tr(T rho)`, not `Tr(Tᵀ rho)`. The complement state is proved positive, of trace one and orthogonal to the target, so the resulting map is an ordinary trace-preserving completely positive map.

For `A=pt(T)ᵀ`, the partially transposed Choi matrix is the sum

\[
\frac{I+MA}{2M(M+1)}\otimes(I+F)
 +\frac{I-MA}{2M(M-1)}\otimes(I-F),
\]

where `F` is the output swap. Both terms are positive under the signed test bounds, with the correct denominators and signs. The complete-positivity conclusion follows from the actual Choi/Kraus amplification theorem. The construction is used only for sufficiency; the converse is not restricted to it.

`bell` is `M⁻¹` times the outer product of the unnormalized equal-index vector. Its trace-one, projector and `pt(bell)=swap/M` identities are proved. The objective `Third.rt (bell * F rho)` is consequently the pure-target squared overlap with no dimension factor. The manuscript explicitly chooses this convention. No equality to a separately defined root-fidelity library API is asserted.

## 4. Attainment and probability bounds

`PPTTestCompactness` uses the four literal matrix inequalities. Loewner bounds `0<=T<=I` supply a genuine operator-norm bound, and the coordinatewise partial transpose is continuous. The feasible set is closed and lies in a finite-dimensional compact ball. The objective is the continuous real part of a trace pairing. A zero test witnesses nonemptiness, so `exists_maximizer` produces an attained maximum.

`rains_finite_optimum` constructs a maximizing channel from this maximizing test, proves their objective equality and the probability bounds `[0,1]`, and bounds every feasible test and every allowed competing channel by that value. It is not merely an implication conditional on an assumed optimizing test.

The compactness lemma allows a nonnegative real parameter, including the inverse-zero convention at `M=0`. The physical optimum independently requires the integer condition `M>=2`; the rank-one theorem handles the other physical endpoint. The general topological parameter range must not be read as a physical rank-zero resource claim.

## 5. Rank one: preserve the distinction between values and maxima

The restriction `[Nontrivial K]` in `operational_fidelity_iff` is necessary. For a normalized input and `M=1`, the feasible test `T=0` has objective zero, while every trace-preserving channel to the one-dimensional target has overlap one. Equality of **all attainable values** would therefore be false at rank one.

`rank_one_optimum` correctly proves equality of the maxima instead: the identity test and constant preparation both attain one, and all test and channel values are at most one. It does not use `(M²-1)⁻¹`. The current formal statements preserve this necessary endpoint distinction. The separate `rains-semantic-review.md`, read after my direct source review, highlights the same distinction; this agreement is an internal AI cross-check, not an additional human review.

## Scope to preserve in manuscript and registry updates

The result can be described as the **attained finite Rains distillation theorem for arbitrary separate finite input laboratories and every positive integer Bell target rank**. If an all-attainable-values equivalence is named, add `M>=2`. Keep the explicitly squared Bell-overlap convention. Do not extend the formal claim to unequal target laboratories, tensor-power asymptotics, the matrix envelope, inverse approximation, probability boosting, practical stopping bounds, or a full computability theorem.

No Lean or manuscript correction is required by this review. A library theorem under a different generic definition of quantum fidelity or an explicit cross-convention transpose-relabeling lemma would be additional interfaces, not missing steps in the current stated finite theorem.

## Reviewed source snapshots

| Source | SHA-256 |
|---|---|
| `Extensions/PPTDistillationFinite.lean` | `cc1e37f732f4f693e98accf2dd68a1039f949d5428b5035695a2fa965d1b26c8` |
| `Extensions/PPTDistillationChannel.lean` | `159b7bfd246b8b82b65492cda092f46eee0ee227e2da7c5684eb27ad6f1882c8` |
| `Extensions/PPTChannelDual.lean` | `ffc9390b8d01244763982746364ec5378b5f13633643fcb013f4c3f8795a2822` |
| `Extensions/PPTTestCompactness.lean` | `32c85050da321d3d8755d16994f17eff0445e3242caaffdd2024918dc2b14cc0` |
| `Extensions/BellChannelRepresentation.lean` | `b2d41b4d5c0e6786fe67b88e1a3cae53a0520d304e780f4b45b7a3dd39e42c76` |
| `Extensions/BellChannelCore.lean` | `8201d4a15655c4925986639f11cc38d762a73a0a7691e472a4cd369d6dde7107` |
| `Extensions/BellChannelInput.lean` | `ba197b6889a460ca107dc0502448cbeece72cf85ebcbe01ca0b5560215e7dab6` |
| `Extensions/Third.lean` | `f58e07f1ab44de747570ee241bcba42314f52f39431108beb939d7a258af7bf7` |

The common Choi/Kraus and Bell-normalization interfaces were read directly, including the general Kronecker action identities in `BellPPTChannel.lean`. Later source changes require their own check.
