# Independent bounded review: completed PR20 repetition successor

## Assessment

The completed central packet is suitable for coordinated integration as a separately scoped formal result. I found no concrete mathematical or theorem-statement defect in the bounded review of its principal matrix, operational and limit interfaces. The final endpoints have the intended actual objects and no supplied multiplicativity, covariance-existence, de Finetti-selection or convergence premise. This is not an exhaustive independent review of every supporting proof or a claim that the entire repetition manuscript is now formalized.

Reviewed source: [`a48eff648186edf222e1e59e0f755e69595140fe`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/a48eff648186edf222e1e59e0f755e69595140fe), [PR20](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/20). Its mathematical-source parent is `19d94001873ab44b8525d5d090843b60299c9afa`. The newer commit adds the sealed evidence, complete handoff/claim lists and explicit type display; all 145 recorded proof/configuration input blobs and three verification-support files remain unchanged. Read the task and current handoff before the source review.

This successor is separate from the supervisor's frozen predecessor integration. Its scoped source layout and reused Observation modules require the separately coordinated collision handling and a new combined integration gate. A successful packet replay is not evidence for a later merged source tree.

## Actual mathematical meaning

All source paths below are under `research/repetition-formalization/Extensions/` at the exact reviewed commit. Full blob identifiers and hashes are in `review-evidence.json`.

| Manuscript claim | Actual formal endpoint and objects | Scope that must remain visible |
| --- | --- | --- |
| `tn:main`, positive-operator tensor multiplicativity | `RepetitionTensorTheorem.positiveLocalNorm_localTensor` and `complexLocalNorm_localTensor`, lines 359–381 | Arbitrary finite complex laboratories; two positive semidefinite global matrices; the two local dimension families may differ. Tensor factors are regrouped by laboratory. The global scores need not be separable. |
| Exact positive tensor powers | `RepetitionTensorTheorem.powerNorm_eq_pow`, lines 323–337; `positiveLocalNorm_copies` and `complexLocalNorm_copies`, lines 340–353 | Every natural power, or arbitrary finite copy index. Singular and zero operators are admitted; no inverse or strict positivity is assumed. |
| The norm actually optimized | `RepetitionPolar.positiveLocalScores`, `complexLocalScores`, `positiveLocalNorm`, `complexLocalNorm`, lines 363–395 | Literal local complex matrices with squared Hilbert–Schmidt norm one; positive local tests for the first definition, unrestricted complex tests and absolute trace for the second. They are suprema with zero inserted for empty optimization domains, not definitions that build in multiplicativity. |
| Actual separable-input support | `RepetitionOperational.productScores`, `support`, `productPureStates`, `separableStates`, lines 69–111 | Normalized complex product vectors across whole laboratory registers, and their real convex hull. With the register `Fin n → H l`, each laboratory may entangle its own copies. Across laboratories the state is separable. |
| All-copy conjugate-pair upper control | `RepetitionLaw.support_copies_le_pairValue`, lines 27–37; `separable_repetition_bound`, lines 65–72 | For positive complex `Y`, `h(Y^n) ≤ g(Y)^n`, and the same bound for each actual separable state's Born score. `pairValue` is `sqrt(h(Y ⊗ Yᵀ))`; positivity implies Hermiticity, so `Yᵀ` is the required entrywise conjugate. |
| Multiplicative control value | `RepetitionOperationalProduct.pairValue_localTensor` | Distinct positive scores and unequal local dimensions, with actual grouped tensor products. This does not assert multiplicativity of the one-copy support `h`. |
| General complex root limit | `RepetitionComplexRate.tendsto_supportRoot_regularized`, lines 129–139; `operational_control_chain`, lines 143–149 | Full root sequence converges to the supremum of positive-copy roots, and `h ≤ h∞ ≤ g ≤ sqrt(h(Y²))`. No score-reality hypothesis; no equality `h∞ = g` claimed in this generality. The zero case is handled separately. |
| Exact even-copy law and real-score rate | `RepetitionLaw.real_even_repetition`, lines 54–61; `RepetitionRate.regularizedSupport_eq_pairValue` | Positivity **and** `Y.transpose = Y`. This is reality of the score in the displayed product basis. All local input vectors remain complex. It gives `h(Y^(2n)) = h(Y²)^n`, not all odd finite values. |
| Physical binary test and concentration | `RepetitionMeasurement.binaryEffect`, `outcomeEffect`, `probability`, `probability_isProb`, `moment_identity`, `tailProbability`, lines 59–151; `RepetitionTail.tail_binary_relativeEntropy_closed`, lines 198–207 | Literal repeated effects `(M,I−M)`, their tensor-product outcomes, and the Born distribution. No independence premise or supplied scalar moment bound. The state is an actual grouped separable density matrix. |
| Tail endpoints | `RepetitionTail.support_repetition_half_rpow`, lines 165–172; `tail_eq_zero_of_support_zero`, lines 212–242 | Effect assumption `0 ≤ M ≤ I`; the KL expression uses natural logs and real division by two. Its nonzero-support regime is `0 < h(M) < t ≤ 1`. The zero-support theorem separately requires positive copy count and positive threshold. Zero copies are included in the other finite formulas. |

The explicit compiled type export contains all seventeen flagships and resolves hidden copy-index arguments. I compared their ordinary type and axiom fields to the original hashed audit rows: all match. In particular, the ordinary printer hides the different `Fin (2*n)` and `Fin 2` arguments in `real_even_repetition`; the source and explicit export retain them. The abbreviated ordinary display should not be reused alone as the publication statement.

### Uniformity and physicality checks

The actual `RepetitionDeFinetti.uniform_common_tensorPower_mixture` statement (lines 306–316) orders quantifiers as `∃ N, ∀ n ≥ N, ∀ input states, ∃ one common increasing subset, ∃ local density ensembles`. The threshold is chosen before the input length/states. It supplies finite mixtures of literal identical density powers and assumes no permutation symmetry. This addresses the central uniformity concern at the endpoint; this short review does not independently rederive its entire Ramsey/tomography proof.

The tensor theorem's final proof handles a zero score first, derives nonempty local dimensions from a nonzero score, supplies the finite Gram estimate, and discharges the conditional ordered-limit interface. The mixed theorem then invokes that proved identical-square result. I found no circular conclusion premise in those final interfaces.

The repeated-measurement definitions give a normalized probability law for every positive trace-one input. The concentration theorem additionally imposes the genuine separable-state condition. It does not require the measurement effect itself to be separable, nor does it extend to initially shared entanglement across laboratories or arbitrary interactive games.

## Evidence independently checked

- All **145 input Git blobs** recorded in the immutable source binding match the exact `a48eff…` tree. The three support-file blobs for verifier, seal and workflow also match. The original local checkout `HEAD` is the older inherited base; the separate source binding, not that base label alone, identifies the verified proof bytes.
- The stored successful verification receipt matches the seal hash; the seal matches the source-binding hash; the theorem register matches all recorded hashes. The current claim theorem rows equal that register exactly.
- Both compressed logs and their decompressed bytes match the archive manifest and original command-log hashes. The fresh-replay log hash matches its receipt.
- The actual audit log contains **141 imported local modules**, **1,788 public theorem records** and no unexpected axioms. The source audit checks every local declaration, including private/generated declarations, before filtering public rows; its recorded inspected count is **5,473**. The packet's **753** statements comprise 106 foundations and 647 additions; five reused Observation modules contribute 71 separately attributed records.
- Local completed stages were strict compilation **339.723 s**, recursive audit **11.644 s**, and full imported-closure fresh replay **823.096 s**. These are historical recorded executions, not new runs by this reviewer.
- The pinned environment is Lean **4.33.1**, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with nine locked dependencies. Standard allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

### New exact-head hosted result

The dedicated [run 49377334081](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49377334081), job `151966216010`, **passed at exact `a48eff…`**. Its fetched decoded log confirms the checkout SHA, strict compile **202.909 s**, audit **5.998 s**, full fresh replay **505.299 s**, and successful seal of 145 inputs, nine pins and 753 statements. Uploaded artifact ID: `16803072561`. This review captured the job log; it did not separately download and inspect that new artifact.

The single exact-head workflow snapshot also shows [coordination 49377334051](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49377334051) successful and [Check research 49377334448](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49377334448) still in progress. Repository inventory owns subsequent status polling and integration-layout review. Do not describe the whole exact-head workflow set as passed on this snapshot alone.

External compiled dependency objects are reused; their sources are not all rebuilt or their binaries authenticated against those source revisions. The separate process uses Lean's own kernel, not an independently implemented checker. Fresh mode omits unsafe/partial implementation constants. These limits are already disclosed by the packet and do not undermine the stated standard-axiom theorem evidence.

## Prior art and publication scope

The manuscript's primary-source positioning is careful about ordinary support nonmultiplicativity versus the different positive Hilbert–Schmidt optimization. A bounded fresh check of two direct antecedents supports the relevant distinctions:

- [Montanaro, arXiv:1112.5271v2](https://arxiv.org/pdf/1112.5271): §1.1, page 3, explicitly discusses a universal exponent one-half as a possibility; Definition 2 and Theorem 3, page 4, state/prove weak multiplicativity for random channels under their dimension/randomness conditions. This supports the manuscript's attribution. It does not establish the new universal theorem by itself or prove absence of later results.
- [Lancien–Winter, arXiv:1605.09013v2](https://arxiv.org/pdf/1605.09013v2): Theorems 4.6 and 4.8 give dimension-dependent repetition/concentration bounds; Remarks 4.7 and 4.9 discuss dimension-independent CEMI faithfulness and the resulting concentration implication. The new encoded universal half-exponent statement is not identical to those bounds. The packet does **not** close the manuscript's separate memory/CEMI formalization.

The manuscript already credits the recent Wang manuscript as a direct precursor. This review did not freshly verify that entire comparison or run an exhaustive priority search. The formal theorem and passing CI cannot establish novelty or scientific acceptance.

Keep these outside any new fully formalized claim: the constructive general type/histogram law and entropy remainder; memory/recovery/resolvent/pinching/CEMI consequences; all-copy separable Werner entropy; dimension-uniform optimality examples for the half exponent; practical selection thresholds; optimizer attainment as a separately encoded theorem; general-complex equality with the conjugate-pair value; exact odd-copy real-score values. The packet's integration proposal largely preserves these boundaries correctly.

## Next action

Use the completed packet and its proposed manuscript/registry edits as the successor integration input. Preserve old evidence and source ancestry, resolve the separately identified scoped/root module collisions, then bind a successful gate to the resulting merged tree before promoting central coverage. Continue to label the broader analytic-closure queue active. No further proof exploration or local replay was performed in this review.
