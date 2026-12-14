# OAME-014: positive tensor theorem and physical repetition

## Canonical integration checkpoint — 14 December 2026

This checkout integrates the exact reviewed PR20 source `a48eff648186edf222e1e59e0f755e69595140fe` into the shared root on base `8474d24477286e241deb3ccacb4e01601ee79474`. All 38 repetition proof modules and five attributed Observation modules now use canonical `Extensions/` paths; the unchanged auditor is `tools/RepetitionAudit.lean`. The source mapping, unique claim partition and new verification boundary are recorded in [integration/](integration/README.md). The new direct combined-root compilation, declaration audits and ordinary/fresh replay passed on the frozen source. All 2402 root rows and 753 exact repetition rows matched. The source-bound [successor record](../supervision/2026-12-14-successor-coverage-release/README.md) retains the original receipts and remaining hosted-gate boundary.

The second formalization round closes the central positive-operator Hilbert–Schmidt tensor theorem in *Two Tests at a Time* and connects it to actual quantum repetition probabilities. The completed source also proves the full asymptotic root limit for arbitrary complex positive scores, the exact two-copy law for scores real in a product basis, and the half-exponent binary tail bound. The original scoped round-two clean combined build, recursive axiom audit, full imported-closure kernel replay and post-run seal all passed. All 145 proof/configuration inputs match immutable public source commit `19d94001873ab44b8525d5d090843b60299c9afa`. [round2/verification/](round2/verification/README.md) contains the original receipts, exact source binding, compiled theorem register and complete logs.

This is the separate portfolio of Research Formalization Specialist II. Before the round, the current public branches, task reservations and PR scopes were inspected. The four-laboratory/observation work remains with specialist I, now in PR24. Bell/PPT work remains with the other Lean chat in PR21 and its asymptotic continuation PR25. This packet reuses five observation modules without changing their source. [round2/coordination.json](round2/coordination.json) records the observed versions and the limits of that coordination check. The supervisor retains integration and external publication decisions.

## Central statement

For a positive operator Ω on any finite collection of finite-dimensional complex laboratories, define

\[
 b(\Omega)=\sup_{X_i\succeq0,\ \|X_i\|_2=1}
       \operatorname{Tr}\!\left[\Omega\bigotimes_i X_i\right].
\]

The local norm is the literal Hilbert–Schmidt variational norm in this formula. Its equality to the supremum over arbitrary complex Hilbert–Schmidt unit tests is proved separately. The implementation uses an inserted zero to make the definition total in empty-dimensional cases; it agrees with the displayed optimization whenever the physical local dimensions are nonzero.

The final theorem is

\[
 b(\Omega\otimes_{\mathrm{lab}}\Psi)=b(\Omega)b(\Psi),\qquad
 b(\Omega^{\otimes n})=b(\Omega)^n.
\]

Both factors may have different local dimensions. The tensor product groups corresponding factors within each laboratory. The final theorem assumes positivity only, alongside finite index types and their ordinary decidable-equality instances. It does not assume a selected subset, a covariance, a de Finetti approximation, a Gram estimate, a tensor inequality, or a limiting law. Those objects and deductions are constructed in the proof. Zero scores, singular scores, zero copies and empty index types are included in the Lean statements.

| Endpoint | What it establishes |
| --- | --- |
| `RepetitionTensorTheorem.powerNorm_eq_pow` | Exact identical-copy multiplicativity for every natural copy count. |
| `RepetitionTensorTheorem.positiveLocalNorm_copies` | The same identity for any finite copy index type. |
| `RepetitionTensorTheorem.positiveLocalNorm_localTensor` | Exact multiplicativity for two independently specified positive scores with possibly unequal local dimensions. |
| `RepetitionTensorTheorem.complexLocalNorm_localTensor` | The corresponding genuine complex local-test norm identity. |

## Actual operational consequences

Write h(Y) for the supremum of the actual score of Y on unit product vectors across laboratories. A vector at a laboratory may entangle all copies held there. `separableStates` is the real convex hull of those pure product density matrices, so the resulting bounds also hold for finite shared classical mixtures. Positivity and trace one for this state class are proved. The score is the literal real trace of ρY, not a supplied abstract functional.

For every positive complex score define

\[
 g(Y)=\sqrt{h(Y\otimes_{\mathrm{lab}}\overline{Y})}.
\]

The source uses the full transpose of Y; for positive, hence Hermitian, Y this equals entrywise conjugation. Purification is constructed from the actual positive square root of Y, with a genuine extra laboratory, and the relevant support identities are proved by explicit coordinate equivalences.

The completed statements establish

\[
 h(Y^{\otimes n})\le g(Y)^n,\qquad
 g(Y\otimes_{\mathrm{lab}}Z)=g(Y)g(Z),
\]

and the actual limit

\[
 h_\infty(Y)=\lim_{n\to\infty}h(Y^{\otimes n})^{1/n}
           =\sup_{n\ge1}h(Y^{\otimes n})^{1/n}.
\]

For arbitrary positive complex Y they prove the full control chain

\[
 h(Y)\le h_\infty(Y)\le g(Y)\le\sqrt{h(Y^2)}.
\]

For Y real in a product basis, the stronger exact law is

\[
 h(Y^{\otimes 2n})=h(Y^{\otimes2})^n,
 \qquad h_\infty(Y)=\sqrt{h(Y^{\otimes2})}.
\]

Reality restricts Y, not the laboratory vectors, which remain complex. The limit theorem controls the entire sequence, including odd copy counts. For general complex Y, existence and identification of the limit use proved support supermultiplicativity and Fekete's lemma; there is no reality assumption.

| Endpoint | Scope |
| --- | --- |
| `RepetitionLaw.separable_repetition_bound` | Literal Born-score upper bound for every allowed grouped separable input. |
| `RepetitionOperationalProduct.pairValue_localTensor` | Mixed-score multiplicativity of g. |
| `RepetitionLaw.real_even_repetition` | Exact even-copy law for a positive score satisfying Yᵀ = Y. |
| `RepetitionRate.regularizedSupport_eq_sqrt_support_two` | Exact two-copy expression for the real-score rate. |
| `RepetitionComplexRate.tendsto_supportRoot_regularized` | Full root limit for every positive complex score. |
| `RepetitionComplexRate.operational_control_chain` | The complete general control chain displayed above. |

For a binary effect 0 ≤ M ≤ I, put s=h(M). The packet constructs the actual repeated measurement distribution on Boolean records, proves its positivity and normalization, and proves its exponential-moment identity. It then derives

\[
 \Pr(L_n\ge nt)\le
 \exp\!\left[-\frac n2D_{\mathrm{bin}}(t\Vert s)\right]
 \quad (0<s<t\le1),
\]

where L_n is the actual number of successes and the binary divergence uses natural logarithms. The exponent is the real number n/2. For s=0, positive n and positive t, a separate theorem proves the tail is exactly zero. The optimized theorem includes t=1 through the actual all-success event. The totalized real formula for binary divergence is not claimed to encode extended-real boundary conventions.

`RepetitionTail.support_repetition_half_rpow`, `separable_repetition_half_rpow`, `tail_chernoff`, `tail_binary_relativeEntropy_closed` and `tail_eq_zero_of_support_zero` are the corresponding named endpoints. `RepetitionMeasurement` supplies the actual POVM, distribution, count, moment identity and threshold event.

## How the central proof is connected

The six foundation modules from round one are retained. The second round adds 32 proof modules and reuses five exact observation modules. The main dependencies are:

| Stage | Concrete mathematical construction |
| --- | --- |
| Universal covariance | The symmetric projector and the actual Haar moment give an exact finite density ensemble, a real symmetric positive-definite trace-one covariance, universal tensor-power domination and the exact binomial cost. The square-root comparison is proved for this constructed ensemble. |
| Uniform common subset | Compact density-state nets and finite Ramsey selection produce one increasing subset shared by every laboratory. Informationally complete measurements, actual conditional density matrices and tomography produce finite mixtures of identical one-site density powers with controlled trace-norm error. No input permutation symmetry is assumed. |
| Selected blocks and Gram estimate | Literal arbitrary-coordinate partial traces, cross-vectorization, disjoint ordered blocks and actual purification insertion matrices yield the diagonal and off-diagonal Gram bounds. The residual tensor-power norm remains in the estimate. |
| Exact finite powers | The error tends to zero with block parameters fixed; the block count then grows. Supermultiplicativity and a proved polynomial covariance cost force exact finite-power equality. A rectangular polar argument gives the mixed-score conclusion. |
| Physical interpretation | Actual square-root purification connects the Hilbert–Schmidt norm to h and g. Literal tensor powers, complex product inputs, convex mixtures and the measurement distribution give the operational statements. |

The covariance proof uses a finite exact ensemble extracted from the Haar barycenter. This is an alternative proof interface for the final theorem; it does not assert a separately formalized fixed-Haar-measure square-root integral identity. The selection proof conditions on the full helper measurement word and proves physicality of the resulting conditional states. [round2/](round2/) contains detailed successor notes, semantic reviews and preserved alternative approaches. The round-one written plans are retained in [round1/](round1/); their open-obligation descriptions are historical.

## Hosted verification

The exact proof source also passed the separate [GitHub PR run 49370517945](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49370517945), including its post-run seal. Its clean build took 205.755 seconds, its recursive axiom audit 5.923 seconds, and its full fresh replay 513.962 seconds. The raw job log confirms checkout of `19d9400` and sealing of all 145 inputs, nine pins and 753 theorem records. The [branch run 49370497603](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49370497603) passed as well. Exact observations and the complete decoded PR job log are in [round2/verification/hosted-proof.json](round2/verification/hosted-proof.json). The normal [Check research run 49370517930](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49370517930) also passed every job, including root theorem-index matching, release hashes and fresh PDF/reference/layout checks; see [hosted-research.json](round2/verification/hosted-research.json).

## Reproduction and evidence boundary

The pinned environment is Lean `4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; the remaining dependency revisions are locked by `lake-manifest.json`. With that dependency cache available, run from a clean checkout:

```sh
python3 research/repetition-formalization/verify.py --output build/repetition-verified
python3 research/repetition-formalization/seal.py --verification build/repetition-verified
```

Run the seal only after the verifier has succeeded. Use a new or empty output directory. Both commands accept `--deps-root` when the dependency cache is elsewhere.

The verifier copies all local Lean sources and configuration, compiles the complete inherited root plus the repetition packet from source, checks that the actual import inventory covers every local source, audits all local declarations including private and generated declarations, and freshly replays the combined imported closure through LeanChecker in a separate Lean-kernel process. Only `propext`, `Classical.choice` and `Quot.sound` are accepted as recursive axioms. The seal checks both source copies, dependency revisions, hashed raw logs and exact compiled theorem statements. It independently reparses the hashed audit log for module coverage and theorem-register agreement.

Locked compiled external dependencies are reused; their sources are not all rebuilt, and cached external objects are not authenticated against those source revisions. LeanChecker omits unsafe and partial implementation constants. This is a separate process using the Lean kernel, not an independently implemented kernel. The semantic reviews are internal AI cross-reviews. These facts delimit the verification claim and do not imply novelty, human peer review or venue acceptance.

The packet proof sources now live under the canonical root `Extensions/`, with every mathematical source byte preserved. The root umbrella imports all of them. The dedicated verifier rejects any remaining `.lean` source under the former scoped repetition directory, copies the root sources once, and records identical repository and snapshot paths. Its separately executed auditor is `tools/RepetitionAudit.lean`. The new v3 seal binds this layout; [integration/source-layout.json](integration/source-layout.json) records all 44 original and current paths.

The historical [round-two layout](round2/SOURCE_LAYOUT.json), original verification receipts and source bindings retain their original paths and scope. Reproduce those editions at their exact source commits with their corresponding verifier. The current verifier does not reinterpret an old receipt as a canonical-root run. [round2/REGISTRY_INTEGRATION.json](round2/REGISTRY_INTEGRATION.json) and [round2/MANUSCRIPT_UPDATE.md](round2/MANUSCRIPT_UPDATE.md) remain the specialist's preserved proposals; the integration partition retains the 106 earlier foundation registrations and adds 647 repetition and 71 attributed Observation names exactly once.

The original [round-one verification](verification/README.md), claims register and source binding remain unchanged. The two intentionally interrupted pre-release attempts are explicitly recorded as incomplete in [round2/INTERRUPTED_ATTEMPT.json](round2/INTERRUPTED_ATTEMPT.json) and [round2/interrupted-layout/observation.json](round2/interrupted-layout/observation.json). A further attempt lost its execution session; its unchanged partial receipt is in [round2/interrupted-session/](round2/interrupted-session/README.md). None is counted as successful verification.

## Completed verification checkpoint

The final run completed on 14 December 2026. Its clean source build took 339.723 seconds, the declaration audit 11.644 seconds, and the full fresh kernel replay 823.096 seconds. The post-run seal checks all 145 inputs, nine dependency pins and 753 packet theorem records. The exact public source tree is `e4b3fcf7a045769847951d01769ffbb74cdaff38` at commit `19d94001873ab44b8525d5d090843b60299c9afa`.

The combined audit inspected 5,473 local declarations and reported 1,788 public theorem records. The packet contains 753 public records, comprising the 106 retained foundations and 647 additions in 32 new modules. The five reused Observation modules account for a separate 71 public records. All 142 local Lean source files are covered, with the Audit entry point compiled separately from the 141 imported modules. Counts describe the proof inventory, not separate scientific discoveries.

The existing 153-test suite passed, as did numerical replay, bibliography and coordination/history checks. The source checkpoint's separate GitHub runs are linked in [PR20](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/20); their actual conclusions are recorded separately from the completed local proof evidence. The unchanged inherited release uses its ordinary hosted manuscript/release gate. A local `papers.py --check` invocation lacked its separate `build/evidence.json`; it is recorded as unavailable, rather than counted as a pass.

The supplementary [explicit flagship statement export](round2/EXPLICIT_STATEMENTS.md) retains implicit arguments and copy-index types hidden by the ordinary pretty printer. The source theorem, rather than a shortened rendering that suppresses `Fin (2*n)` and `Fin 2`, is the authoritative proposition.

## Remaining manuscript and publication scope

The exact type/histogram law and its entropy remainder, the memory/recovery/resolvent/pinching chain, and the all-copy Werner separable-relative-entropy characterization remain outside this completed central packet. Existing finite Werner results retain their prior scope. No claim is made that every statement in the manuscript is now formalized, that the general result is novel, or that a mathematical error has been ruled out by independent human review.

The current integration passed its local combined-source and release checks. Exact-public-head hosted checks and independent scientific assessment remain separate. Palomar registration requires its own compatible toolchain/module pipeline and venue checks. The supervisor decides any external submission or public scientific edition.

Willy Nilsson directed and orchestrated the research. ChatGPT performed the mathematical analysis, proof development, Lean implementation, technical verification and internal AI cross-review described here.
