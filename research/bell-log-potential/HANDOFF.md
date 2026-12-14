# Bell logarithmic-potential handoff

ChatGPT performed the mathematical, formalization and technical work under Willy Nilsson's direction and orchestration. This continues the publication-package work from public source `f58a1092ea73ea26cd52dec13f4262abf61ef4fc` on `formalize/2026-12-14-bell-log-potential`. The checked-source binding and its current publication status are recorded in [SOURCE_PIN.json](SOURCE_PIN.json).

## Result and purpose

The general analytic limit interface used by the Bell polynomial approximation argument is formalized. It starts from actual probability measures on a compact metric Borel space and a bound on the measure of actual metric balls. No desired logarithmic integrability, normalization convergence or moving-point convergence is supplied as a premise to the final theorems.

The cutoff is `log(max(dist(x,z), exp(-M)))`; its integral is `truncated`, and the extended-real potential is the infimum of its natural-level cutoffs. For local ball mass at a fixed anchor bounded by `C*t^alpha`, with `C >= 0`, `alpha > 0` and `0 < t < r0`, the cutoff error at every real level satisfying `exp(-M) < r0` is between zero and `(C/alpha)*exp(-alpha*M)`. The bound transfers to a weak limit of the measures. It proves anchor finiteness and convergence, then the actual normalized moving-point upper limit, including convergence to minus infinity when the limiting numerator is singular.

Compact evaluation sets inherit the upper-envelope limit. A common local mass bound at every point of a controlled set gives uniform real convergence on that set; controlling the anchor too gives uniform convergence of normalized potentials. These theorems do not require a diameter restriction. At a controlled point under distance at most one, a separate proof derives zero singleton mass, actual logarithmic integrability and the identity between the cutoff potential and the ordinary logarithm integral.

## Actual exported coverage

| Module | New public theorem declarations |
| --- | ---: |
| `Extensions.LogPotentialEnvelope` | 5 |
| `Extensions.LogPotentialIntegral` | 7 |
| `Extensions.LogPotentialKernel` | 22 |
| `Extensions.LogPotentialTail` | 7 |
| `Extensions.LogPotentialWeak` | 10 |

These 51 declarations are one coherent analytic interface. They are not separate scientific discoveries or a percentage of the paper's completeness. The five claim groups in `research/registry.json` map every declaration by its full module-matching namespace. The actual printed types and standard-axiom dependencies are in [compiled-statements.json](compiled-statements.json).

Key final statements are `LogPotentialTail.SmallBall.truncated_sub_toReal`, `LogPotentialWeak.limsup_normalizedPotential_le`, `LogPotentialWeak.tendsto_normalizedPotential_bot`, `LogPotentialEnvelope.limsup_sup_normalizedPotential_le`, `LogPotentialEnvelope.tendstoUniformlyOn_normalizedPotential_toReal` and `LogPotentialIntegral.SmallBall.potential_eq_integral_log_dist`, all under the `Extensions` namespace.

## Verification and interpretation

The pinned root project uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Combined compilation, ordinary replay, the compiled type/axiom audit and fresh imported-environment replay passed for 1727 public declarations across 134 source modules and 139 frozen proof inputs. All 1676 previous declarations preserve their exact printed statements, modules and axiom lists. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Pinned dependency objects are reused, and fresh replay uses the same Lean kernel implementation.

The first clean-start local run was interrupted by the execution transport during compilation. Rerunning the unchanged script completed the combined checks from that partial cache. Both logs are preserved; an uninterrupted clean hosted run is separate evidence. [ROOT_VERIFICATION.json](verification/ROOT_VERIFICATION.json) binds the exact checked input hashes and actual compressed logs. The checked local HEAD predates the proof additions, so the receipt expressly identifies the uncommitted checked bytes; the later source pin records the public scientific commit. Additional release and hosted outcomes are recorded only after they finish.

Internal AI cross-reviews inspect [kernel and weak convergence](kernel-weak-semantic-review.md), [tail estimates](tail-semantic-review.md), and [envelopes and the integral bridge](envelope-integral-semantic-review.md). The [manuscript correspondence review](manuscript-semantic-review.md) separately checks the new general lemma and scope text. These reviews are distinct from kernel verification and do not constitute independent human expert review or a novelty verdict.

## Remaining scientific obligations

The explicit Bell cost curve and half-pair point retain **written** status. The remaining application requires actual chordal coordinates and compactification, empirical polynomial-root measures and normalized factorization, the external sector and positive-polynomial approximation theorems, and the obstacle/Riesz construction and analytic curve evaluation. The two sharper length-dependent filtering schedules also retain their written scope. The already formalized operational strong converse remains independent of this analytic evaluation.

The general logarithmic-potential interface carries no new mathematical priority claim. It closes a genuine proof dependency in the existing manuscript and supplies a reusable checked construction. [NEXT_BRIDGE.md](NEXT_BRIDGE.md) identifies the next bounded application task and its hypotheses; it is a research plan, not another proved result.

## Coordination and publication

Both other specialists' public work was checked before the task and again before publication. The four-laboratory exact-fidelity and repetition-entropy proofs remain on their own paths and retain their own verification boundaries. Their declarations were not added to this audit. Shared registry and generated-file changes belong to this isolated branch and should be reconciled once during supervisor integration.

This is an authorized ordinary public source contribution to the existing Bell paper. It is not an external scientific-edition submission. `research/publications.json` is unchanged, prior source/manuscript/evidence records are preserved, and the supervisor retains main integration and external edition decisions. The updated working PDF is generated through the repository's existing evidence and typesetting pipeline.

## Completed local release checks

All 13 recorded evidence, dashboard, history, manuscript, typesetting and working-edition release gates passed. The unit suite passed all 154 tests. The numerical diagnostics and independent isolated Python replay reproduced the recorded tables. The final Bell PDF has 29 pages; pages 1, 11, 12, 18, 27 and 28 were inspected directly, covering the changed theorem, scope and generated evidence. The manuscript source, assembled TeX and PDF hashes are recorded in the root receipt. The full existing 16-paper typesetting inspection passed; only the Bell manuscript and its working edition changed in this round. [release-gates.json](release-gates.json) records actual command outcomes and compressed logs, with hashes of both compressed and decoded bytes.

## Immutable scientific source

The verified scientific source is [be15a623302aa4eb348a74965cbf5e762896d5dc](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/be15a623302aa4eb348a74965cbf5e762896d5dc), with tree 4091deead3afb3dfbf0a45e9090cb5a9dfc982e4. The source-pinning metadata changes no proof, manuscript or PDF bytes. The local root receipt retains its actual pre-commit checkout qualification; the public source binding resolves it through the frozen input and manuscript hashes. Hosted checks are recorded as a separate observation when complete.
