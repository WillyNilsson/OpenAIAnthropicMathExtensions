# Finite-flow integration and recovery follow-up

This accepts the ready matching-flow and physical-operation handoff without changing its proof bytes. The exact combined proof source is [`c4c5991eacb49d43ef815605b6d85aa32e21443e`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/c4c5991eacb49d43ef815605b6d85aa32e21443e). [PR11](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/11) tracks final release checks and main promotion. This record distinguishes completed proof verification from the later full-workflow gate.

## What the proof now constructs

`Extensions.FlowAchievability.flow_achievable` starts from a normalized nonnegative finite diagonal table, an actual finite purification with that reduced density, a positive target rank `k`, and a supplied feasible flow `x` of total mass `z`. Entrywise capacity is `0 ≤ x ≤ p`; each row and column has mass at most `z/k`.

The theorem constructs `BellAchievable (I := Fin k) ψ z`. The helper measurement and conditional complete local Kraus families are constructed in the proof. A public flag identifies Bell-success branches. Total Born mass is one, each successful branch has the declared Bell target, and total success probability is exactly `z`. The matching decomposition is derived from the numerical constraints. There is no supplied successful-protocol or matching-realization premise. Zero flow and zero source entries are covered; the zero-flow case does not require the target to fit the input terminal dimensions. This is a finite existence construction with no efficiency bound.

The components are `MatchingFlow` (2 declarations), `TerminalCorrection` (22) and `FlowAchievability` (13). Their exact source hashes and predecessor preservation are recorded in [PRESERVATION.json](PRESERVATION.json). Every new declaration is registered exactly once. Existing proof modules, dependencies, submitted editions, publication history and the conditional-information project remain byte-identical to the base.

## Verification and release

The hosted draft run [49275965687](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49275965687) passed strict compilation, recursive axiom auditing and fresh kernel replay from an empty environment. The merge-preview tree was identical to the public source tree. Its 91 exact proof-input hashes match the final release candidate. The resulting portable inventory is **731 declarations, 86 modules, 241 claim groups and 13 manuscripts**. Only `Classical.choice`, `Quot.sound` and `propext` were reported. The earlier isolated 185-statement imported audit is historical evidence, not an additional count.

That initial draft workflow was not a full success: it subsequently rejected the stale generated theorem index. Its offline job also found stale-release checks and an overlong working submission summary. The regenerated index, corrected 1063-character summary and rebuilt manuscripts resolve those specific defects. All 13 PDFs were rebuilt and inspected; the graph manuscript's page18 describes the exact finite-operation boundary. The local suite now passes 147 tests.

The larger graph package also exceeded the existing reviewer-packet byte limits. The narrow repair adds reversible namespace and `DecidableEq` aliases only to its review copy. Every manuscript byte, Lean source and claim is recoverable. The graph packet is 543,694 material bytes and 596,916 outer-request bytes, within unchanged limits of 544,000 and 600,000. Material headroom is only306 bytes, so further growth needs another checked packing improvement. No review was sent, and no spending, model, token, usage or transport control changed. See [REVIEW_PACKET_BOUNDS.json](REVIEW_PACKET_BOUNDS.json).

[FORMALIZATION_EVIDENCE.json](FORMALIZATION_EVIDENCE.json), [SOURCE_REVIEW.json](SOURCE_REVIEW.json), the downloaded evidence ZIP and compressed raw job logs preserve the initial run and its actual conclusions. The later exact-release checks and preservation receipt are recorded separately. PR11's live checks remain authoritative for final promotion; an earlier proof-stage success must not be relabeled as an overall successful run.

## Remaining scientific obligations

The parent `assist-flow` claim is now partial. The supplied-flow construction is formally established; cut-to-flow existence, the finite/adaptive upper-bound converse, fidelity equality and asymptotic claims remain separate. No formalization-queue target status was closed by this component integration. The seven-site and other actively owned developments remain with their current workstreams.

The source handoff preserves a useful next route: apply the same complete protocol to a rectangle-masked source, factor the removed-row/column contribution through the cut dimension, and prove an explicit entrywise squared-norm distance estimate using an orthonormal kernel basis and Bessel. This remains a proposed finite-converse strategy. Its analytic bridge and actual factorization must be proved; adaptive operation representation is an additional obligation.

## Recovery and external observations

The [backup follow-up](../backup-recovery/README.md) records a downloaded and independently restored fresh archive, the reviewed three-hour cron restart, and trigger-specific observations. The first repaired nominal opportunity did not yet have a visible `schedule` run at the recorded observation. Successful push execution and archive reuse do not establish recurring scheduling.

The [regulator follow-up](../external-verification-update/README.md) records certXiv's newly observed verification and recovered author-produced prior replay receipts without changing any submitted edition. Venue machine checks, source-bound prior local replay, AI review and human review remain distinct. The complete all-application fresh replay remains unperformed in that separate project.

The shared briefs identify reusable constructions, limitations and next questions. The original matching and physical task identities remain intact and their bounded proof handoffs are accepted. Final promotion remains tracked by the supervisor integration task and PR11.

Technical and mathematical work: ChatGPT, including separate AI source and patch review. Research direction and orchestration: Willy Nilsson. No independent human expert review or new originality verdict is asserted by this integration.
