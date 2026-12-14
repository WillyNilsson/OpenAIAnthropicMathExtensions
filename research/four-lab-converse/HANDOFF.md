# Supervisor handoff: rational four-laboratory theorem

The bounded task is ready for source and evidence review in [PR24](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/24). It is stacked on PR19, whose base includes PR14. Integration, scientific assessment and external publication remain with the supervisor.

## Exact checked edition

- Proof source: `76aeb0c4f84e9919bf46b914b50e2b95efa45afe`.
- Complete proof-source tree: `e5cc68ad3fb4fc11d5518b79101dac927a323963`.
- Base/evidence head inherited from PR19: `4310383dbd33a9ddf228bd6396debe6e27d4cad2`.
- Original request: [issue12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12).
- The evidence child leaves every one of the 61 checked proof, dependency-pin and verifier inputs byte-identical. [source-binding.json](verification/source-binding.json) compares the actual published Git objects, successful receipt and current bytes.

The full manuscript evolved after the original request snapshot. All five named theorem/equation statement environments checked here (`allorders`, `codefidelity`, `weightprofile`, `weightedf`, `labelsize`) remain byte-identical to that snapshot; [manuscript-source.json](verification/manuscript-source.json) records both full-file versions and statement hashes.

## Scientific endpoint

`Extensions.ObservationFourLabConverse.exists_fourLab_rational_separation` proves that every `n >= 1`, `k >= 3` admits an actual full-rank binary `n x (4*n)` code and the actual rational-labelled high/low quantum sources. Its 18-field certificate joins positivity and trace one, common characteristic polynomial and all proper four-party reductions, C-only persistent-Haar equality through `k`, a four-independent-frame signal at `k+1`, the explicit finite high decoder and reset, a universal PPT Bell converse, and exact helper-D dimension.

With `d = 2^n`, the high decoder achieves unconditional squared fidelity at least `1 - d^(-2)` with the full dimension-d Bell state. Reset achieves exactly `1/d`. Every actual CP/TP/completely-PPT-preserving channel across BD versus A(label,C) has low-source Bell overlap at most `(1+(81/128)^n)/d + d^(-2)`. The code-quality and full-rank requirements are discharged internally by the finite averaging argument.

The state-specific positive cover, its code-weight trace and the entire label register enter this bound as literal matrices. The inputs may have unequal dimensions. The high achiever retains its original four-local factorization; regrouping the converse cut supplies no additional joint quantum operation to that protocol.

[CLAIM_MAP.md](CLAIM_MAP.md) maps every certificate field and the related manuscript claims to exact declaration names. It was cross-checked against the generated inventory and source definitions. The inventory registers all 875 exported theorem records in the combined imported closure; that count is not a measure of whole-manuscript completeness.

## Actual verification evidence

| Check | Recorded result |
| --- | --- |
| Clean strict combined rebuild | 57 stages, including the audit module; `autoImplicit=false`, `warningAsError=true`; all exit 0 |
| Standard declaration/recursive-axiom audit | 1,899 project declarations; 875 exported theorem records; only `propext`, `Classical.choice`, `Quot.sound` |
| Local fresh imported-closure kernel replay | Exit 0 in 884.618 seconds |
| Separate hosted build, audit and fresh replay | [Run49351288170](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49351288170), all passed; fresh replay 503.839 seconds |
| Hosted checkout identity | Merge commit `a972e35827f4424fc60135ad9f6330256f428c7f` has exactly the frozen proof-source tree; all 61 verifier input records match locally |
| Hosted archive | Downloaded, digest checked, all 62 evidence files preserved under `verification/hosted` |
| Supplemental direct-body axiom audit | Strict run exit 0 in 142.569 seconds; 1,899 roots, 58,313 reachable declarations; exactly the same three axioms; no reachable unsafe/partial declarations |
| Repository checks | Actual unit-test and coordination/dashboard outcomes are in `verification/repository-checks.json`; these do not substitute for Lean verification |

Lean is pinned to 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`, with all nine locked dependency revisions checked. The selected local Lean and leanchecker executables were identified and hash-checked before and after replay.

The supplemental audit reads raw declaration types and bodies, including projections, recursor rules and mutual dependencies. It avoids imported precomputed axiom summaries and has an independent code review. [verification-extra/README.md](verification-extra/README.md) gives its reproducible command and exact trust boundary. Its receipt remains separate from the main replay receipt, preserving the fact that the main replay was still running when the supplemental run completed.

All verification uses Lean's own kernel and runtime. The dependency caches are not authenticated by rebuilding every external source. The direct-body scanner is reviewed executable infrastructure, not a separately proved checker. No independent human review, novelty determination or publication acceptance is asserted.

## Coordination and reuse

Before implementation, this thread reviewed the retrieved **Lean Machine Big Papers v1** handoff, live PR20 sources/reservation, and PR21's channel infrastructure. Specialist II retains repetition, universal covariance and common-subset selection. Public coordination comments on PR20/PR21 and the final fetched preflight record preserve that division.

The actual proof reuses immutable PR20 source `74e818eebaff252e0b3a43f116f5782aa0da1e73` for finite matrix-product positivity and PR21 source `02ce4fcf8c394fa73c7caa250ad9c7529eb0437f` for the general finite Rains channel/test bridge. All 17 upstream source entries are recorded in [UPSTREAM.json](UPSTREAM.json) and were recompiled inside the combined closure. No upstream working branch was edited.

The shared main proof queue accepts registered claims, so it remains unchanged. This work is registered through its bounded task, brief, explicit claim map and exact theorem inventory. When integrating stacked branches, retain the exact historical evidence and regenerate shared dashboards after combining other agents' reservations.

## Remaining mathematical and interpretation work

1. **Prioritize the optimized real-label construction.** The current rational family is finite but does not prove `dim C = O(k^3 d^12)`. [NEXT_TARGET.md](NEXT_TARGET.md) specifies the minimal missing real-label certificate and a proposed bounded Picard-Lindelof route. The candidate constant and analytic route are unimplemented proposals.
2. **Preserve the continuous-policy boundary.** The proved `LocalIntegralClosure` is a recursive channel/integral converse class. Nodewise integrable Choi data and pointwise continuation membership do not constitute a joint-history measurable policy representation. Two explicit interpretation counterexamples and the corrective definition/naming are recorded in [measured-instrument-repair.md](reviews/measured-instrument-repair.md). The universal PPT channel inequality and concrete finite protocols remain proved.
3. **Exact type-one attainment remains separate.** The erasure decoder, its posterior/rank calculation, and the exact `codefidelity`/`weightedf` optimum equalities are not certified by the upper-bound cover alone. They are unnecessary for the inequalities in the present rational-family endpoint, but remain manuscript claims requiring their own proof.

The original full Theorem `allorders`, especially its optimized helper-C size, remains incompletely formalized. The current result proves the explicitly stated rational-family endpoint end to end. A nonzero signal at `k+1` is distinct from reliable discrimination at a prescribed error, and the bounds do not assert a strict numerical fidelity gap at every smallest parameter value.

Willy Nilsson directed and orchestrated the work. ChatGPT performed the mathematics, Lean development, verification and internal reviews.
