# Bell continuation release-scope review

## Result and review boundary

No blocking inconsistency was found in the inspected release claims. The current registry, formalization queue, README Bell row, manuscript coverage paragraphs, and task/brief distinguish the completed operational mean-cost identity from the remaining analytic and quantitative claims.

This is a read-only scope and provenance review of the working continuation against base `3127d504abc02b52dba5cd654d51ef3941842b35`, performed on 2026-12-14. The reviewer contributed several component modules in this continuation. Accordingly, this note is not independent mathematical review, a second kernel check, human expert review, or evidence of novelty. No Lean commands were run for this review. Existing source, compiled-type/axiom records and file diffs were inspected. The coordinating agent owns completion of the fresh replay and the final source-pinned release receipt; their draft progress wording is outside this review's findings.

## Cost identity and minimum semantics

The final theorem `Extensions.BellMeanAttainment.iid_quantumCost_eq_iInf_finite_minimum` has the stated closed-interval probability hypotheses and identifies the actual grouped i.i.d. tensor preparation cost with an infimum indexed by positive lengths `n+1`. The summands are the natural logarithm of `minimumBudget p (n+1)`, divided by that same positive length, and embedded in `EReal`.

`minimumBudget` is defined from the image of the literal Fourier budget on `meanFiber`. That fiber requires both `IsLaw`—pointwise nonnegativity and total mass one—and the exact mean equation `countMean mu = m*p`. The separate `exists_minimumBudget` theorem supplies an actual law attaining this value for every finite length and every `p` in `[0,1]`. Thus the manuscript's inner **minimum** and outer **infimum over block lengths** have the intended meanings. Neither the final theorem nor the reviewed prose asserts that one finite block length attains the outer infimum. The formalization queue's scope limit and the review document explicitly preserve that distinction.

The README Bell row, the abstract, the proof-scope subsection, `bell-mean-cost`, `bell-mean-attainment`, and the new task/brief accurately describe this cost identity. The endpoint probability parameter is the plus-sign probability: `p=0,1` are deterministic Bell-sign laws with cost `log 2`; the coherence-zero target corresponds to `p=1/2`. The current review document states that distinction explicitly.

## Quantitative and analytic boundaries

The new fixed-accuracy proposition in `notes/bell-formation.tex` matches the source interfaces `frequency`, `blocks`, `reserveLength`, `errorEnvelope`, `rateRemainder`, and `fixed_accuracy_law` in `BellMeanSufficiency`. In particular, it uses `q=floor(N/a)+1`, filter power eight, window `N^(1/4)`, and an eventually valid construction for each fixed `a`, block and interior probability. Its displayed error and rate remainders agree with those definitions. The prose preserves the order of limits: first target length at fixed accuracy parameter and block, then the accuracy parameter.

The older polynomial-error schedule with `q=ceil(N^(3/4))` and the square-root/logarithmic schedule remain explicitly described as written quantitative refinements. The manuscript's proof-scope paragraph, README row, analytic formalization task, `bell-formation-asymptotic` scope, new brief, and current review all retain this limitation. Generic finite filter, budget and error inequalities are distinguished from formalization of those particular length-dependent schedules.

The potential-theory/positive-polynomial evaluation, explicit curve, half-pair point and exponential strong converse remain outside the newly formalized scope. The existing central claim `bell-formation-asymptotic` remains `written`; it was not promoted wholesale to `lean`. The new completed queue entry closes the qualitative cost identity, while the analytic closure entry remains available with the remaining obligations stated.

## Registry and declaration accounting

The registry comparison changes only the Bell paper record among existing paper records. It adds 13 Bell-specific claims, removes no claim, and changes only `bell-formation-asymptotic` among existing claims. No repetition, four-laboratory, distillation, or other paper claim receives a status upgrade through this continuation.

A read-only comparison of the saved compiled audit dictionaries found:

- 1,197 prior declaration records, all retained identically as parsed audit records;
- 381 additional declarations, with no removed or changed prior declaration records;
- additions exclusively in the 13 new Bell namespaces;
- exact equality between those 381 added names and the new registry entries, with no duplicate new names.

The count `1,578` is therefore the recorded root audit's `1,197 + 381`, not a sum of unrelated projects or specialist handoff counts. This comparison checks the accounting of the saved audit records; it does not replace the fresh replay.

The saved prior/current proof-input hash maps differ on prior inputs only at `Extensions.lean`, whose diff adds the 13 new Bell imports. No existing proof module, toolchain pin, dependency lock, or audit tool changed. The generated theorem document's prior declaration records are preserved; an apparent change at the end of the prior Rains section is only the anchor introducing the appended Bell sections.

## Specialist and historical-source preservation

The task and coordination note retain the two separate specialist handoffs and Bell-only source ownership. The diff contains no repetition or four-laboratory proof edits, and the new root imports and audit additions contain no newly imported results from either specialist.

The prior immutable `research/quantum-publication` package and `research/quantum-completion` evidence tree have no diff against the base. Direct byte comparisons also confirmed that `research/publications.json`, `research/quantum-publication/PROVENANCE.json`, and the prior `research/quantum-completion/verification/ROOT_VERIFICATION.json` remain unchanged. The earlier task's transition from handoff to completed is an explicitly documented same-owner transfer into the new Bell task; its scientific evidence and historical verification counts were preserved.

The live brief identifies its source field as the baseline until the checked continuation is published, and does not present that baseline commit as containing the new proofs. Final publication and gate receipts remain the coordinating agent's responsibility.
