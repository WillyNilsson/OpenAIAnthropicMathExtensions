# Completed main integration

PR [#2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/2) merged on 2026-12-14 at 03:26:32 UTC as `7128a410ccfd9c31536ae1d9ff149e34763ca209`. The exact reviewed head was `a5f301f7207c103d8a4a829f4367bae795c90aec`; the prior main was `c1cc4ed2175f0a132aceaeaaf729dcab3da87dc0`. Both remain parents/ancestors. No branch was deleted or force-pushed.

## Completed verification

[Research coordination](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49203527258) and [Check research](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49203527261) completed successfully before merging. The latter rebuilt the project from a clean checkout, audited compiled theorem types and axioms, performed fresh replay, ran all 140 unit tests and 13 numerical suites, checked the theorem index and release hashes, and rebuilt all 13 manuscripts. Only the pinned Mathlib dependency cache was used; no prior project object was reused in the hosted run.

GitHub tested preview merge `b7639ce27f7669f04926e2e25c1b003bbc8969cd`. Its full tree, the reviewed head tree and the actual merge tree all equal `736e89cf546968f67207df487d2a2675f5e28dad`. The downloaded artifact digest was verified, all 83 proof-input hashes were compared against merged main, and the compiled record contains 650 declarations in 78 modules with only `Classical.choice`, `Quot.sound` and `propext`. The [hosted receipt](HOSTED_MERGE.json) and [durable evidence archive](checkpoints/root-650-hosted-evidence.tar.gz) preserve these observations separately from the earlier local evidence.

## Shared ownership and summaries

The broad main-integration reservation is complete and released. The [research overview](../../../docs/RESEARCH_RADAR.md) is the entry point for short results, active owners, source pins, reusable methods, failed approaches and explicit requests for help. New tasks create their own summary; a meaningful result or closing/handoff transition updates it. Read current source and fetch reservations before extending related work. A record is advisory and cannot observe unpublished work in another chat.

A follow-up literature note identifies the proposed quantum-variance transfer as a composition through the established Nussbaum–Szkoła spectral law; Li (2014), Lemma 3, already gives its mean and variance identities. A singular-state negative control explains the faithful-state assumption. The bridge remains uncompiled and carries no novelty or operational-rate claim.

## Remaining research

All 15 broad original targets still have an open component at the merged 650-declaration checkpoint. Later rational-approximation and nonleaf-transfer work belongs to separate isolated handoffs and is not silently counted in this release. Exact arithmetic attainment, complete nonleaf sufficiency, physical success/fidelity flow, adaptive operation classes, field realization and limiting error arguments remain governed by their own acceptance criteria. The seven-site unrestricted capacity question stays with its active owner.

The earlier integration report, publication editions and verification receipts are preserved unchanged as historical records. No new scientific venue edition or independent human expert review is asserted. Mathematical and technical work: ChatGPT and the source-credited collaborating AI systems. Research direction and orchestration: Willy Nilsson.
