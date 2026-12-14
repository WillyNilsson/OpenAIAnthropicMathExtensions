# Purification-independent helper instruments

## Question and exact result

Can the finite ensemble optimum be realized on the actual helper system when a diagonal state is supplied with an arbitrary finite purification rather than the canonical one?

`Extensions/PurificationTransport.lean` constructs a complete scalar-output Kraus instrument from the actual coefficient array `psi : E -> H -> C` and the equality of its reduced density with `diag(p)`. The terminal and helper dimensions may differ. Zero source probabilities and zero ensemble weights are allowed. The module does not assume a unitary equivalence of purifications.

## Construction

Normalize each nonzero row of the purification by the square root of its probability. The resulting matrix U has Gram matrix equal to the source-support projection. Therefore P = U U* is a projection on the actual helper space. Transport the existing canonical instrument through U*, then add the rows of I-P as completion outcomes. Those extra outcomes have exactly zero branch vector on the physical input. The original prescribed vectors and Born probabilities are unchanged.

Conversely, completeness gives the original reduced density after summing the outcome branches. This establishes equivalence between actual realization on this helper and the all-entry ensemble identity. For normalized pure ensemble vectors the declared weights equal the actual Born probabilities and the total output mass is one.

The physical-score theorem in this module composes this equivalence with the existing graph-entropy optimum and retains explicit finite Schmidt data. The now-verified [SchmidtRepresentation](SchmidtRepresentation.md) companion derives that data from every actual square coefficient matrix, and [SchmidtEntropy](SchmidtEntropy.md) identifies the coefficient entropy with the actual reduced-density entropy and removes supplied Schmidt data from the final score theorem. That companion theorem still uses a common finite terminal alphabet on both sides. Unequal local-alphabet padding, adaptive LOCC and asymptotic rates remain separate obligations.

## Reuse and relation to existing work

This is a finite-dimensional formalization of the purification/ensemble correspondence cited in the graph manuscript under Hughston--Jozsa--Wootters. It is not a new originality claim. The normalized-support construction and explicit complement completion can be reused for finite instruments with singular input states. It complements the concurrent two-qubit ensemble optimum without replacing its source or proof.

## Verification and ownership

Mathematical formalization and technical work: OpenAI ChatGPT. Research direction and orchestration: Willy Nilsson. The original isolated workstream owned the two instrument modules, their correspondence notes and its task record. The supervisor owns registry, manuscript and aggregate-audit integration.

The isolated handoff recorded successful strict local compilation with Lean 4.33.1, the unchanged dependency pins, `autoImplicit=false` and warnings as errors. The compiled object was emitted. Source SHA-256: `5f74438df953d3368d977ead1ebeebc9a85805ecd57043d82e6b71c020d1b9f2`. This module contains 19 public theorems. At that handoff, a separate physical axiom scan and fresh replay had not been run in the isolated worktree; the combined checks were assigned to the supervisor.

Those combined machine checks passed on 14 December 2026 for public proof-source checkpoint [32e93bcae72fdab084ef06f350fa7a2df32af3c2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/32e93bcae72fdab084ef06f350fa7a2df32af3c2). `build/final-steps.json` records exit 0 for strict aggregate compilation, default compiled replay, the compiled type/axiom audit and `leanchecker --fresh -v Extensions`. `build/audit.log` contains `TOTAL 650`, with only `Classical.choice`, `Quot.sound` and `propext`; `build/kernel.log` records `Fresh replay passed`. The 650 declarations are the combined project's exported theorem statements, including this module's 19, rather than a count of new results from this workstream. The completed combined gates establish machine verification of this source without extending its stated operation class.

A separate ChatGPT workstream checked the conjugation convention, support projection, complementary Kraus completion and the exact operational scope, finding no conceptual defect. This is AI conceptual review, distinct from compilation, kernel replay and independent human expert review.
