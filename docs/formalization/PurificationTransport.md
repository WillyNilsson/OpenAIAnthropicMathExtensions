# Purification-independent helper instruments

## Question and exact result

Can the finite ensemble optimum be realized on the actual helper system when a diagonal state is supplied with an arbitrary finite purification rather than the canonical one?

`Extensions/PurificationTransport.lean` constructs a complete scalar-output Kraus instrument from the actual coefficient array `psi : E -> H -> C` and the equality of its reduced density with `diag(p)`. The terminal and helper dimensions may differ. Zero source probabilities and zero ensemble weights are allowed. The module does not assume a unitary equivalence of purifications.

## Construction

Normalize each nonzero row of the purification by the square root of its probability. The resulting matrix U has Gram matrix equal to the source-support projection. Therefore P = U U* is a projection on the actual helper space. Transport the existing canonical instrument through U*, then add the rows of I-P as completion outcomes. Those extra outcomes have exactly zero branch vector on the physical input. The original prescribed vectors and Born probabilities are unchanged.

Conversely, completeness gives the original reduced density after summing the outcome branches. This establishes equivalence between actual realization on this helper and the all-entry ensemble identity. For normalized pure ensemble vectors the declared weights equal the actual Born probabilities and the total output mass is one.

The physical-score theorem composes this equivalence with the existing graph-entropy optimum. Its score definition still carries explicit finite Schmidt data. The separate Schmidt representation obligation, unequal local-alphabet padding, adaptive LOCC and asymptotic rates are not discharged by purification transport.

## Reuse and relation to existing work

This is a finite-dimensional formalization of the purification/ensemble correspondence cited in the graph manuscript under Hughston--Jozsa--Wootters. It is not a new originality claim. The normalized-support construction and explicit complement completion can be reused for finite instruments with singular input states. It complements the concurrent two-qubit ensemble optimum without replacing its source or proof.

## Verification and ownership

Mathematical formalization and technical work: OpenAI ChatGPT. Research direction and orchestration: Willy Nilsson. This isolated branch owns only the two instrument modules, their correspondence notes and its task record. The supervisor owns registry, manuscript and aggregate-audit integration.

Strict local compilation passed with Lean 4.33.1, the unchanged dependency pins, `autoImplicit=false` and warnings as errors. The compiled object was emitted. Source SHA-256: `5f74438df953d3368d977ead1ebeebc9a85805ecd57043d82e6b71c020d1b9f2`. This module contains 19 public theorems. The independent physical axiom scan and kernel replay have not been run in this worktree; the supervisor's compiled union audit and fresh aggregate replay remain the release gates. Source declarations must not be marked completed in the central registry until those gates pass.

A separate ChatGPT workstream checked the conjugation convention, support projection, complementary Kraus completion and the exact operational scope, finding no conceptual defect. This is AI conceptual review, distinct from compilation, kernel replay and independent human expert review.
