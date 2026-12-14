# Independent bounded review of the latest quantum-memory checkpoint

## Decision and exact scope

**Written-source integration is prudent, with the existing explicit review limitations retained.** I found no concrete mathematical counterexample or fatal gap in the portions examined. This is a bounded independent AI reading, not a complete validation of four manuscripts, a human review, a Lean certificate, a novelty certificate, or an external-publication approval.

The reviewed PR18 head is `69900e79af447ae0e998c3df976bd1efb4a3afad` in [OpenAIAnthropicMathExtensions](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/69900e79af447ae0e998c3df976bd1efb4a3afad/research/quantum-memory). The brief identifies scientific source `92cbb3ac9bfc5b85501d9186b80a7fdb78a007ef`. A Git-object comparison confirms that every path under `research/quantum-memory` is unchanged between those two commits; only the brief differs in the comparison that included that brief. The separate source manifest records the exact Git blob, SHA256 and size of all four TeX/PDF/admission triples, their handoff, and the task, brief and AGENTS files. PDF bytes were hashed, not rebuilt or visually reviewed.

I read the coordination instructions and four-manuscript handoff, surveyed the companion abstracts, and concentrated on `boundary.tex`: the source model; Theorems 10 and 11 and their support test; Proposition 18; Theorem 22's phase simulation; and the seven-mode instance of Theorem 24. The complete proofs of the other three notes were outside this bounded review. Source line locations below refer only to this pinned TeX file.

## What the headline actually establishes

The most compelling candidate is the connection between the one-copy support test and Theorem 24's connected seven-mode example. Its claim is that two known designs can have the same priors and average density and asymptotically simulate the same phase-comparison experiments, yet have different blind-storage fidelity limits at a common assisted budget. The manuscript distinguishes the operational models, and the distinctions are essential:

| Feature | Model required by the examined argument |
| --- | --- |
| Compression target | A fixed finite-dimensional joint state with an inaccessible reference, or the specified classical-label special case; global squared fidelity of the joint product state |
| Assistance in Theorems 10/11/24 | Unlimited prior entanglement; effective message budget `D = J M²`, with `J` classical alphabet size and `M` transmitted quantum dimension |
| Source limit | Fixed source/support followed by growing block length; no uniform claim when the source or its support coalesces with block length |
| Phase comparison | Known design, noiseless ideal signals, stable unknown local frames, and adaptive classical requests for labels; the comparison permits replacement of requests |
| What is not the comparison task | Identifying which design produced an unknown ensemble, or encoding an independent sequence of hidden labels with the phase-query protocol |

These restrictions are present in the source model and theorem statements, rather than silently added by this review. In particular, the result should not be summarized as a finite-entanglement or unassisted memory theorem, a noisy phase equivalence, or a proof that the two designs are indistinguishable in every operational task. The budget `D` is a classical-equivalent communication resource under assistance, not the physical dimension of stored quantum memory. The brief's current limitation paragraph makes the main distinctions explicit.

## Support test and local fidelity coefficient

The general joint-source reduction and support test appear at lines 1721–1898. The proof first removes Koashi–Imoto redundancy, retaining an irreducible block decomposition and the algebra of block scalars. A nontrivial support-preserving direction means an operator outside that algebra whose action on the encoded side maps the joint support into itself. It need not be normal or self-adjoint. This matters: restricting the test to orthogonal projections would miss the explicit oblique projection in the counterexample.

I traced the one-copy quadratic-form converse and the perturbative achievability argument at lines 1899–2240. The examined steps address two important possible defects:

1. **Singular support leakage is included.** The no-jump operator can leave the original support at order `t`, producing kernel mass of order `t²`. The source keeps the term `g = tr((I-P)GωG*)` and obtains `Γ = tr(ω(PA₀P)²) + 4g`. Thus the root-fidelity expansion `1 - Γt²/8 + O(t³)` does not incorrectly apply a full-rank SLD formula while discarding kernel leakage. The displayed off-support SLD relation supplies precisely this extra term.
2. **The tensor converse is a quadratic-form comparison.** The one-copy bound is made uniform over operators before tensoring, so the application does not assume that a code's Kraus operators factor across copies. The support-complement penalty is finite for fixed accuracy, and the proof takes the accuracy limit after the block-length limit. I did not find an illicit interchange that would require a penalty uniform in an unbounded accuracy parameter.

For the smooth-support regime, the effective deficit solves `n h₂(a) = m`; at `m/(√n log₂ n) → b`, one has `a ~ 2b/√n`. Combining the source's local squared-fidelity exponent with this scaling yields the claimed `exp(-Γb²)`. The logarithm bases and factor of four are consistent in the examined derivation.

The achievability proof uses a placement/convex-splitting construction at lines 2065–2134. I checked the role of its marginal condition, domination bound and shared ports: weighted cross terms disappear after tracing unused ports, the required correction of the reference marginal is accounted for, and the local purification isometry leaves the inaccessible reference untouched. This construction consumes the unlimited prior entanglement allowed by the theorem. It would not establish the same bound under a fixed finite assistance budget.

For the hard-support regime, I traced the compact support gap, the stated spectral comparison and the displayed CLT/moderate-deviation scaling at lines 2241–2430. The local estimates are coherent, and the chosen exceptional-coordinate cutoffs have the stated scale separation. **I did not completely rederive the earlier rank/list bounds reused in this part of the proof.** Likewise, the flat-source construction at lines 2431–2572 has an explicit marginal correction, but the earlier mixture lemma used in its last fidelity estimate was not fully reaudited. Those dependencies remain important targets for a complete second reading.

## Phase simulation and request accounting

Theorem 22, lines 3600–3833, compares the request experiment with an `N`-copy qubit root mixture. I checked the forward gauge construction and the reverse calibration/count-fiber construction, with particular attention to uniformity and the request budget.

The forward simulation uses a single hidden phase root throughout the product supply, together with stable sampled local frames. Conditional on that root, unused qubits remain an available product supply, so adaptive classical choices do not require resampling the hidden phase or using extra oracle requests. The gauge on each requested edge is independent of the unknown phase after the shared root is introduced.

In the reverse direction, the source separates the regime `N/d² → 0`, where the experiment becomes close to a phase-independent one, from `d = O(√N)`. In the latter regime, calibration of order `N^(4/5)` consumes a vanishing fraction of requests. Its quoted ray-error scale leads to retained-state error of order `√N e² = O(N^(-3/10) log N)`, which vanishes. The reserved successes exceed the expected failures at the displayed scales. The conditional count comparison uses a bounded central window first and then lets that window grow; it does not assert a pointwise approximation on the entire lattice. Restoring the vanishing fraction of omitted calls is justified through shifted binomial amplitudes rather than literal cloning.

These checks support the stated noiseless, known-design, classically adaptive experiment interpretation. They do not validate a noisy analogue, coherent superposition of label requests, or all generalizations elsewhere in the notes. I did not complete a separate audit of every growing-dimension estimate used by the chain theorems preceding Theorem 22.

## Independent exact seven-mode check

The new check in `seven-mode-check.py` uses exact rational and Gaussian-rational SymPy arithmetic and imports no project proof code. At `d = 3` and phase `π/2`, it directly constructs the eleven rays of Theorem 24 and checks the following:

| Check | Both phases vary | Only the A phase varies |
| --- | ---: | ---: |
| Signal span | Dimension 7 | Dimension 7 |
| Overlap graph | Connected | Connected |
| Mean density | Identical in the two designs, and nonflat | Identical in the two designs, and nonflat |
| Dimension of the linear space of ray-preserving endomorphisms | 1 | 2 |

The explicit B-plus projection in the second design is idempotent, preserves every ray, and kills the connector. Thus it supplies the non-scalar direction claimed by the manuscript; the first design permits only scalar endomorphisms. This is an independent finite check of the central support distinction, not a proof of the asymptotic compression law.

Proposition 18's circuit argument, lines 2823–2920, supplies the conceptual link: a minimal linear dependence forces equal eigenvalues on its participating rays, and circuit-generated relations characterize when a raywise assignment extends to an endomorphism. The theorem carefully distinguishes overlap connectivity from connectivity of the linear-dependence circuits. The seven-mode calculation exercises that distinction directly.

Given the general boundary laws, the window `√n ≪ m ≪ √n log n` lies beyond the hard-support normal scale but below the smooth-support scale. The claimed limits of zero and one then follow for the respective designs. The finite check verifies the required support classification; the remaining dependence on the full boundary proofs is explicit.

## Prior art and limits of the priority assessment

The source acknowledges the relevant foundations. I verified the following comparisons against primary sources:

- [Koashi–Imoto, quant-ph/0101144](https://arxiv.org/abs/quant-ph/0101144): the classical/nonclassical/redundant decomposition and nondisturbing-operation structure are prior results. The candidate contribution is not the existence of that decomposition.
- [Khanian–Winter, 1912.08506](https://arxiv.org/abs/1912.08506): compression with a general correlated reference and its first-order qubit/entanglement tradeoff already exist. Thus “arbitrary joint quantum sources” alone is not a new scope claim; the proposed distinction concerns the shrinking-deficit scales and support classification.
- [Anshu–Devabathini–Jain, 1410.3031](https://arxiv.org/abs/1410.3031): convex splitting and entanglement-assisted message compression are established tools. The local placement argument and its application should continue to credit that foundation.
- [Chien–Waldron, 1312.5393](https://arxiv.org/abs/1312.5393) and [Oszmaniec–Brod–Galvão, 2109.10006](https://arxiv.org/abs/2109.10006): Bargmann/cycle invariants and their role in projective equivalence or operational tests are established. The particular storage/phase separation must be distinguished from those general invariant facts.

I could not retrieve the primary text of Kuroiwa's `2609.38328` through the official arXiv abstract, PDF or HTML endpoints during this review. The author's [Waterloo thesis-defense abstract](https://uwaterloo.ca/institute-for-quantum-computing/events/iqc-phd-thesis-defence-kohdai-kuroiwa) corroborates the broad blind-compression/strong-converse subject, but it cannot validate the exact Lemma 5 / equation (79) comparison used elsewhere in `boundary.tex`. I therefore make no independent determination of that precise comparison or of priority relative to that paper. The support-test section states a separate argument rather than importing that overlap bound; the broader manuscript's external dependencies still require their own check.

This was a targeted comparison, not an exhaustive literature search. No novelty claim is certified.

## Concrete correction and integration guidance

The exact brief's `build_scope` says “Rebuild and compare both PDFs with pinned Tectonic,” while its evidence paragraph, handoff and source manifest identify **four** manuscript/PDF pairs: boundary, frames, memory and limit. Change that phrase to **“all four PDFs.”** This is a coordination-text mismatch, not evidence that any existing build failed. No source or brief was changed in this review.

Integrate the exact written checkpoint with its current `written-proof` classification, original scientific ownership and admission limitations. Do not convert this bounded reading into a claim of complete independent verification. The remaining high-value review targets include the unexpanded rank/list and mixture dependencies, the chain's growing-size estimates, frames' full-Haar theorem, the optical extensions, and the companion general channel-limit proof. These were not independently settled here.

The original attribution remains: Willy Nilsson directed and orchestrated the research; ChatGPT/Codex produced the proofs, manuscripts and replay work, with the specific GPT-6.3 Astra and Claude Fable 5.2 contributions retained in the notes. The Crackpot Lab 005/006 team's previously supplied model, invariants and analyses remain credited as the source already records. This review contributes a separate adversarial reading and finite witness check only.
