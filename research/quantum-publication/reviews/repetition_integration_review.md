# Repetition repository integration review

**Date:** 14 December 2026. **Reviewer:** ChatGPT/Codex, internal AI review. This is a bounded, read-only integration review; it does not repeat the analytic audit, claim independent human review, or certify a repository build that was not run here.

## Result

The complete source `work/lean_release/src/WernerQuantum.lean` corresponds to the physical finite two-column optimization used in Lemma `werner:two` of `work/public_repo/notes/repetition.tex`. It goes materially beyond the previously checked scalar optimization. No mismatch between the actual matrices, laboratory partition, admissible complex vectors, physical endpoint constructions, and finite value formula was found.

One concrete wording correction is required in the registry: the attainable two-column law set is a **compact convex set**, not in general a polytope. In `repetition-type-law.scope`, replace “actual attainable pair-law polytope” by “actual attainable pair-law set”. The manuscript itself does not make the polytope assertion.

The repository was still integrating the new module during this review. The old verification paragraph and old claim list should be updated as described below before their final evidence/build snapshot. These are integration requirements, not additional mathematical gaps.

## Exact finite correspondence

In the following table, names are **source-release names** in namespace `WernerQuantum`. An imported repository version should be named `Extensions.WernerQuantum`; its successful root compilation and audit are separate evidence and must not be inferred merely from the source-release audit.

| Paper object or step | Source theorem or definition | Scope |
|---|---|---|
| Arbitrary complex local two-column vectors | `reshape`, `reshape_normSq`, `productVector` | The coefficient-matrix model is equivalent to all vectors on `D × D`; it imposes no reality or within-laboratory product restriction. |
| Regrouped tensor product of `A I − B F` | `columnTensor`, `oneColumnScore`, `twoColumnScore`, `twoColumnScore_expansion` | Literal Kronecker product followed by the displayed laboratory regrouping. |
| Actual swap expectations | `swapFirst_contraction`, `swapSecond_contraction`, `swapBoth_contraction`, `score_expansion` | The scalar objective is derived from the matrix expectation. Normalization factors are retained before specializing. |
| Constraints on the overlap variables | `overlap_le_one`, `marginalOne_lower`, `marginalTwo_lower` | Derived for the actual coefficient matrices; no externally assumed scalar-feasibility bridge remains. |
| Physical endpoint states | `score_productLetters`, `score_maximallyEntangled` and normalization lemmas | Distinct letters attain `A²`; identical local maximally entangled vectors attain `A² − 2AB/d + B²`. The latter vectors are entangled only between columns within a laboratory. |
| Exact finite product-vector maximum | `twoColumn_optimum` | Every finite index type with `d = card D ≥ 2`, all real `A,B ≥ 0`; maximum, not merely an upper bound or supremum. |
| Separable density-matrix maximum | `separableStates_density`, `separable_twoColumn_optimum` | `separableStates` is explicitly the real convex hull of normalized pure product density matrices. Positivity, unit trace, and extension of the expectation bound to mixtures are proved. |
| Positive tilted score and every real tilt | `oneColumnScore_tilted`, `tiltedScore_posSemidef`, `tilted_nonnegative_optimum`, `tilted_nonpositive_optimum`, `tilted_optimum` | Exact finite maximum for `Y(u)=P₊+exp(u)P₋`, including the value one for `u≤0`. |
| Known antisymmetric specialization | `antisymmetric_twoColumn_optimum` | Exact `(d−1)/(2d)` for every `d≥2`, correctly identified in the paper as a prior result. |

The final `tilted_optimum` formula is the quantity **before taking half its logarithm** in Lemma `werner:two`. The elementary conversion to the paper's `K_d(u)` expression is written rather than itself a registered Lean theorem. The module does not prove a two-copy-to-all-copy implication, the positive tensor theorem, the memory inequality, the constructive type law, symmetry reduction for relative entropy, or the regularized Werner entropy curve.

## Required final scope synchronization

The root's planned replacement of the verification paragraph should:

1. Add the physical `WernerQuantum` module and remove the now-stale assertion that all quantum swap identification and physical endpoint construction remain only written proofs.
2. State the finite score scope above, including arbitrary complex inputs, dimension at least two, the separable convex hull, and both signs of the tilt.
3. Keep the tensor, memory, type and regularized entropy arguments outside the Lean claim. Preserve the explicit asymptotic-upper-bound hypothesis of `RepetitionBridge.supermultiplicative_rigidity`.
4. Use root names `Extensions.WernerQuantum.*` and `Extensions.RepetitionBridge.*` for root evidence, while clearly identifying source-package names if retaining them in archive references.
5. Register the new finite physical claim and its root declarations, attach it to the repetition paper, and record its dependency where the Werner entropy claim currently says a finite Lean component exists. At the inspected snapshot the paper's claim list still had only the sequence and scalar components.
6. Re-run the repository's own source/evidence/PDF gates after those mutations. The root and source-release toolchain versions match Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; a matching version does not substitute for the root audit.

## Manuscript architecture and novelty language

The common preamble supplies the theorem environments; the note adds `remark` and resets their shared counter by section. Its appendix transition is compatible with that scheme. Static examination found 86 distinct labels, no duplicate labels, no unresolved `ref` or `eqref`, and all 13 citation keys resolved in both the inline bibliography and `papers/repetition.bib`. There is exactly one abstract, one inline bibliography, and no embedded end-document command, matching the assembly function's expected structure. The comparison figure is declared through the root's asset mapping.

The generated evidence appendix is inserted before the inline bibliography and takes declaration names/types from the current kernel audit. Its short printed names deliberately remove the `Extensions.` prefix; its source links and audit entries retain the root identity. That display convention should not be confused with the separate source-release namespace.

The revised Dilley paragraph distinguishes ordinary product-state support from the positive Hilbert–Schmidt tensor norm and preserves the complex-input qualification for real effects. The introduction acknowledges the known finite antisymmetric result, the different PPT Werner comparison set, Wang's direct precursor, and the lack of established priority. Lami is cited at Theorem 3 and Section VII. No new novelty overstatement or unresolved citation was found. The attribution and review statements say internal AI review and explicitly deny independent human review.

## Snapshot identifiers

The review inspected the following bytes; root edits after this snapshot are expected:

- Source `WernerQuantum.lean`: SHA-256 `b09268a1adb1fb2f24a394d62f5fa63ea56b79b4dc4b769d59eeac1a08423d30`.
- Root `notes/repetition.tex`: `f449d003109b3d27136f88bee7bfcaca5159e17d2e117edfdb78f3eb6831676b`.
- Root `research/registry.json`: `d8883de7d238897055c0d7524040d53b68cd32f4c064cb38c8789f90dd8352ab`.
- Root `papers/repetition.bib`: `85680e043757b46e185676acc79078e22d0ef0929e02898af508151177eb6a2a`.

No repository files were edited by this review. This memo is its sole deliverable.
