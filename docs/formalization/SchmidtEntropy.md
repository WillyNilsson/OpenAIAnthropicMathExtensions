# Intrinsic entropy of actual finite branch densities

## Work status

The 13 public declarations in this module passed strict isolated compilation and a compiled-environment axiom/type audit, then passed the supervisor's combined root verification and fresh replay on 14 December 2026. They are included in the 650 exported theorem statements audited at public proof-source checkpoint `32e93bcae72fdab084ef06f350fa7a2df32af3c2`. This target composes the separately checked Schmidt representation with actual density spectra; its isolated receipt is preserved below.

## Exact proved result

The actual left reduced density of a bipartite coefficient vector is its matrix product M M*, which is proved equal to the existing partial-trace definition. Positivity and the exact trace identity are proved, so a normalized vector gives a positive density with trace one.

Spectral entropy is defined by the characteristic-polynomial root multiset and proved, for a Hermitian matrix, to be exactly minus the sum of lambda log(lambda) over the actual real eigenvalues. The zero term is zero, using the existing real logarithm convention. On the proved positive normalized density, this is the finite spectral definition of von Neumann entropy.

For arbitrary finite local spaces and a finite Schmidt index, the entropy of an actual vector represented by orthonormal local columns and coefficients c equals the Shannon entropy of the probabilities |c| squared. The representation is used to prove an equality about the actual density, not to define the state's entropy. Zero coefficients and unequal local/Schmidt dimensions are included in this equality.

For the equal-local-alphabet score interface, the proved Schmidt existence theorem equates the score set of normalized actual vectors and complete helper instruments with the previous supplied-Schmidt score set. This equality is composed with the existing finite graph-entropy attained optimum. The resulting theorem has no supplied Schmidt data or assumed entropy representation as a premise. Its source is any finite purification of the specified normalized diagonal terminal density. The exact comparison set in the final statement is `StarGraph.costs`, the stable-set convex-hull entropy objective; the row/column price optimum is connected by the existing `StarFactor`/`StarGraph` bridge.

## Construction and reuse

The reduced density of L diag(c) R-transpose is L diag(|c| squared) L*, because the columns of R are orthonormal. The rectangular characteristic-polynomial identity for AB and BA differs only by powers of X. These contribute only zero roots; their entropy contribution vanishes. This identifies the intrinsic spectral entropy with the coefficient entropy without a dimension inequality or a nonzero-coefficient premise.

All required facts already occur in the exact pinned mathlib source: `Matrix.charpoly_mul_comm'`, `Matrix.IsHermitian.roots_charpoly_eq_eigenvalues`, and the polynomial root product identities. No dependency or toolchain change was made. This formalizes standard finite-dimensional spectral entropy and Schmidt invariance; no originality claim is made.

## Boundaries

The rectangular entropy identity is more general than the final actual-state score theorem, which still uses a common finite local alphabet D on both terminals. Unequal-alphabet padding of the final score theorem remains separate. The score interface quantifies normalized pure output vectors and exact complete helper realization, including null completion outcomes. It does not formalize arbitrary adaptive LOCC, comparison of mixed coarse-outcome objectives, or any asymptotic operational limit.

## Checked evidence

Source: `Extensions/SchmidtEntropy.lean`.

Source SHA-256: `5533add02a9725bbc64c02c00f79a3c86702ee6094eeddb8c3fc97eab748ffb9`.

On 2026-12-14, the pinned Lean 4.33.1 toolchain accepted the actual source with `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false -o .lake/build/lib/lean/Extensions/SchmidtEntropy.olean Extensions/SchmidtEntropy.lean`, exit 0. No dependency or toolchain change was made.

A separate audit imported that emitted object, inspected every declaration in the new module, rejected local axioms and any dependency beyond `propext`, `Classical.choice` and `Quot.sound`, and printed the actual theorem types. It exited 0 with `TOTAL 13`; all 13 public theorems use only those standard axioms. The public declarations are `spectral_entropy_eigenvalues`, `spectral_entropy_diagonal`, `spectral_entropy_mul_comm`, `density_positive`, `density_reduced`, `density_trace`, `density_normalized`, `ortho_gram`, `coefficient_synthesis`, `density_synthesis`, `synthesis_entropy`, `state_scores_eq` and `graph_entropy_assistance`, all in namespace `Extensions.SchmidtEntropy`.

The supervisor subsequently verified the combined project at public proof-source checkpoint [32e93bcae72fdab084ef06f350fa7a2df32af3c2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/32e93bcae72fdab084ef06f350fa7a2df32af3c2). `build/final-steps.json` records exit 0 for this module's strict compilation with `autoImplicit=false` and warnings as errors, strict aggregate compilation, default compiled replay, the compiled type/axiom audit and `leanchecker --fresh -v Extensions`. `build/audit.log` reports `TOTAL 650` exported theorem statements, including these 13, with only `Classical.choice`, `Quot.sound` and `propext`; `build/kernel.log` records `Fresh replay passed`. These completed combined machine checks preserve the exact scope above; they do not upgrade the separate adaptive, mixed-objective or asymptotic claims.

## Review and credit

A separate ChatGPT workstream reviewed the transpose/conjugation convention, zero-root argument, actual density positivity/trace and exact score correspondence, finding no conceptual defect. This is AI source review. It is distinct from the completed machine checks and from independent human expert review, which is not claimed.

Mathematical formalization and technical work: OpenAI ChatGPT. Research direction and orchestration: Willy Nilsson. The supervisor owns shared registries, manuscript correspondence and aggregate release evidence. The source at the checked hash above is included in the combined proof-source checkpoint.
