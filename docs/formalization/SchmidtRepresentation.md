# Schmidt representation from an actual coefficient matrix

## Work status

The seven public declarations in this module passed strict isolated compilation and a compiled-environment axiom/type audit, then passed the supervisor's combined root verification and fresh replay on 14 December 2026. They are included in the 650 exported theorem statements audited at public proof-source checkpoint `32e93bcae72fdab084ef06f350fa7a2df32af3c2`. The module follows the purification and instrument-refinement checkpoint; its isolated receipt is preserved below.

## Exact proved result

For every finite square complex coefficient matrix M on a common local alphabet D, construct two orthonormal local bases and the nonnegative square roots of the actual eigenvalues of M* M, with exact coefficient reconstruction. Zero singular values and the zero matrix are included. For a normalized arbitrary vector on D x D, derive normalized Schmidt data. A family of such normalized vectors uses the same full index D for every outcome.

## Construction and reuse

Use the pinned mathlib spectral theorem for M* M. If U is its eigenvector unitary, the columns of M U have Gram matrix diag(lambda). The support-normalizer theorem from PurificationTransport divides the occupied columns by sqrt(lambda). Extend that partially orthonormal family on zero-eigenvalue columns with mathlib's proved finite orthonormal-basis extension theorem. Reconstruction gives M = L diag(sqrt(lambda)) U*. The right coefficient basis is the complex conjugate of U.

This is a formalization of standard finite-dimensional Schmidt representation, with no originality claim. It supplies the missing existence of the data used in the existing finite graph-entropy score proof. The actual matrix, rather than a hypothesized decomposition, is the input.

## Boundaries

The local alphabets in this target are the same finite type D. The now-verified [SchmidtEntropy](SchmidtEntropy.md) companion identifies Schmidt coefficient entropy with the spectral entropy of the actual reduced density and composes this representation theorem with the attained finite pure-output helper optimum. Padding unequal local alphabets in that final score domain, adaptive LOCC reduction and asymptotic operational results remain separate obligations. The representation theorem does not assert sorted coefficients or a minimal-rank index, and these companions do not establish the finite adaptive-LOCC flow theorem.

## Checked evidence

Source: `Extensions/SchmidtRepresentation.lean`.

Source SHA-256: `df646c80460a69534fa3efd9678698de93b935917eff93e4a542dd5167d59ca4`.

On 2026-12-14, the pinned Lean 4.33.1 toolchain accepted the actual source with `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Extensions/SchmidtRepresentation.olean Extensions/SchmidtRepresentation.lean`, exit 0. No dependency or toolchain change was made.

A separate audit imported that emitted object, inspected every declaration in the new module, rejected local axioms and any dependency beyond `propext`, `Classical.choice` and `Quot.sound`, and printed the actual theorem types. It exited 0 with `TOTAL 7`; all seven public theorems use only those standard axioms. The public declarations are `weight_nonnegative`, `rotated_gram`, `rotated_purifies`, `complete_columns`, `decomposition`, `normalized_vector` and `ensemble` in namespace `Extensions.SchmidtRepresentation`.

The supervisor subsequently verified the combined project at public proof-source checkpoint [32e93bcae72fdab084ef06f350fa7a2df32af3c2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/32e93bcae72fdab084ef06f350fa7a2df32af3c2). `build/final-steps.json` records exit 0 for this module's strict compilation with `autoImplicit=false` and warnings as errors, strict aggregate compilation, default compiled replay, the compiled type/axiom audit and `leanchecker --fresh -v Extensions`. `build/audit.log` reports `TOTAL 650` exported theorem statements, including these seven, with only `Classical.choice`, `Quot.sound` and `propext`; `build/kernel.log` records `Fresh replay passed`. The isolated seven-declaration audit and the combined 650-declaration audit are distinct receipts, not counts of new scientific discoveries.

A separate ChatGPT workstream performed a source-level conceptual review of the support completion, both orthonormal bases, conjugation, exact reconstruction and normalization. This is AI review, distinct from the completed machine checks and from independent human expert review, which is not claimed. Manuscript correspondence remains limited to the exact representation and companion entropy statements.

## Credit and integration

Mathematical formalization and technical work: OpenAI ChatGPT. Research direction and orchestration: Willy Nilsson. The supervisor owns registry, manuscript and aggregate-evidence integration. This checked module and the intrinsic-entropy companion are included in the combined proof-source checkpoint above.
