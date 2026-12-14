# Schmidt representation from an actual coefficient matrix

## Work status

The seven public declarations in this isolated module have passed strict compilation and a compiled-environment axiom/type audit. The module follows the purification and instrument-refinement checkpoint. It is ready for supervisor integration; a fresh replay of the combined project remains a release gate. It was not included in the supervisor's earlier completed-theorem count.

## Exact proved result

For every finite square complex coefficient matrix M on a common local alphabet D, construct two orthonormal local bases and the nonnegative square roots of the actual eigenvalues of M* M, with exact coefficient reconstruction. Zero singular values and the zero matrix are included. For a normalized arbitrary vector on D x D, derive normalized Schmidt data. A family of such normalized vectors uses the same full index D for every outcome.

## Construction and reuse

Use the pinned mathlib spectral theorem for M* M. If U is its eigenvector unitary, the columns of M U have Gram matrix diag(lambda). The support-normalizer theorem from PurificationTransport divides the occupied columns by sqrt(lambda). Extend that partially orthonormal family on zero-eigenvalue columns with mathlib's proved finite orthonormal-basis extension theorem. Reconstruction gives M = L diag(sqrt(lambda)) U*. The right coefficient basis is the complex conjugate of U.

This is a formalization of standard finite-dimensional Schmidt representation, with no originality claim. It supplies the missing existence of the data used in the existing finite graph-entropy score proof. The actual matrix, rather than a hypothesized decomposition, is the input.

## Boundaries

The local alphabets in this target are the same finite type D. Padding unequal local alphabets, equivalence with a separately defined intrinsic von Neumann entropy functional, adaptive LOCC reduction and asymptotic operational results are separate obligations. The theorem does not assert sorted coefficients or a minimal-rank index. An existence theorem for a Schmidt representation must not by itself close the finite adaptive-LOCC flow theorem.

## Checked evidence

Source: `Extensions/SchmidtRepresentation.lean`.

Source SHA-256: `df646c80460a69534fa3efd9678698de93b935917eff93e4a542dd5167d59ca4`.

On 2026-12-14, the pinned Lean 4.33.1 toolchain accepted the actual source with `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Extensions/SchmidtRepresentation.olean Extensions/SchmidtRepresentation.lean`, exit 0. No dependency or toolchain change was made.

A separate audit imported that emitted object, inspected every declaration in the new module, rejected local axioms and any dependency beyond `propext`, `Classical.choice` and `Quot.sound`, and printed the actual theorem types. It exited 0 with `TOTAL 7`; all seven public theorems use only those standard axioms. The public declarations are `weight_nonnegative`, `rotated_gram`, `rotated_purifies`, `complete_columns`, `decomposition`, `normalized_vector` and `ensemble` in namespace `Extensions.SchmidtRepresentation`.

A separate ChatGPT workstream performed a source-level conceptual review of the support completion, both orthonormal bases, conjugation, exact reconstruction and normalization. This is AI review, not independent human expert review. The strict compile and compiled axiom audit do not replace the supervisor's subsequent combined replay and exact manuscript-claim comparison.

## Credit and integration

Mathematical formalization and technical work: OpenAI ChatGPT. Research direction and orchestration: Willy Nilsson. The parent supervisor owns registry, manuscript and aggregate-evidence integration. This module remains isolated until those integration gates complete.
