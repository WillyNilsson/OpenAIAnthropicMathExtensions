# Repetition and positive tensor norms: internal review record

14 December 2026. ChatGPT/Codex review under Willy Nilsson's direction.

## Decision and exact status

The manuscript is a proposed written proof, accompanied by separately identified Lean components. The central positive-operator Hilbert–Schmidt tensor theorem, the unrestricted-repetition deductions, the memory argument, the constructive type asymptotics and the separable Werner relative-entropy formula have not been independently reviewed by a human specialist or formalized end to end.

The [final adversarial audit](../research/quantum-publication/reviews/final_tensor_audit.md) independently rederived the uniform common-subset selection, covariance, purification/Gram indices and the order of asymptotic limits. It found no definite blocker requiring the stated claims to be weakened. That is an internal AI finding, not a correctness certificate. It supplements the earlier [tensor audit](../research/quantum-publication/reviews/Tensor_Audit.md), [memory review](../research/quantum-publication/reviews/memory_review.md) and [memory refinement](../research/quantum-publication/reviews/memory_refinement.md).

## Substantive changes for this public edition

The finite Werner proof now starts with actual normalized complex local vectors and their separable density-matrix convex hull. Swap expectations, vector reshaping, physical attaining vectors and the literal regrouped two-copy operator are explicit. The registry distinguishes that finite theorem from the still-written repetition and entropy deductions. The sequence rigidity theorem retains its quantified eventual upper-bound hypothesis.

The common-subset and Gram argument keeps all finite error terms before its limits. The type construction keeps bounded singleton columns to handle parity and exact support. The memory proof states its rotated recovery order, invariant resolvent and spectral pinching; numerical agreement is not substituted for those proofs.

## Literature and novelty

The manuscript acknowledges Montanaro's universal half-exponent question, Lancien–Winter's dimension-independent CEMI question, existing antisymmetric one-/two-copy calculations, the established PPT Werner relative-entropy formula, and Wang's dated common-reference precursor. It separates the separable-state comparison set from separable measurements and from the PPT comparison set.

This final search added Dilley, Chang, Larson and Chitambar, [arXiv:2503.23247v3](https://arxiv.org/abs/2503.23247v3), [PRA 112, 032425 (2025)](https://doi.org/10.1103/4ct9-2xhs). Their ordinary product-overlap quantity and real-vector restriction differ from the present complex Hilbert–Schmidt optimization. Their examples are relevant benchmarks. The general proposed theorem was not found in the searched primary sources; priority remains unresolved.

## Falsification evidence

The earlier finite checks covered 168 covariance instances and 36 Gram contractions. The new [Gram diagnostic](../research/quantum-publication/diagnostics/final_tensor_gram.py) covers 36 complex cases with nonempty complements, heterogeneous dimensions and nonadjacent blocks. It produces non-Hermitian residual local matrices, agrees within 3.34e-15, and detects deliberate conjugation errors as large as 0.0727. The [type diagnostic](../research/quantum-publication/diagnostics/final_type_diagnostics.py) evaluates exact count-law sums through n=512, including boundary target supports, and detects the support failure caused by deleting singleton columns.

The [targeted optimizer search](../research/quantum-publication/diagnostics/final_tensor_diagnostics.py) found no candidate violation in 14 multipartite positive-tensor cases or nine higher-copy Werner benchmarks and detected the real-field negative control. Optimizer outputs are numerical lower bounds, not global optimality certificates. All recorded diagnostic outputs are in the supplementary `verification/` directory. They are separate from the root standard-library diagnostic gate.

## Provenance and next review target

The exact pre-integration package is retained in [PROVENANCE.json](../research/quantum-publication/PROVENANCE.json). Its independent Lean build and original theorem counts are not added to the root build count. This task began from repository commit `d46a1f3f0434c0e4d12136185bb63db344d99f40`. Current compiled theorem types and exact assumptions are generated in [the theorem registry](../docs/theorems.md).

The highest-value remaining mathematical review is of the uniform Ramsey/Gram estimate and its limiting argument, followed by the independent memory/resolvent argument. Full formalization requires those actual constructions, not additional scalar consequences.
