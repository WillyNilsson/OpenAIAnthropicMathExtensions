# Quantum research publication package

This directory preserves the research recovered from the supplied Astra-era kit and records the additional proof, literature and formalization work performed under Willy Nilsson's direction on 14 December 2026. ChatGPT/Codex developed and reviewed the mathematics, formal proofs, text and code. No independent human proof audit or priority determination is claimed.

## Current manuscripts

| Stable ID | Current manuscript | Main question | Status |
|---|---|---|---|
| OAME-014 | [Two tests at a time](../../papers/repetition.pdf) · [editable source](../../notes/repetition.tex) · [review](../../reviews/repetition.md) | Positive tensor multiplicativity and separable quantum repetition | Proposed written general proof; actual finite Werner optimization and sequence components in Lean |
| OAME-015 | [PPT formation of dephased Bell states](../../papers/bell-formation.pdf) · [editable source](../../notes/bell-formation.tex) · [review](../../reviews/bell-formation.md) | Vanishing-error mixed-state formation cost | Proposed written asymptotic proof, with finite quantum matrix/channel components and exact certificates |
| OAME-016 | [A matrix envelope for PPT distillation](../../papers/ppt-distillation.pdf) · [editable source](../../notes/ppt-distillation.tex) · [review](../../reviews/ppt-distillation.md) | General computability in fixed finite dimension | Written analytic and operational proof proposal; central claims are not end-to-end Lean theorems |

The source of proof status is [research/registry.json](../registry.json). [The generated theorem index](../../docs/theorems.md) prints actual Lean types, not summaries inferred from theorem names. [Admissions](../admissions) explain why these questions merit separate manuscripts. [The formalization queue](../../docs/FORMALIZATION.md) keeps the missing central dependencies open.

## What this edition adds

The finite Werner argument is now connected to the quantum model. Its score is the literal regrouped tensor-product matrix, its inputs are arbitrary complex vectors within each laboratory, its feasible mixed states form the convex hull of normalized pure product density matrices, and explicit physical vectors attain both branches. The final theorem covers every real tilt. See [WernerQuantum](../../Extensions/WernerQuantum.lean) and the [scope ledger](reviews/werner_quantum_scope.md).

The Bell formation development adds actual equal-word embedding and off-support completion matrices, their positivity and trace formulas, both partial-transpose domination inequalities, rank-budget domination, and the finite dilution/channel construction. The exact public theorem scopes are registered separately from the still-written Fourier reduction, converse/trace-norm optimization and asymptotic analytic argument.

A final [adversarial tensor review](reviews/final_tensor_audit.md) rechecked the uniform common-subset argument, nonempty-complement Gram indices, limit ordering and constructive type/parity step. It found no definite blocker and added the Dilley–Chang–Larson–Chitambar 2025 paper to the primary-source comparison. The [integration review](reviews/repetition_integration_review.md) independently checked the finite physical Werner semantics and corrected an overstrong registry description of the pair-law set as a polytope.

## Reproduce the root edition

Run the repository's existing release sequence from its root:

```bash
python3 -I -S -B verify.py
bash tools/lean-ci.sh
python3 tools/diagnostics.py
python3 tools/evidence.py
python3 tools/coordination.py dashboard --check
python3 tools/papers.py --check
bash tools/pdf-ci.sh
python3 -m unittest discover -s tests -v
python3 tools/references.py
```

The root Lean project pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, rejects implicit undeclared variables and warnings, audits the entire owned declaration set for additional axioms, and replays from a fresh imported environment. Its result is separate from the archived standalone project's result.

The new root diagnostic, [bell-formation.py](../../diagnostics/bell-formation.py), uses only the Python standard library. It checks the 40 original finite primal/dual vectors using exact fractions, an independently built Krawtchouk matrix and rigorous rational bounds on pi. It also checks 114 completion-block cases. The data are [coin-certs.json](coin-certs.json). The generated n=64 error table and the exact-preparation threshold are regression inputs in [research/expected.json](../expected.json). Existing numerical results were preserved unchanged during integration.

The manuscript generator copies the cited figures beside both assembled and published sources and includes their exact source and hash in the release manifest. The three public PDFs and their TeX, BibTeX and metadata files are built by the same pipeline as the existing repository papers.

## Optional diagnostic searches

These finite floating-point checks are additional falsification attempts. They do not prove the tensor theorem or global optimizer bounds and are not counted as root Lean evidence.

```bash
python3 research/quantum-publication/diagnostics/final_tensor_gram.py
python3 research/quantum-publication/diagnostics/final_type_diagnostics.py
python3 research/quantum-publication/diagnostics/final_tensor_diagnostics.py
```

The scripts write a new JSON result beside themselves. The recorded runs are retained in [verification](verification). They use NumPy; the type diagnostic also uses SciPy. `threadpoolctl`, when installed, limits numerical-library threads but does not alter the mathematical algorithm. The source archive specifies the earlier scientific Python environment and replay procedure.

The new Gram tests include nonempty complements and deliberately wrong conjugation. The type test includes parity-extreme laws and boundary supports, and a negative control omitting necessary singleton columns. Optimizer searches return numerical lower bounds; failure to find a counterexample is not a proof.

## Immutable preceding package

[Research_Publication_Package_2026-12-14.zip](archive/Research_Publication_Package_2026-12-14.zip) is the complete, byte-preserved pre-integration package. It includes the original supplied kit, its other research directions, the earlier revised manuscripts, all original Lean modules, replay scripts, finite certificates, figures, literature notes and verification logs. Its SHA-256 is:

```text
3ba791d9ce9966d049b7e5c9cc0652455986d4c323fde77d9be53da32f01a3a6
```

[PROVENANCE.json](PROVENANCE.json) records the source-input and archive hashes. The archive's [claim inventory](archive/Claim_Registry.json), [proof map](archive/Proof_Map.md) and [publication-readiness assessment](archive/Publication_Readiness.md) preserve the status of the broader 25-family research programme. Inclusion in the archive does not promote every exploratory result to a publishable theorem.

The older archive's 851 named Lean declarations belong to its own project and count definition. They are not added to the current root project's theorem count. Likewise, the focused pre-port Werner audit is preserved as provenance; the repository's renamed, combined source must pass its own release gates. Proof counts measure source structure, not the percentage of a scientific argument that has been formalized.
