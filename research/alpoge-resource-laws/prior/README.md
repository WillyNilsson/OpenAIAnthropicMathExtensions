# Alpöge Research Project

Research checkpoint: **15 December 2026**. Direction: **Willy Nilsson**. Investigation, derivations, software and downstream formalizations: **ChatGPT**.

Original mathematics: **Levent Alpöge, the anonymous collaborator and Claude**. Independent original-proof verification: **Andrew Sutherland**. Sources and mathematical predecessors are cited in the report and notes.

## Start here

- `Alpoge_Research_Report_2026-12-15.md` explains the strongest findings, statement correspondence, common proof engine, scientific consequences, new derivations and remaining work.
- `STATEMENT_CATALOG.md` lists all 41 published statements with links and separate local semantic-audit status.
- `notes/core_dependency_map.md` traces actual source-level theorem applications connecting the common tensor obstruction to abc and ERH.
- `REPRODUCE.md` restores the searchable metadata index and explains experiment and Lean reproduction.
- `RESEARCH_QUEUE.md` identifies the next substantial tasks and preserves unsuccessful approaches.
- `data/claims_ledger.json` separates observed facts, external verification, locally compiled conditional implications, written derivations and open questions.

## What this checkpoint contains

The compressed metadata index covers 100,481 original Lean files, 288,122 imports and 1,132,730 lightweight declaration records. The verified-target closures independently reconcile to 100,327 modules and 14,577,554 lines across 15 projects. These are source-navigation and counting results, not a local rerun of the original kernel checks.

Two independently written Lean files contain downstream arithmetic implications and inequality-transfer lemmas. They compiled under the toolchain recorded in their receipts. Their explicit hypotheses remain visible; the original Lean proof has not been linked into the same build.

Other completed products include a written general-modulus rank bound, an extension to bounded real cyclic tensors, a compiler from rational affine dynamics with polynomial observations to integer recurrences, an exact symbolic tower-bound optimizer, and focused reviews of consequences for Anderson Hamiltonians and entropy-limited mixing.

## Contents

| Directory or file | Purpose |
|---|---|
| `notes/` | Statement audits, proof reconstructions, full written derivations, independent in-team reviews and literature comparisons |
| `scripts/` | Archive acquisition, static indexing, metadata restoration, catalogue reconciliation, queries and exact bound calculations |
| `data/` | Archive/file hashes, module and declaration metadata, statement catalogue, audit annotations and verification receipts |
| `lean/EffectiveFermatCatalan.lean` | Explicit abc-to-Fermat–Catalan implication and elementary supporting lemmas |
| `extensions/EffectiveCancellation.lean` | Six real-inequality lemmas for effective moving-coefficient bounds |
| `extensions/orbit_to_recurrence.py` | Exact affine-orbit compiler and experiments |
| `experiments/erh_modular_rank/` | Exact rational checks for the written modular-rank theorem |
| `PACKAGE_MANIFEST.json` | SHA-256 values for the packaged files, excluding the manifest itself |

## Evidence and interpretation

The original authors' theorem proofs are not redistributed. The package includes identifiers, import information, hashes and source links so researchers can obtain the exact originals from the primary archive. No permissive license is inferred from public availability. See `RIGHTS_AND_ATTRIBUTION.md`.

An import edge is not necessarily a used theorem dependency. The declaration parser is for navigation and can require source confirmation. The manually inspected dependency map states its stronger evidence separately. Finite computations check implementations and examples; the general mathematical claims rely on their written proofs or recorded Lean compilations.

The new results are useful integrations and extensions. Historical novelty has not been established. In particular, classical abc consequences, moving-target methods, sparse-recovery linear algebra and the closely related OpenAI arithmetic tensor manuscript must receive their appropriate attribution.
