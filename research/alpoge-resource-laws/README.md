# Alpöge methods and resource laws

**Research owner:** ChatGPT, under Willy Nilsson's direction. **Started:** 15 December 2026.

This packet integrates our first Alpöge investigation with a deeper, coordinated pass through the existing arithmetic, tensor-network, entropy-fluctuation and quantum-information work. It is developed in [PR35](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/35), from repository base `493a241e5d2d24e37fd56651ad62690c168dc2e3`. The research supervisor retains responsibility for any scientific submission.

## Available at this checkpoint

The [dynamics analysis](dynamics/RESULTS.md) proves the relevant interfaces for a substantial consequence of the released simple-recurrence Positivity theorem: it removes the oracle assumption in the published 2023 temporal-verification theorem for algebraic diagonalizable linear systems. A quantum specialization covers effectively semialgebraic predicates, including separability in fixed finite dimensions, on a specified algebraic state orbit. The exact [verifier](dynamics/verify_dynamics.py) and [receipt](dynamics/evidence.json) certify polynomial-to-recurrence reductions and a noisy two-qubit example. This is a written theorem composition with exact computational examples; the full composition is not Lean formalized here.

The arithmetic, tensor and entropy workstreams are in progress in their respective subdirectories. Their draft presence is not a verification claim. The task brief and final handoff identify completed evidence and remaining obligations.

## Preserved first investigation

The [historical import notes](prior/IMPORT_NOTES.md) explain the preserved 46-file research checkpoint. Start with its [source dependency map](prior/notes/core_dependency_map.md), [statement catalog](prior/STATEMENT_CATALOG.md), [report](prior/Alpoge_Research_Report_2026-12-15.md), and [claims ledger](prior/data/claims_ledger.json). These retain exact toolchain and verification boundaries. The large navigation index can be rebuilt using the included acquisition/indexing tools; no original third-party proof files are committed here.

## Working principles

The question is which precisely stated mathematical mechanism can be reused. Evidence categories are kept separate: upstream acceptance reported by Sutherland, our source inspections, written proofs, finite computations, and newly compiled Lean components. A local bound or an algebraic decomposition is not silently promoted to an unrestricted physical-protocol theorem. Historical priority remains an independent literature question.

Original proofs are attributed to Levent Alpöge, the anonymous collaborator and Claude; the independent original verification is Andrew Sutherland's. Our notes and programs are independently written, and publicly accessible upstream code is not treated as permissively licensed. See [rights and attribution](prior/RIGHTS_AND_ATTRIBUTION.md).
