# Historical first-pass import

These 46 files are the original completed research checkpoint, imported without changing their bytes. `HISTORICAL_IMPORT.json` records their original SHA-256 values. They include original explanatory notes, source metadata, algorithms, exact finite experiments, and our two downstream conditional Lean files with their historical build logs.

The archive's compressed `modules.jsonl.gz`, `declarations.jsonl.gz` and full file manifest are omitted from this Git repository because they are large and reproducible. Accordingly the first “restore metadata” command in the historical `REPRODUCE.md` needs those files regenerated or obtained from the first-pass package. To rebuild directly from the public originals, use the historical `scripts/acquire.py`, then `scripts/index_corpus.py`, with explicit output/cache paths, and query the resulting SQLite database with `scripts/query_corpus.py`. The SHA-256 archive manifest and prior verification receipts are retained. The copied scripts' default output locations are historical; prefer explicit paths for fresh output.

The old source-navigation metadata measured 100,481 original source files and 14,588,931 raw Lean lines. The independent verification's target closures contain 100,327 modules and 14,577,554 lines across 15 projects. These are different inventories, reconciled in `data/verification_closure_reconciliation.json`. Byte deduplication found 39,600 distinct source byte sequences, totaling 6,004,532 lines. This is not a count of unique mathematical ideas.

The original proofs pin Lean 4.34.1. Our first two downstream conditional files were compiled against Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; their premises remain explicit. They are historical separate-project evidence and are not inserted into this repository's current Lean 4.33.1 library. New formal work in this pass has its own source-bound verification and current repository-compatible pins.

No original Alpöge proof source, third-party compiled objects, or copies of research papers are included. The historical rights notice's request to choose a license does not grant any rights in the upstream collection. This import preserves attribution and does not alter any license applicable to other repository materials.

Some historical notes name promising questions that the new work now resolves or narrows. Read the parent packet's current README and handoff before selecting a task; historical status records have deliberately not been rewritten to imply later evidence existed earlier.
