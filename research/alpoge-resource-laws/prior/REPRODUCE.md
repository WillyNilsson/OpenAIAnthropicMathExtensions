# Reproduce the research checkpoint

Run the commands below from the extracted package's root directory. Python scripts use the standard library except the orbit-to-recurrence and modular-rank experiments, which use SymPy. Original Alpöge–Anonymous–Claude source is not bundled.

## Restore and query the source-navigation metadata

The two compressed JSONL files contain module metadata, syntactic imports, and declaration locations. They are sufficient to restore the SQLite database without downloading any Lean source:

```bash
python3 scripts/restore_metadata_index.py
python3 scripts/query_corpus.py w357961.w026558 --project project-11 --database /tmp/alpoge_restored.sqlite
python3 scripts/query_corpus.py Statements.AbcInequalityRationalsProved --project project-11 --closure --database /tmp/alpoge_restored.sqlite
```

The default database is `/tmp/alpoge_restored.sqlite`, approximately 175 MiB. The restoration script refuses to overwrite an existing destination. To replace it deliberately:

```bash
python3 scripts/restore_metadata_index.py --database /tmp/alpoge_restored.sqlite --overwrite
```

Use `--metadata-dir PATH` to select another directory containing `modules.jsonl.gz` and `declarations.jsonl.gz`. Use `--database PATH` to select another output file. Always give the same database path to `query_corpus.py`; that script's older default points at the original acquisition cache.

The restoration was checked against the original index. Both have 100,481 module rows, 288,122 import rows, and 1,132,730 declaration rows, with identical table/index definitions. The core declaration lookup agrees, and the abc target's entire sorted import closure agrees: 2,511 modules and 324,565 lines. The receipt is `data/metadata_restore_verification.json`.

This is a navigation index. Its import closures are not elaborated constant dependencies, and its lightweight declaration parser does not verify semantics. The full-source inventory also includes files outside Sutherland's target closures, so its counts need not equal the public target-closure totals.

## Reproduce the finite experiments

```bash
python3 scripts/dyadic_cycle_transfer.py
python3 scripts/effective_abc_bound.py 2 3 7
python3 scripts/effective_abc_bound.py
```

The cycle script writes `data/dyadic_cycle_checks.json`; it checks finite exact rational reconstruction and rounding conventions, not the upstream lower-bound theorem. The bound utility prints exact symbolic bounds without evaluating enormous towers. With no signature it prints the documented examples.

For the rational affine-orbit and modular-rank experiments, the checkpoint used SymPy 1.14.0:

```bash
python3 -m pip install sympy==1.14.0
python3 extensions/orbit_to_recurrence.py
python3 experiments/erh_modular_rank/check_modular_rank.py
```

These write `extensions/orbit_recurrence_results.json` and `experiments/erh_modular_rank/modular_rank_checks.json`. They check finite recurrence certificates and exact determinant calculations; they do not run an exhaustive general Skolem decision procedure or prove a general theorem by finite sampling.

## Recheck our downstream Lean proofs

The two independently written downstream files were checked with:

- Lean `leanprover/lean4:v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.

With Git and elan available, use a fresh Mathlib checkout at that exact revision. Preserve the package location before changing directories:

```bash
export ALPOGE_PACKAGE="$PWD"
git clone --filter=blob:none https://github.com/leanprover-community/mathlib4 /tmp/alpoge_mathlib_check
git -C /tmp/alpoge_mathlib_check checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
cd /tmp/alpoge_mathlib_check
lake exe cache get
lake env lean "$ALPOGE_PACKAGE/lean/EffectiveFermatCatalan.lean"
lake env lean "$ALPOGE_PACKAGE/extensions/EffectiveCancellation.lean"
cd "$ALPOGE_PACKAGE"
```

The cache needs several gigabytes. The pinned checkout supplies its own Lean toolchain file. Successful runs print axiom reports containing `propext`, `Classical.choice`, and `Quot.sound` for the displayed theorems.

The existing logs and receipts are `lean/EffectiveFermatCatalan.log`, `data/fermat_catalan_verification.json`, `extensions/EffectiveCancellation.build.log`, and `extensions/extension_verification.json`. They record exact source hashes and verification scope. The abc corollaries take explicit abc as a hypothesis. The cancellation lemmas take a cancellation inequality as a hypothesis. A standard-axiom report does not remove these explicit assumptions.

## Optional: reacquire original source and rebuild its metadata

This step is unnecessary for metadata queries. It downloads the authors' original archives for inspection, verifies their SHA-256 values, and extracts them into a local cache. No permission to redistribute that source is inferred.

```bash
python3 scripts/acquire.py --cache /tmp/alpoge_primary_cache --out /tmp/alpoge_reindexed_metadata
cmp data/tarballs.sha256 /tmp/alpoge_reindexed_metadata/tarballs.sha256
python3 scripts/index_corpus.py --source /tmp/alpoge_primary_cache/Arithmetic --database /tmp/alpoge_primary_cache/corpus.sqlite --out /tmp/alpoge_reindexed_metadata
```

If the manifest comparison differs, investigate the source version before comparing results with this checkpoint. The indexer replaces the specified database; use a fresh path to retain an earlier index.

The original projects pin Lean **4.34.1** and Mathlib **`d13f23b723b8a846827a245b89c10fc7d3f11612`**. Those are different from the downstream proof environment above. **This research checkpoint did not replay the original proof kernels.** The upstream verification claims come from Sutherland's published checks. Acquiring, hashing, indexing, or restoring metadata does not reproduce those checks; their reproduction requires his published checker workflow and its resource requirements.
