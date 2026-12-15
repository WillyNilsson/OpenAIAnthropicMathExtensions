# Explicit round-three statement display

**Passed on 14 December 2026, after the complete primary verification passed.**
The guarded exporter ran from 21:26:23 to 21:26:32 UTC, exited zero, and produced
14 theorem rows and 43 definition rows. Its Lean display command took 5.494
seconds. This is a display of imported theorem types and definition bodies,
not a new mathematical proof or another fresh kernel replay. The separate
raw-body audit was running during this display and subsequently passed at
21:28:57 UTC.

The selection in `EXPLICIT_SELECTION.json` contains 14 consequential theorem
names and 43 definitions exposing their actual domains. The Lean tool is
`../tools/ExplicitStatementsRound3.lean`; its printer settings follow the
previous round's successful explicit exporter. Implicit arguments, universe
levels, full names, instances and coercion applications are exposed, with
notation disabled. Exact structural expression representations accompany the
ordinary and explicit renderings.

The definition glossary includes the supported finite relative-entropy cost
set and its infimum, the attained type maximum's physical domain, all actual
two-copy output laws and their variational costs, the Born record map, the
convex hull of normalized complex product densities, literal grouped copies,
the exact finite count law and the explicit Werner expressions. This prevents
the symbols `minCost` and `typeMaximum` from concealing the objects optimized.

The primary receipt reports successful strict compilation (367.631 seconds),
recursive declaration audit (11.778 seconds), and full fresh Lean-kernel replay
(789.540 seconds), finishing at 21:25:57 UTC. Its 185 proof/configuration inputs
and all local imported artifacts remained unchanged during the exporter.

The evidence archive is `verification/explicit-display/`, including the
original receipt, theorem/definition JSON, source and selection snapshots.
Large text logs may be stored as lossless compressed files with the archiver's
manifest; their original uncompressed hashes remain in the execution receipt.
The original execution output directory is
`/workspace/scratch/ec5bde2533fa/repetition-round3-explicit`.

## Reproduce only after the primary pass

For the current committed local freeze, run from the repository checkout:

```bash
python3 research/repetition-formalization/tools/run_explicit_round3.py \
  --verification /workspace/scratch/ec5bde2533fa/repetition-round3-verified \
  --proof-source-commit b3cbf8c33efd8517d0ff895ed010707eb30ad179 \
  --source-kind local-freeze \
  --output /workspace/scratch/ec5bde2533fa/repetition-round3-explicit-reproduction
```

Use a new output directory for any failed or interrupted attempt; preserve the
failed receipt/log. The proof source commit must be locally available. The
new display tool and selection are separately hashed and are not claimed to
have existed in the earlier proof freeze. The local-freeze label asserts no
public Git ancestry; the exact public-content binding is separate.

The runner requires all three primary stages to have passed their exact
commands, checks their logs, verifies both copies of every proof/configuration
input against the main receipt and declared source commit, rejects duplicate
destinations and requires the complete imported-local-module set. It hashes
all local imported `.olean*` files, including the primary auditor, and rechecks
their inventory and bytes after display. The dependency source pins, main
receipt, compiled theorem register, verifier/helper sources, tool, selection
and Lean executable are also guarded. Compiled external dependencies are not
claimed to be independently authenticated from source.

Every displayed theorem's module, name, ordinary statement and recursive axiom
list must match the primary compiled register exactly. The selected name sets
and printed totals must match exactly, and explicit/structural outputs may not
contain truncation ellipses. The output directory retains the exact tool and
selection, command/log, theorem JSON, definition JSON and a separate receipt.
The primary receipt and claims are never rewritten.

## Completed readability review

The actual output was read and compared with the scientific claims. The
findings are recorded in `EXPLICIT_OUTPUT_REVIEW.json`:

- `Fin (2*n)` is visible in the even Werner support/attainment rows,
  while the rate dual exposes `Fin 2`. With notation disabled, multiplication
  is printed as an explicit `HMul.hMul` application inside `Fin`.
- The bounded KL row exposes `minCost ... (Fin n) ...` on both sides. The
  type-law rows retain positivity, transpose equality, sub-POVM
  completeness, actual probability normalization and the occupied-effect
  nonzero hypothesis. Copy count `n` and the exact histogram/integrality
  quantifiers remain visible.
- The arbitrary-support type prefactor uses the positive support's size.
- The finite-cost body retains `Supports (iid r) Q`; the output set
  displays its actual Born image of the complex separable convex hull.
- The full physical pair-cost domain includes all physical `Q₂` and the
  average-marginal constraint, without a supplied symmetry/PSD premise on the
  arbitrary target pair law.
- The positive-pair optimizer is a conclusion of the theorem, and the
  count lower bound exposes its genuine probability and interior
  hypotheses rather than an assumed final estimate.
- The Werner limit rows concern the complete natural-number sequence;
  the sharpness row exposes an actual separable state and actual binary
  tail probability.

All 14 selected ordinary statement/module/name/axiom rows agree exactly with
the primary register. None of the explicit or structural renderings contains
a truncation ellipsis. The count theorem retains the three free universe
parameters `u_1`, `u_2`, `u_3`; the physical rows have no free universe parameters
but still expose their concrete universe levels. All recursive axiom lists
are contained in `propext`, `Classical.choice`, `Quot.sound`.

| Artifact | SHA-256 |
| --- | --- |
| Primary verification receipt | `f4b7eb7c5acd1ca9eeaf65bd90f47ccd92003fa62e29d7929fd76f93304f81f7` |
| Explicit display tool | `4ab4b0596d4b1973062e83fc62bfed5bc443c398ac6e3946ae324d8ec1e4c884` |
| Guarded display runner | `79403e766f1ff5cea1b692aaa586d6b4d191871aef814096a576c5386151f974` |
| Fixed selection | `750f8275bb2dc85014ae32560c0fbf6c9e8bb604d63f443c6412f836ec5909ba` |
| Theorem export | `fc3e2b8133f2ff653b910de5ff60c4bddb9b6b9e1a14864ad2d69d923476cab4` |
| Definition export | `604eb29b861a8edff101d30c12e1252a5364a99ea8557300eae5520a00997873` |
| Original text output | `6f78053371da8b6d2660af13ca4dad82bb11d6dd61bdcf7b2d167c8cc68e05f2` |
| Display receipt | `85d9a6f411387995ae7b99ac1e0c518579dc4c7c99eea90a5690c36e9c4e0167` |

The resulting execution receipt establishes successful display. Its success
does not establish novelty, independent human review or publication readiness.

## Subsequent raw-body result

The separate raw-body audit passed in 150.909 seconds, covering 182 local
modules, 6,366 unique roots (6,372 module-metadata occurrences), and 71,606
reachable declarations. Its axiom union is exactly `Classical.choice`,
`Quot.sound`, `propext`. Four partial declarations were included and counted;
the unsafe count was zero. Its primary-receipt digest is unchanged before and
after and equals the digest bound by this display. The raw receipt SHA-256 is
`975b51cbe2d80e87ea0985eccfc339055edf6600927076d7a7ca43b2e1a1657f`.
This is a separate executable body inspection; the primary receipt remains
the evidence for the completed source rebuild and kernel replay.
