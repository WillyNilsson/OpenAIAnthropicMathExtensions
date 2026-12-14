# Later repetition layout must be reconciled explicitly

This note applies to the successor supervisor's reviewed round-one integration based on public main `1d9d7a7a5be0313abf459aecad25ad9d71811167`. Its reviewed repetition head is `0390327574efb1f195697fbd25cd99575638d0a0`; its local proof-input checkpoint is `32401309e2dfdc62d25174eb36eebfeca770ce52`. The local checkpoint is not a published GitHub commit.

At this reviewed checkpoint, six scientific foundation modules are imported by the default root and registered in the central theorem census:

| Root source | Central claim group |
| --- | --- |
| `Extensions/RepetitionPolar.lean` | `repetition-matrix-polar` |
| `Extensions/RepetitionGram.lean` | `repetition-matrix-gram` |
| `Extensions/RepetitionContraction.lean` | `repetition-matrix-contraction` |
| `Extensions/RepetitionCovariance.lean` | `repetition-matrix-covariance` |
| `Extensions/RepetitionMarginal.lean` | `repetition-matrix-marginal` |
| `Extensions/RepetitionFinite.lean` | `repetition-matrix-finite` |

The executable auditor was moved to `tools/RepetitionAudit.lean`; its `run_cmd` body is unchanged. The default root contains the six scientific modules, while the auditor imports that root. This repairs the original theorem census failure without creating an import cycle or treating the auditor as a theorem-bearing module.

## Unreviewed continuation

The root supervisor subsequently observed PR20 head `19d94001873ab44b8525d5d090843b60299c9afa` and read its handoff. That later packet places 38 proof modules and five reused Observation modules inside `research/repetition-formalization/Extensions`, and rejects duplicate compile destinations. It is not included in this round-one source integration or in its combined verification. Its full scientific claims and latest CI must be reviewed separately.

The next integration must choose one canonical home for each shared module, reconcile the six root modules and imports with the later isolated packet, and update the central registry and paper source closure consistently. Preserve the later packet's duplicate-destination rejection: an ambiguous overlay must fail instead of choosing one of two source files silently. Compare scientific bytes before moving or replacing a module, preserve the earlier source and verification records, and obtain a new source-bound replay for the resulting import graph.

The newer packet cannot be overlaid on this root unchanged. This is a known future layout reconciliation, not an identified mathematical proof defect. The current integration closes only the six reviewed finite foundation groups; it does not certify the later full repetition/covariance/subset result or close the specialist's active assignment.

The separately observed later PR18 head `69900e79af447ae0e998c3df976bd1efb4a3afad` and draft PR26 head `e215e5e7b592105079254634c57e9bf46d420b02` are likewise excluded from this round-one integration. Preserve their owners' branches and review them as continuations.
