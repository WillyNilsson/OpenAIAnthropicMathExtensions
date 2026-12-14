# Supervisor integration: organization, corrections and formal interfaces

14 December 2026, Europe/Stockholm. Research direction and orchestration: Willy Nilsson. Mathematical formalization, implementation and editorial work in this pass: OpenAI ChatGPT, with separate delegated proof and review workstreams. Existing manuscripts retain their earlier ChatGPT/Codex/Claude contribution records.

## Release status

**Local integrated verification passed:** 467 exported theorem declarations in 56 proof modules, a complete compiled axiom audit and a fresh combined kernel replay. The 109-test suite passed, all thirteen numerical suites matched their tables, and all thirteen PDFs were freshly typeset with their references and release hashes checked. This pass adds 41 public theorems across three modules. The [formalization receipt](FORMALIZATION_EVIDENCE.json) records exact inputs, hashes and scope; the PR records the separate hosted clean-checkout run on the published head.

This pass extends [supervisor PR #2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/2). The public proof-source checkpoint is [`f4d69b3f452b3076ad7751a4fef406797318388c`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/f4d69b3f452b3076ad7751a4fef406797318388c); its proof inputs match the local combined build exactly. Generated release artifacts and final status records are committed afterward. It preserves current main through `234f86f39e462611e107a285548735833094d173`, including the concurrent graph-entropy theorem and original-appendix optimum. That baseline contains 426 exported theorem declarations in 53 local proof modules. Its additions belong to the concurrent research work; they are not counted as new supervisor proofs.

The dated files outside this `omega/` directory describe the earlier survey. Their historical source identities and observations remain intact. The current dashboards and this report describe the later integrated source.

## What changed in how work is organized

The central repository now has a stable catalog for its thirteen working manuscripts, an append-only ledger for nineteen observed certXiv editions, and a dependency-aware formalization queue. Existing paper slugs, namespaces and published paths are preserved. No new research article was created in this pass.

| Record | Purpose |
|---|---|
| [`AGENTS.md`](../../../AGENTS.md) | Required starting procedure for an agent, concurrent-work safeguards, naming rules, proof standards and release responsibilities. |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) | Concrete checklist for beginning work, strengthening a claim and opening a PR. |
| [`research/catalog.json`](../../../research/catalog.json) | Stable paper IDs, research questions, central claims and related repositories. |
| [`research/registry.json`](../../../research/registry.json) | Claim status, scope, dependencies and fully qualified formal names. |
| [`research/formalization.json`](../../../research/formalization.json) | Prioritized missing interfaces, acceptance conditions, intended result claims and remaining scope. |
| [`research/tasks/`](../../../research/tasks) | Owner, exact base, isolated branch, reserved paths, completion evidence and handoff. |
| [`research/publications.json`](../../../research/publications.json) | Immutable observed submitted editions and later dated observations. |
| [`docs/PORTFOLIO.md`](../../../docs/PORTFOLIO.md) and [`docs/FORMALIZATION.md`](../../../docs/FORMALIZATION.md) | Generated views of those records, checked for drift. |

New branches use `<role>/YYYY-MM-DD-<topic>`, with a recorded exception for pre-existing branches. New papers require an admission record explaining the scientific question, closest primary sources, relationship to existing work, attempted falsification, novelty and why the result warrants a separate article. An agent should usually strengthen an existing manuscript.

Before a task, `preflight --fetch` inspects current refs and reservations. Task creation requires a recent fetched receipt tied to the current source, rejects overlapping active path scopes and creates its record without overwriting an existing file. Before publication, a base-aware check compares immutable history and validates identities and reservations. The workflow uses the PR's actual base revision. A plain snapshot check is explicitly insufficient to test historical preservation.

The checks reject changed submitted editions, deleted historical observations, reassigned paper IDs, unadmitted new papers and new branches without task records. They also reject a completed proof target whose registered outputs differ from its intended result claims. Completing a component cannot hide an unrelated, still-unplanned central written theorem.

These are coordination controls, not a distributed lock or server-level access control. A remote task record cannot reveal another chat's unshared work. The public ruleset endpoint returned an empty list; classic branch-protection inspection was denied by integration permissions, so that protection status remains unknown. No branch protection, backup setting or other thread's working branch was changed.

## Corrections to manuscripts

The field paper retains the corrected distinction between positive capacity and the zero-capacity endpoint. At `B = 1`, identical rows force the output of a rational channel to be rational; the positive-capacity field-prescription theorem needs `B > 1`. The new formal results now establish the actual endpoint and common-output facts, while the general field construction remains written.

The coherent-tensor abstract now gives the actual remainder `O(1 + log K_N)`. Bounded `K_N` gives a bounded remainder, and `log K_N = o(log N)` is sufficient for identifying the displayed logarithmic coefficient. The flat-cost statement specifies the integral approximation regime, and the spatial Gaussian statement specifies a fixed interior score. These qualifications follow from the existing argument and do not claim a new asymptotic proof.

The dispersion paper now cites the refined fixed-capacity theorem in the step that requires the inverse-logarithmic coefficient. The previous cited estimate had insufficient precision. Its abstract also identifies Holevo capacity for classical-input/quantum-output ensembles and states the variance-gap claim as asymptotic.

The graph, laws and fields manuscripts now describe the added formal results and their remaining interfaces. Their regenerated evidence appendices use the exact corresponding claim groups. Nineteen selected pages across the five changed PDFs were rendered and visually inspected; all thirteen PDFs passed compiler-log inspection and the release-manifest check. A separate review found that the fields prose initially mentioned two results missing from its own claim map; both groups were added before release.

The [editorial review](EDITORIAL_REVIEW.md) records the source comparison and external criticisms. It distinguishes the older finite critical-demand example from the newer separate-helper reliable-rate theorem, which has a different operation class and remains a written operational argument. The exact previously submitted editions are preserved.

## New mathematical formalization

### Actual channel capacity and its zero endpoint

[`CapacityZero.lean`](../../../Extensions/CapacityZero.lean) adds eleven public theorems using the actual finite-channel information and capacity definitions. It proves attainment of the supremum, uniqueness of the output shared by all optimal inputs, and zero capacity exactly when all rows coincide. It proves zero joint information variance whenever the actual mutual information vanishes, and identifies the entire optimal variance set at zero capacity. A rational zero-capacity channel has a rational common output. The ordered interval predicate at `B = 1` is realized exactly by the interval `[0,0]`, including an explicit one-entry witness.

The proofs include inactive rows, zero transition entries and identically unused output columns. Support containment is derived where KL nonnegativity is used. This matters because the repository's real-valued logarithm and division are totalized: an arbitrary unsupported expression is not automatically a valid finite KL divergence.

These are formalizations of standard channel facts and a missing endpoint. They are not new originality claims. They do not prove the positive-capacity number-field prescription or the entire likelihood-polytope converse. The [correspondence note](../../../docs/formalization/CapacityZero.md) records exact hypotheses and manuscript locations.

### A physical helper instrument

[`HelperMeasurement.lean`](../../../Extensions/HelperMeasurement.lean) adds twenty-seven public theorems. For a finite ensemble reproducing a diagonal density at every matrix entry, it constructs actual scalar-output Kraus operators on the canonical purification. Auxiliary operators complete the identity on zero-support coordinates and have zero probability on the actual input. The output branches and Born probabilities equal the prescribed ensemble.

The explicit mixed-state update acts as identity on an arbitrary finite ancillary register. It preserves positivity, and summing all outcomes preserves trace. Thus the bridge includes physical instrument validity and the relationship between pure-vector and density-matrix descriptions.

For supplied finite Schmidt data, the physical score set equals the existing ensemble score set. Composing with the current `StarGraph` theorem identifies the attained physical optimum with the stable-set graph entropy on occupied cells. The source does not assume that every arbitrary vector has already been supplied with a formal Schmidt decomposition.

General Schmidt/SVD existence, padding unequal alphabets, arbitrary-purification equivalence, higher-rank-outcome refinement, adaptive LOCC and asymptotic rates remain separate obligations. See the [helper correspondence](../../../docs/formalization/HelperMeasurement.md).

### Positive-output channel optimality

[`ChannelOptimality.lean`](../../../Extensions/ChannelOptimality.lean) adds three public interfaces. A positive-reference certificate with row-divergence upper bounds and a supported attaining prior determines the actual capacity and every optimizer. Conversely, an actual optimum with positive output supplies the row bounds and the complete active-row characterization. Every strictly positive finite stochastic channel has a unique positive output satisfying that certificate, with attainment and positivity derived.

The argument reuses the graph development's generic one-sided derivative lemma, `StarFactor.right_max`. This is a shared optimization argument, without a claim of a new physical equivalence. General positivity on reachable columns when channel entries can vanish, rational-polytope vertices, the full likelihood-polytope converse and the field construction remain outside this result. The [correspondence note](../../../docs/formalization/ChannelOptimality.md) identifies the exact premises.

## Evidence and independent scrutiny

The final claim inventory contains 214 groups: 105 Lean, 26 partial, 78 written and 5 conditional. These groups are not weighted measures of mathematical completeness. Every exported public theorem must occur exactly once in the registry. The existing strict compilation and axiom audit remain authoritative. The new exporter writes a separate `build/claim-maps/<paper-key>.json` for every manuscript, containing its direct and dependent claims, exact compiled theorem types, hypotheses, axiom lists and source hashes. A written or partial parent retains its original status when a component becomes formal.

The release checklist requires preserving the selected map and completed build evidence with a scientific submission before the temporary Actions artifact expires. Separate upstream builds remain separately identified and do not silently discharge a hypothesis in the portable theorem type.

| Evidence class | Meaning in this pass |
|---|---|
| Machine verification | Actual strict Lean compilation, compiled axiom inspection and the stated replay mode. |
| Numerical reproduction | Recomputed finite examples and manuscript tables, without extrapolating them to a general theorem. |
| AI review | Separate source and manuscript inspection by another ChatGPT workstream. |
| Human expert review | No new independent human expert review is claimed. |

The [independent coordination review](COORDINATION_REVIEW.md) reproduced and helped repair concrete weaknesses in the first control implementation: Unicode history paths, symlink destinations, incomplete status accounting, stale remote reservations and admission bypasses. Its original receipt covers thirty-seven tests and eleven focused checks. A later bounded review inspected the final branch-reservation requirement and passed its additional regression test. The final tool and test hashes from that review are `41c6584995a752b6848ecacd96e36f2b7e14c7736502dc3d9fa7776308e7888d` and `709d07837e25a62a38ad33e34b1f5894809c17c0becf03188f885d0f7f486c0f` respectively.

All three proof modules received a separate conceptual review. The reviewer found no scope mismatch in the channel endpoint, finite helper composition or positive-output certificate. The review specifically checked that the sufficient certificate derives actual capacity, that point-prior mixtures are legal, and that the uniquely characterized object is the output distribution. The new claim key was standardized as `channel-positive-optimality` in the registry, paper lists and formalization target. Compiled evidence and AI review are recorded separately.

## Recovery and concurrent-work preservation

The backup was actually restored into a new empty bare repository. The published bundle and ref-list digests matched their checksum file; bundle verification and `git fsck --strict` succeeded; all fifty-seven recorded refs matched exactly after restoration. The [restore receipt](BACKUP_RESTORE.json) records the snapshot and hashes.

That snapshot captured main at `eb1facf817a080494f8f3664497a9b78714f9cf0` and predates the later graph and supervisor commits. The test verifies that captured recovery point, not future snapshots. The automatic three-hour backup system remains unchanged.

The supervisor integrated current main into its own branch twice, preserving the concurrent graph proof and the existing CI timeout repair. Child workstreams edited isolated, disjoint files. Shared registries, appendices and releases were integrated once by the supervisor. There was no force push, branch deletion, rewrite of a submitted edition or merge into another research thread's branch.

## Next scientifically useful work

The formalization queue keeps eighteen bounded targets with explicit intended outputs and limits. Three targets are closed by this pass; fifteen retain their own remaining proof or handoff obligations. The next physical targets are the missing Schmidt/purification/refinement interfaces and the finite operational flow theorem. Only after those are connected should the adaptive and asymptotic graph claims be promoted. For classical channels, the general zero-transition boundary and the rational-polytope and positive-capacity field constructions remain distinct projects.

Existing owner handoffs cover the seven-site capacity problem and the separate packing developments. The unrestricted vanishing-error seven-site capacity question remains open. This pass does not duplicate that exploratory work or convert a finite obstruction into an asymptotic impossibility claim.

The practical outcome is a single place to find a paper, its strongest actual claim, its submitted version, its formal statement, its current owner and its remaining gap. Future work should be selected from that map and close a meaningful interface before adding another manuscript.
