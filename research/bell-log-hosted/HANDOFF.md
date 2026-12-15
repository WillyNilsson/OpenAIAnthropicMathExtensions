# Completed PR33 hosted verification

The completed hosted checks authenticate the logarithmic-potential continuation in [PR33](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/33). Mathematical and technical work is by ChatGPT under Willy Nilsson's direction and orchestration. The formalization branch remains fixed while this separate branch preserves the evidence.

## Exact source and checked revision

| Object | Exact identity |
| --- | --- |
| Scientific source | [be15a623302aa4eb348a74965cbf5e762896d5dc](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/be15a623302aa4eb348a74965cbf5e762896d5dc) |
| Frozen publication head | [9a2156a4db7e33416eca7f56d7f8d3e8cd8b7d4a](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/9a2156a4db7e33416eca7f56d7f8d3e8cd8b7d4a) |
| Actual Actions synthetic merge | 5da85d07d67e0f776a5c2fc04a866c2569a593e1 |
| Shared checked/publication tree | 9a7c79c638e36def73d0810071578854ece97125 |
| PR base | 2ccf5198eadbabfc7d170d11504700508098895c |
| Evidence branch | release/2026-12-14-bell-log-evidence |

The actual checkout is read from the authenticated toolchain log, then checked against its Git parents and tree. Its tree is exactly the publication-head tree. Every one of the 139 frozen proof inputs agrees at the scientific source, publication head and checked merge. The archive publication retains the checked merge as an additional Git parent so that the verified object remains reachable from the evidence history.

## Completed checks

Both [research verification](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49421970106) and [coordination](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49421970240) completed successfully. All three jobs and required steps passed: clean strict compilation, ordinary replay, compiled statement/transitive-axiom audit, fresh imported-environment replay, numerical reproduction, release and reference checks, fresh PDF inspection, tests and immutable-history checks.

The actual audit contains 1,727 declarations in 134 modules. All 1,676 predecessor rows preserve their exact names, printed types, modules and axiom lists. The 51 additions occupy exactly the five intended modules: Kernel 22, Tail 7, Weak 10, Envelope 5 and Integral 7. The only permitted axioms are propext, Classical.choice and Quot.sound. These counts inventory the checked declarations; they are not a percentage of scientific completeness.

The hosted raw audit is byte-identical to the frozen local audit. All 16 assembled manuscripts and rebuilt PDFs are byte-identical to the preserved publication versions. The Bell PDF has 29 pages and SHA-256 767733489f08651a507a90ce832d3460f357840f2d6e7604594e06b6a00f1a82. Numerical output also matches the preserved expected table bytes.

The control job reports 154 tests. The separate coordination job reports 61 tests; these are separate recorded suites and are not added into a claim of 215 distinct tests. All raw job logs are retained with compressed and decoded hashes. The independent AI [evidence review](independent-review.md) corroborates the source, artifact, type, manuscript and terminal-status comparisons without rebuilding Lean.

## Preserved evidence and reproduction

[HOSTED_VERIFICATION.json](HOSTED_VERIFICATION.json) is the exact authentication receipt. The complete original [Lean evidence ZIP](lean-evidence.zip), its [member inventory](artifact-members.json), [numerical evidence ZIP](numerical-evidence.zip), terminal API metadata, compiled audits and three decoded job logs are preserved. The main ZIP has 4,309,388 bytes and SHA-256 3c93b6d34d990bce97c20496161fe6d5e0325faac2419af27c8abeb19cb57929. The independent numerical-archive comparison is in [numerical-artifact.json](numerical-artifact.json).

In a clean full clone of this repository, fetch and check out this evidence branch, then authenticate the preserved original ZIP:

    python3 research/bell-log-hosted/verify_hosted_artifact.py research/bell-log-hosted/lean-evidence.zip

The verifier reads exact Git objects and the stored terminal metadata, checks the artifact digest and every relevant source/output equality, and writes a fresh authentication receipt only after all checks pass. It does not run Lean. Rebuilding the mathematical source remains the pinned workflow recorded in the source contribution. The actual checked merge is retained in the archive's Git ancestry; a shallow clone may require fetching full history.

## Scientific and publication boundary

The new formal result is the general compact-metric logarithmic-potential interface: local mass decay gives the exact truncation estimate, finite anchors, normalized singular upper limits, compact envelopes, uniform controlled-set convergence and the ordinary logarithm identity under its stated diameter condition. The [source handoff](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9a2156a4db7e33416eca7f56d7f8d3e8cd8b7d4a/research/bell-log-potential/HANDOFF.md) and [actual compiled types](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/be15a623302aa4eb348a74965cbf5e762896d5dc/research/bell-log-potential/compiled-statements.json) state the hypotheses.

The explicit Bell cost curve and half-pair evaluation remain written. Concrete chordal geometry, empirical polynomial-root identities, external sector and approximation theorems, obstacle/Riesz analysis and the sharper filtering schedules remain separate. The [next bridge](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/be15a623302aa4eb348a74965cbf5e762896d5dc/research/bell-log-potential/NEXT_BRIDGE.md) specifies actual polynomial roots, infinity, multiplicity and the distinction between polynomial degree and Bell block length.

This is completed machine verification and internal AI review, using the same Lean kernel implementation and pinned dependency cache. It is not independent human peer review, a novelty verdict, main integration or an external scientific-edition decision. The publication ledger and historical editions remain unchanged. The supervisor's next action is to integrate PR33 and this evidence branch, reconcile shared metadata once, and decide the next scientific and publication step.
