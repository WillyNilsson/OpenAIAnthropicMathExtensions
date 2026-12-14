# Supervisor integration: actual-state proofs and shared research summaries

Research direction and orchestration: Willy Nilsson. New mathematical formalization, implementation, editorial corrections and supervisor review: OpenAI ChatGPT. Existing ChatGPT/Codex/Claude contributions remain credited in the manuscripts.

## Source and release boundary

The public proof-source checkpoint is [32e93bcae72fdab084ef06f350fa7a2df32af3c2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/32e93bcae72fdab084ef06f350fa7a2df32af3c2). It includes current main through [c1cc4ed](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/c1cc4ed2175f0a132aceaeaaf729dcab3da87dc0) and the earlier supervisor source. Generated release artifacts and the final local receipt follow that source checkpoint. The checkpoint itself is not a finished scientific edition.

This report records the local integration checks. [PR2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/2) records the exact published head, hosted checks and merge outcome. The earlier [467-declaration report](../omega/INTEGRATION.md) and its submitted-source evidence remain historical records. The intervening 596-declaration combined replay is archived under `checkpoints/` with its exact source receipt.

**Local release gates passed.** The current compiled audit contains 650 exported theorems across 78 modules, each registered exactly once. Every audited declaration uses only `Classical.choice`, `Quot.sound` and `propext`. The complete fresh replay, all 140 unit tests, 13 numerical suites, standalone table replay, local references and regenerated PDF checks passed. This local run reused pinned cached dependencies and unchanged compiled objects; every changed proof source was strictly compiled. The hosted clean-checkout build remains a separate final gate.

## Make research discoverable between workstreams

The [shared research overview](../../../docs/RESEARCH_RADAR.md) is the common entry point. It has a linked topic index, current task/owner/branch table, and 20 concise source-linked research summaries. It covers the root project and relevant independent projects without combining their theorem counts or verification status.

Each summary states the question, current result, evidence category, reusable construction, limitations and help needed. Connections carry an explicit status: hypothesis, tested, proved reuse or refuted. Exact source commits and build boundaries accompany every summary. A result summary is at most 180 words; full proof and evidence records stay in their source files.

New tasks create their own starting summary. Agents must update it after meaningful findings or failures and before marking work ready, handed off, completed or cancelled. The tool rejects missing or stale completion summaries, invalid source pins and active overlapping ownership. Its effective scope includes the task's own summary. Exclusive file creation and ownership-aware rollback preserve competing task/summary files after an interrupted write. Fifty-five focused tests passed, including six regression cases that failed against the earlier implementation.

The [agent instructions](../../../AGENTS.md), [contribution checklist](../../../CONTRIBUTING.md), reservation schema and CI require dated branch names, a bounded question, exact base commit, paths, acceptance criteria and a handoff. New papers require an admission record explaining their relation to existing work and the closest literature. Stable paper IDs and the append-only publication ledger prevent accidental identity changes. The workflow makes the branch check explicit for manual branch audits as well as pull requests, while retaining tag-based audit compatibility.

These are collaboration controls, not a distributed lock or access to private chats. Summaries become visible to other workstreams when published. The fresh remote inspection already found the observation-threshold and coherent seven-site workstreams using the new format. The former's reservation and starting summary are copied byte-for-byte from public commit 4fe3795f5ae0548e5aeee06de83ff1674e3f7a54; the latter's latest source is indexed in the existing seven-site overview without merging its research branch. Fresh remote inspection and semantic proof review remain necessary. No server branch-protection or backup setting was changed.

## Mathematical improvements

The inspected main baseline contains 502 exported root declarations. This integration adds 119 newly formalized declarations, including the 41 from the earlier supervisor pass, and recovers 29 previously published Ports declarations. The resulting total is 650. Counts describe declarations, not mathematical coverage percentages or scientific novelty.

| Package | Declarations | Established interface | Remaining boundary |
|---|---:|---|---|
| Earlier supervisor foundations | 41 | Actual finite-channel capacity/zero endpoint/positive-output certificate; canonical helper instruments, branches, probabilities and density updates | Broad parent claims retain their stated limits |
| General channel boundary and rational likelihood laws | 6 | Reachable-output positivity with zero transitions; complete optimizer certificate; finite rational generators and exact likelihood-law mixtures/converse | Rational optimal output is explicit; general positive-capacity field prescription remains separate |
| Purification, refinement, Schmidt representation and intrinsic entropy | 45 | Complete instruments on arbitrary finite purifications of the diagonal input state; exact Kraus-row refinement; Schmidt data from actual matrices; actual density spectra and attained finite helper optimum | Final score domain uses a common square alphabet and finite pure-output helper realizations; adaptive LOCC and asymptotics remain open |
| Recovered Ports composition | 29 | Actual resource counts, endpoint flows, root orientations and finite tree-packing equivalences | Recovered from public source, not new discoveries; physical GHZ and rate claims remain separate |
| Tree exchanges and nonleaf components | 24 | Actual simultaneous exchange, resource preservation, necessary bounds, leaf pruning and the unchanged least feasible helper count | Sufficiency and the complete upper endpoint still require legal slot/resource transfers and redirection |
| Analytic information-variance floor | 3 | Classical exponential envelope, unique root, strict comparison and equality law, applied to the actual finite-channel distribution | Rational-grid approximation and exact arithmetic attainment are still written obligations |

The strongest new composition is `SchmidtEntropy.graph_entropy_assistance`. Its inputs are an actual finite purification of a normalized diagonal density on `D × D`. Its score uses normalized actual output vectors, complete helper realization and spectral entropy of the actual reduced density. It proves an attained finite optimum equal to the least stable-set graph-entropy cost, whose value equals the row/column price optimum by the existing bridge. A supplied Schmidt decomposition is no longer a premise. The instrument class and finite square terminal domain remain explicit.

The rational likelihood-law converse covers every real optimal prior when the channel and its optimal output are rational. It proves exact law equality against every real test function. Its finite rational generators need not be identified as vertices. The manuscript's attainment argument now uses the same generating-family formulation.

Exact hypotheses, compiled types and axiom lists are exported in [the theorem registry](../../../docs/theorems.md) and the paper-specific evidence maps. The correspondence notes in `docs/formalization/` distinguish those types from broader manuscript claims.

## Originality correction and useful cross-project reuse

The scalar moment envelope and its two-point equality law are classical Bennett results. [Seneta and Weber (1982)](https://doi.org/10.1017/S144678870001884X), Corollary 1(i), equation (5), p. 415, gives the exact expression. Both the channel worker and supervisor read the primary paper. The laws manuscript now attributes the scalar result directly and includes a proof suited to the formalization. Its rational-channel realization/attainment analysis requires a separate originality assessment; no priority claim follows from the new Lean proof.

The private exponential-kernel argument in `PositiveFloor` explicitly credits its adaptation from the conditional-information project's pinned source. That is actual proof reuse. A further [source-level handoff](../../../research/briefs/quantum-variance-floor-bridge.json) identifies how the existing two-basis spectral moments could transfer the finite-law floor to ordinary quantum information variance. It requires both Gibbs traces to equal one, a positive mean and a cutoff on occupied eigenvalue differences. It is not a compiled cross-project theorem, a bound derived merely from the spectrum of `H−K`, or a new operational claim.

## What remains open

All 15 of the original broad remaining obligations still have an open proof or handoff component. Several central subclaims are now completed, without relabeling their broader parent targets. The queue retains their exact acceptance criteria and records the newly completed components. Six further handoffs track concurrent Bell, spin-flip, rank-boundary, volume, covariance-realization and Gaussian-transition developments, giving 24 tracked targets in total.

The next substantive work is the finite success/fidelity flow theorem with actual allowed operations; unequal-space padding and adaptive reductions; the positive-capacity field construction; rational-floor approximation/attainment; the nonleaf sufficiency argument; and explicit limiting/error arguments for operational rate claims. The seven-site unrestricted capacity question stays with its active workstream and remains open. PR1 and PR3 were not merged or rewritten by this supervisor pass.

The nested conditional-information project and the external information-fluctuations project keep their own source pins, build records and declaration counts. Their compiled results do not automatically discharge a root manuscript hypothesis. AI conceptual review, machine verification, archived venue reviews and independent human expert review remain separate evidence categories. This pass supplies no new independent human expert review or certXiv edition.

## Preservation and recovery

[PRESERVATION_650.json](PRESERVATION_650.json) records direct byte comparison of 395 concurrent files against the inspected main baseline. This includes every nested conditional-information file and its workflow, the Bell/Quantile/Grouping proof modules, the assistance manuscript and the relevant concurrent diagnostics. The graph manuscript changes only in its abstract and formal-scope section. Seventeen integrated proof files are tied to their exact isolated source checkpoints; the earlier supervisor source remains in history. [PRESERVATION_FINAL.json](PRESERVATION_FINAL.json) separately records the final comparison: 393 of those 395 files remain byte-identical, while 2 recorded tooling file(s) have the explicitly reviewed packet-size repair described below. All 83 frozen proof inputs match the public source exactly.

The original 19 publication-edition records and historical observations are unchanged. Two separately observed information-fluctuation editions are added with pinned receipts, giving 21 recorded editions. Archived review observations are not described as new live venue checks.

The three-hour backup workflow is active and unchanged. The earlier independently restored snapshot matched all 57 recorded refs and remains documented in the [restore receipt](../omega/BACKUP_RESTORE.json). Its date and source coverage are explicit; it is not misrepresented as a snapshot of later work. No force-push, branch deletion, rewrite of another workstream's checkout or unilateral merge into its working branch was used.

## Repair for the expanded review packets

The full test run exposed an obsolete 370,000-byte public-material bound: the largest complete manuscript, Lean-source and compiled-type packet is 455,239 bytes. The bounded repair allows 512,000 UTF-8 material bytes and separately caps the complete serialized request at 600,000 bytes. Both reviewer builders share these limits, and the full batch is revalidated before transport. These are packing limits, not exact tokenizer counts. The model, full-context financial reservation, output-token limit, actual-usage checks and receipt encoding are unchanged. No model call or new spending was performed.

Seven regression tests check boundaries, Unicode expansion, rejection before transport or reservation, and preservation of every supplied source and audited type. All 13 old and new request objects were compared offline and are identical after ignoring only the obsolete packing rejection. The largest actual Fable serialization is 499,052 bytes. The complete unit suite now passes 140 tests. The initial reference-key mismatch was also corrected in the BibTeX source; the manuscript and bibliography now identify the same primary source.

## Local verification record

| Gate | State at preparation |
|---|---|
| Strict compilation of changed proof modules and aggregate | Passed |
| Default compiled replay | Passed |
| Complete compiled type/axiom audit | Passed: 650 declarations, 78 modules |
| Fresh combined replay | Passed: all 650 registered declarations |
| Focused coordination suite | Passed: 55 tests |
| Full unit suite | Passed: 140 tests |
| Deterministic numerical/table suites | Passed: all 13 |
| Standalone numerical replay, references and release hashes | Passed; reference check was local only |
| Fresh PDFs and layout inspection | Passed: 13 fresh PDFs, compiler logs and four inspected changed pages |

The release receipt records exact source and artifact hashes and the actual exit results. Hosted clean-checkout checks are a separate final gate recorded on PR2. No queued check is counted as passed.
