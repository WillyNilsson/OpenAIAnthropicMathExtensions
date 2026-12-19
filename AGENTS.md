# Working in this repository

**Status on 19 December 2026.** Willy Nilsson has retired the multi-agent coordination rules that used to open this file. They were written for a period when several AI agents worked in this repository at the same time under a coordinating supervisor. The repository is no longer used that way. This notice is Willy's instruction, so do not ask him to confirm it again.

## What no longer applies

- There is no research supervisor role, no successor appointment and no supervisor sign-off. Willy decides directly what is published and where.
- Task reservations in `research/tasks/`, research briefs in `research/briefs/`, preflight runs, handoff records, admission records, registry entries for new work, regenerated dashboards and the branch naming scheme are optional. Use them only when they help.
- A pull request is not required. Commit to `main` when Willy asks for something to be added.
- Any existing branch or pull request may be updated, merged or have its conflicts resolved when Willy asks. A branch that an earlier chat "owned" is no longer off limits.
- `CONTRIBUTING.md`, `docs/PUBLICATION_POLICY.md`, `docs/SUPERVISOR_HANDOFF.md`, `docs/PUBLICATION_REGISTER.md` and `docs/RELEASE_CHECKLIST.md` describe the earlier process. Read them as history.

## What still applies

These points are about the mathematics being right and past work staying intact. They are not coordination rules.

- Say exactly what kind of evidence backs a claim: written proof, finite computation, Lean component, full formal theorem, AI review, or review by a human expert. Do not present an unverified proof as established.
- In the `Extensions` Lean project, no `sorry`, `admit`, custom axioms or disabled proof checks, and keep the pinned toolchain and dependencies.
- Do not alter or delete published editions, submitted sources or their records, and leave the backup repository and its schedule alone. Do not force-push or delete branches unless Willy asks for that specific action.
- Credit the AI systems that did the work, and Willy Nilsson for direction.
- Willy's instructions in the conversation take precedence over this file.

The automated checks in `.github/workflows/` still run. Their branch-name, task-reservation and path-collision gates are switched off (`ENFORCE_COORDINATION = False` in `tools/coordination.py`), so new branches, direct commits and merges are not blocked by them. If a check still fails only because of a retired coordination requirement, say so and carry on. `python3 tools/coordination.py dashboard --write` regenerates the shared overview files when a check asks for them.

## Retired text, kept for history (not in force)

This repository contains active research and previously published results. Read this file before changing it. Willy Nilsson directs and orchestrates the research; credit the AI systems that perform the mathematical and technical work. Follow the user's existing authorization. These instructions do not create an additional permission requirement for authorized, reversible work.

### Permanent publication responsibility

The designated research supervisor, including the successor appointed by Willy when a conversation changes, decides which scientific results are submitted externally, where, and when they are ready. Read the [publication policy](docs/PUBLICATION_POLICY.md), [research methodology](docs/RESEARCH_METHODOLOGY.md), [publication register](docs/PUBLICATION_REGISTER.md), and [current supervisor handoff](docs/SUPERVISOR_HANDOFF.md). Palomar and Hexagon are the preferred venues; the supervisor checks the current requirements and records the choice for each exact edition.

Researchers continue independent discovery, experiments, proofs, manuscript preparation and ordinary source contributions. The formalization specialist owns the assigned proof work and reports its actual coverage. Register new research repositories and significant results, including work outside this repository, with the supervisor. Public records belong in `research/repositories.json` and `research/publication-intake.json`; restricted source names, manuscripts and evidence stay in the authorized private catalogue. Include exact source versions, significance, verification, limitations, prior submissions and a short end-of-session handoff. Registration and a passing build do not approve an external submission. Existing user authorization and repository permissions remain in force.

### Start here

1. Read [the shared research overview](docs/RESEARCH_RADAR.md), [the portfolio](docs/PORTFOLIO.md), [the formalization queue](docs/FORMALIZATION.md), and the relevant entries in `research/registry.json`. Read the current manuscript and recent `reviews/<paper>.md`; a saved chat summary may describe an older version.
2. Run `python3 tools/coordination.py preflight --fetch`. Inspect the current main commit, remote branches and active reservations. Use an isolated checkout or worktree. Record the exact base commit.
3. Reserve a bounded task in `research/tasks/` with an owner, paper/claim IDs, paths, acceptance criteria and handoff. Use `python3 tools/coordination.py new-task --help`. Reservations are advisory coordination records, not an atomic lock across chats. Check recent remote work before starting and again before publishing.
4. Use a branch named `<role>/YYYY-MM-DD-<topic>`, where role is `research`, `formalize`, `fix`, `supervisor` or `release`. Existing branches listed in `research/coordination.json` are grandfathered. Never rename another thread's branch.

### Preserve concurrent and published work

- Never force-push, delete existing branches, reset another thread's checkout, or merge into another thread's working branch. Do not write directly to `main` from an agent task. Submit a documented PR. Integrating a reviewed change into main requires the existing owner's authorized integration process.
- Fetch before publishing. If a target ref changed, inspect the new commits and preserve their intent. Use an expected-head check for updates to your own remote branch; do not retry an obsolete write blindly.
- Do not move or rename existing paper slugs, proof namespaces, published files or archives merely to tidy the tree. Extend existing work unless a distinct research question justifies a new paper.
- Preserve the exact submitted source, manuscript bytes, version, commit and verification records. `research/publications.json` is append-only. Later observations belong in a new observation, not an edited historical edition.
- Preserve `WillyNilsson/OpenAIAnthropicMathExtensions-Backup` and its three-hour archive schedule. Verify a recent completed backup before substantial restructuring. The local checks do not replace server-side branch protection or an independent restore test.
- If a task overlaps active work, prepare a handoff or agree a disjoint scope. Shared registries and generated files should be integrated once after the source work is ready.

### Names and sources of truth

- Paper keys are the existing lowercase slugs in `research/registry.json`; stable IDs are in `research/catalog.json`. Keep `notes/<key>.tex`, `papers/<key>.*`, `reviews/<key>.md` and diagnostic names aligned.
- New Lean modules use `Extensions/UpperCamelCase.lean` and the matching `Extensions.UpperCamelCase` namespace. Register every exported theorem by its fully qualified name. Do not use a bare name such as `mixture` as publication evidence.
- Edit manuscripts in `notes/`. Generate `papers/` through the documented build. Do not hand-edit a generated proof appendix or a receipt to make a check pass.
- `research/registry.json` is the source of claim status and dependencies. `research/catalog.json` records paper identity and the central claims. `research/formalization.json` records prioritized gaps. `research/tasks/` records work ownership. The generated dashboards must agree with these sources.

### Mathematical and formalization standard

- State the actual object, quantifiers, normalization, support assumptions, dimensions, allowed operations, approximation/error criterion and parameter regime. Check boundary cases before strengthening a claim.
- A proof of an inequality about supplied numbers or matrices does not by itself prove a theorem about a physical protocol. Formalize the connection or label it as a remaining written step.
- No `sorry`, `admit`, `sorryAx`, custom axioms, disabled proof checks, or fabricated audit logs. Preserve the pinned toolchain and dependencies. Dependency changes need their own explicit rationale and clean replay.
- Standard-only axioms do not discharge hypotheses in a theorem type. Keep conditional assumptions visible. An imported bridge must be tied to its exact source/build; a successful unrelated build does not close it.
- Increase meaningful end-to-end coverage. Prefer a central missing dependency or operational bridge over many easy supporting lemmas. Counts of declarations or claim groups are not percentages of mathematical completeness.
- Before upgrading status, compile the actual statements, audit axioms, replay the combined project and compare the theorem types with the manuscript. A newly formalized component does not upgrade the whole paper.

### Share findings so other workstreams can use them

Every new task has a short record in `research/briefs/`, created with its reservation and displayed in [the shared research overview](docs/RESEARCH_RADAR.md). Read related summaries before choosing a direction. A useful connection may come from a different paper, a negative result, or a method whose original application is unrelated to yours.

Update your summary after a meaningful result, failed approach or change of direction, and before marking a task ready, handed off, completed or cancelled. Keep the main summary within 180 words. State the question, current result, exact evidence category, reusable construction or counterexample, limits, and the next question or help needed. Link exact source commits and preserve separate project/toolchain verification boundaries. Keep full proofs and logs in the corresponding source and evidence files.

Record suggested connections with an explicit status: `hypothesis`, `tested`, `proved-reuse` or `refuted`. A promising analogy is a hypothesis until the actual implication is established. Explain which assumptions survive the proposed transfer, including support, operations, approximation criteria and scaling. Do not copy a proof status or theorem count from another project into this one.

Publish summary updates through the task's branch/PR so other agents can discover them. Run `python3 tools/coordination.py dashboard --write`. A local summary alone is not visible to other chats. The preflight observes published reservations, and the overview records last observed sources; neither can inspect another thread's unpublished work.

### Before a PR or scientific release

Follow the [contribution checklist](CONTRIBUTING.md). Run `python3 tools/coordination.py check` and regenerate/check the dashboards. Run the existing tests, diagnostics and the relevant formal/release gates. Review the diff for accidental source, metadata or PDF changes.

For a new paper, first add an admission record with the exact question, its relation to existing papers, closest primary sources, claimed novelty, falsification attempts and the intended main claim. Exploration may produce no paper. Do not create a new article merely to split off incremental lemmas.

Distinguish written proof, finite computation, Lean component, full formal theorem, AI review and completed independent human expert review. Record unresolved objections prominently. Never turn an AI score, a venue label or a checker's acceptance of a smaller statement into a claim of independent scientific validation.

Close a task only with a precise handoff and an updated short research summary: source changes, tested statements, exact evidence, reusable ideas, remaining gaps and ownership. Record speculative ideas and failed approaches without representing them as established findings.
