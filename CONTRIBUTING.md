# Contributing research

> **Retired on 19 December 2026.** This document describes the earlier multi-agent process. Willy Nilsson has retired it. See [AGENTS.md](AGENTS.md) for what applies now.

Read [AGENTS.md](AGENTS.md) first. The aim is to improve the strongest existing results, their proof coverage and reproducibility. New paper count is not a success measure.

The [publication policy](docs/PUBLICATION_POLICY.md) assigns external scientific publication decisions to the designated supervisor. Research PRs and manuscript contributions continue under the existing authorization. Register new repositories and important results in the [central index](research/repositories.json) and supply a source-pinned publication handoff through the [register](docs/PUBLICATION_REGISTER.md). Keep private material in the authorized private catalogue. The [methodology](docs/RESEARCH_METHODOLOGY.md) defines evidence and AI contribution disclosures.

## 1. Start a bounded task

- [ ] Read the [shared research overview](docs/RESEARCH_RADAR.md), current paper, claim registry, review record and [formalization queue](docs/FORMALIZATION.md). Check related workstreams for a reusable construction, known failure or active overlapping question.
- [ ] Run `python3 tools/coordination.py preflight --fetch`; inspect current remote commits and active work.
- [ ] Choose a distinct question or missing proof step and reserve it in `research/tasks/`. Describe the files you expect to edit and a checkable finish condition.
- [ ] Work in an isolated branch/check-out using `<role>/YYYY-MM-DD-<topic>`. Reuse the existing paper key and namespace family.
- [ ] If the task overlaps another branch, make a handoff or choose a disjoint step. Do not silently duplicate it.

Example reservation (creates a local task record and starting research summary; it does not push a branch):

```sh
python3 tools/coordination.py new-task \
  --id 2026-12-14-graph-measurement \
  --branch formalize/2026-12-14-graph-measurement \
  --owner 'ChatGPT: helper formalization' \
  --paper graph --claim star-factor \
  --path Extensions/HelperMeasurement.lean \
  --purpose 'Connect the finite ensemble construction to an actual helper measurement.' \
  --acceptance 'Compile completeness, branch states and normalization; audit the exact theorem types.'
```

Reservations are not a global lock. A record becomes visible to other threads after it is shared through a branch/PR or a direct handoff. The preflight reports remote records when available and warns about conflicting active scopes. It does not choose an owner or merge work automatically.

## 2. Establish what the result says

- [ ] Write the exact claim and all hypotheses, including endpoints, zero support and degenerate cases.
- [ ] Identify the closest primary literature and the precise addition. State whether novelty is unresolved, an extension or a rediscovery.
- [ ] Check the most plausible counterexamples and compare independent computations where useful.
- [ ] Match each manuscript theorem to the registry, its fully qualified Lean statement or the remaining written argument.
- [ ] For quantum results, identify the allowed operations, the physical state, success versus fidelity and finite versus asymptotic claims separately.

For an additional paper, use the admission template in `templates/paper-admission.json`. Existing papers are grandfathered, not retrospectively certified. A new paper requires a distinct question and a reason the result should not be integrated into an existing manuscript.

## 3. Formalize and validate

Use the real definitions in this project. A hypothesis stating the intended conclusion, an unconnected scalar surrogate, or a numerical test does not close a mathematical gap.

```sh
python3 tools/coordination.py check
python3 -I -S -B verify.py
bash tools/lean-ci.sh
python3 tools/diagnostics.py
python3 tools/evidence.py --update
python3 tools/coordination.py dashboard --write
python3 tools/coordination.py dashboard --check
python3 tools/papers.py
bash tools/pdf-ci.sh
```

For the PR history check, also run `python3 tools/coordination.py check --base <full-base-commit>`. A plain `check` validates the current snapshot; it cannot detect a changed historical record without a base. The PR workflow supplies the actual base commit automatically.

For changed proofs or manuscripts, run the expensive proof build after the source has stabilized, then regenerate the index and PDFs in the order above. `pdf-ci.sh` typesets and inspects the fresh PDFs; it does not publish them. Inspect the printed theorem types and generated PDF pages before updating the working edition:

```sh
python3 tools/papers.py --publish
python3 -m unittest discover -s tests -v
python3 tools/papers.py --check
```

The full tests check release-derived inputs and must follow regeneration and publication of the working PDFs. An unchanged release can be checked directly. Previously submitted editions remain immutable; rerun the proof gates if their source inputs change.

The fast coordination gate checks identities, ownership records, missing work plans, publication-history changes and obvious prohibited proof placeholders. The existing kernel audit remains the authoritative axiom check. Neither tool automatically establishes that prose and theorem statements mean the same thing.

## 4. Prepare the reviewable result

- [ ] Fetch again and compare the current remote base/head. Preserve concurrent changes.
- [ ] Describe the problem, exact changes, mathematical scope, evidence and unresolved objections in the PR.
- [ ] Include a before/after statement for any corrected claim and identify affected published versions.
- [ ] Keep source changes separate from generated artifacts where practical. Do not merge unrelated research.
- [ ] Credit the systems that performed the work and Willy Nilsson for direction/orchestration.
- [ ] Update the task's `research/briefs/` summary: result in at most 180 words, evidence category, reusable method, limits, next question and exact source links. Label proposed cross-project connections as hypotheses unless established. Regenerate the shared overview.
- [ ] Mark the task ready or completed with a real handoff and evidence. Do not label a queued build as passed.

## 5. Publish a scientific edition

Use [the release checklist](docs/RELEASE_CHECKLIST.md) and obtain the supervisor's recorded decision for the exact edition and external venue. This implements the standing publication responsibility; it does not add a repeated user-confirmation step for authorized work. Check the manuscript, exact commit and venue metadata as one edition. A new source commit is not automatically a new scientific edition. A publication record is added only after the venue or public repository confirms the edition exists.
