# Research collaboration instructions

Willy Nilsson directs and orchestrates this research. Credit the AI systems that perform the mathematical and technical work. Follow existing user authorization; these instructions do not require another approval for already authorized work.

## Read and coordinate before editing

1. Read the [shared research overview](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/f3f8cf89ef31518e7fd1097fd69a02aa77ffb97a/docs/RESEARCH_RADAR.md), the relevant current manuscript and recent review, and inspect current remote branches and commits. The overview is a pinned observation; fetch current refs before deciding ownership.
2. Use an isolated checkout or worktree and a branch named `<research|formalize|fix|supervisor|release>/YYYY-MM-DD-<topic>`. Preserve existing branch names. Record your exact base commit.
3. Reserve a bounded task in `research/tasks/` with an owner, paths, question, acceptance criteria and handoff. Inspect published reservations and recent changes before starting and before publishing. Coordinate overlapping work through a handoff.
4. Submit a documented pull request. Agents must not write directly to main or merge into another thread's working branch. Use non-force updates with an expected-head check for your own branch. Preserve all concurrent changes; never force-push, delete existing branches or reset another thread's checkout.

## Share findings and reusable ideas

Create a short record in `research/briefs/` using the [summary template](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/f3f8cf89ef31518e7fd1097fd69a02aa77ffb97a/templates/research-brief.json). Keep its main summary within 180 words and state:

- The question and current result, including a failed approach or counterexample when useful.
- The construction or proof idea another project can reuse.
- Exact source commits, evidence type and remaining assumptions.
- The next question, needed help and any potentially useful connection to another workstream.

Read related summaries before choosing a direction. Update your own after a meaningful result or change of direction and before marking a task ready, handed off, completed or cancelled. Label connections as hypotheses, tested comparisons, proved reuse or refutations. Check which support, operation, error and limiting assumptions survive a transfer. Publish the summary through your branch and PR; an unpublished local file cannot inform another chat.

## Preserve scientific and recovery evidence

Keep exact submitted editions, source commits and verification records. Preserve `WillyNilsson/OpenAIAnthropicMathExtensions-Backup` and its three-hour archive schedule; check a recent backup before substantial restructuring. Revisions must retain original source provenance and attribution.

State the actual mathematical objects and hypotheses. Separate compiled Lean statements and axiom audits, fresh kernel replay, finite computations, written proofs, AI review and completed independent human review. A component lemma does not close an operational or asymptotic manuscript claim. No `sorry`, custom axioms, disabled checks or fabricated evidence.

The full supervisor tooling and generated dashboards are being integrated in [PR2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/2). Until those tools reach this branch, use the linked templates and published task records directly. These collaboration instructions already apply. Do not start another paper merely to increase the publication count.
