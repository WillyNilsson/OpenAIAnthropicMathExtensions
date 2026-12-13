# Independent model feedback

The optional reviewer is deliberately separate from proof verification. Its output is untrusted text, never an input to a shell, a Lean proof, or a theorem status. Only a public LaTeX note from the selected main-branch commit is sent. The model receives no private notes, repository token, tools or conversation history.

## Running

Run `python tools/referee.py tree` locally for a no-network dry run. The optional GitHub action defaults to an offline preview as well. A live review requires the repository owner, a first attempt on main, a deliberate dispatch with the credits-only confirmation, one unused slot from 1 through 11 or a consecutive pair for an extended review and an Actions secret named `MATH_KEY`. Never place credentials in this repository. Externally contributed pull requests cannot dispatch this job through a pull-request trigger.

The live workflow creates a lightweight tag `review-budget/slot-NN` using an atomic create-only API request in a job that has no model key. The model job has read-only repository access. Reservations are never reclaimed, including after errors or timeouts. Do not remove or move the accounting tags. Two dispatches cannot claim the same reference. Re-running a job is disabled. Slot numbers do not reset at month boundaries.

## Why these bounds

The [Claude Fable 5.2 price sheet](https://platform.claude.com/docs/en/models/fable-5-2/overview) lists 8 USD per million input tokens and 40 USD per million output tokens. Even allowing 1,048,576 input tokens plus 15,000 generated tokens gives 8.988608 USD. A standard request permanently reserves one 9 USD slot. An extended request uses two consecutive slots and up to 32,768 generated tokens. Its worst-case calculation is 9.699328 USD, covered by 18 USD reserved before the one model request. The two references are created separately. If the second fails, the first is still consumed and no call is made. Eleven nonreusable slots reserve at most 99 USD total across both modes. In practice the note is capped at 64,000 bytes. Standard global tier, no caching instructions, no tools, one HTTP request, no redirect, no retry. Each saved artifact includes reported usage and an estimated price. Empty answers consume their slot and yield only a usage record. This arithmetic applies to this workflow at the stated rates. Other clients and administrator changes are outside its scope.

The initial funding window closes 2026-12-22 00:00 UTC. No automatic renewal. Before any live dispatch, check model pricing, the linked organization, promotional balance and expiry, zero purchased balance, no auto-reload and no invoice billing. If any condition is unknown, use only the offline path. A monthly spend limit alone cannot ensure promotional-only payment. [Anthropic explains how the credits work.](https://platform.claude.com/docs/en/about-claude/api-credits-for-subscribers)

## Reviewing a report

Cite the reviewed commit. For each objection reconstruct the defect, counterexample or missing assumption. Record which objections changed the math. Never treat a positive review as certification or a negative one as a disproof. Review artifacts on public repositories are publicly readable and expire after seven days.
