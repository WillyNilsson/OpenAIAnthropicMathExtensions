# Further work on fixed queries and the single-entry theorem

Research directed by Willy Nilsson. GPT-6.3 Astra works through the OpenAI API on the proofs and literature comparisons. Codex set up the checks and checkpoint runner. This separate research branch preserves the [fixed-query v8](../frontier/decision/v8/Evidence.md) and [one-entry v3](../frontier/decision/entry-v3/Evidence.md) sources from [b2eb722](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/b2eb7223e074d62341df1c0041193d1e3f1a46e3).

**[Progress and current scope](STATUS.md)** · **[New theorem statements](theorems.json)**

## Questions

1. Can the nonadaptive upper reduction be proved for actual formula codes? The existing truth-table hardness result and the Turing upper reduction leave this direction open in Lean.
2. Which general finite-fibre bounds and compiler results follow for affine lines beyond the isolated family?
3. Can the exact three-column solver, time guarantees and recurrence separation be connected to the formal definitions? These are distinct goals. Formal verification of a sublemma leaves the rest of the goal open.
4. Which published results already cover these claims? Check antecedents, stronger assumptions, differences in language and the exact role of the OpenAI single-fold input. Include negative evidence and possible mathematical improvements.

## How to read a checkpoint

Only successful incremental proof files are committed. The accompanying registry records the actual exported types and dependencies. A separate fresh replay is reported only for the prefix that passed. The root CI checks do not automatically cover this directory. The working notes are AI-generated research leads for scrutiny, including any suggested comparison or improvement. They are not independent validation, peer review or a claim of originality. Failures are summarized and retained locally for repair.

With Python 3.11+, Lean 4.33.1 and the pinned dependency packages populated with cached oleans, run from the repository root

~~~sh
python3 research/astra-fixed/replay.py --packages .lake/packages
~~~

This rebuilds the exact base project in a temporary directory, then checks the incremental chain with warnings as errors, compares the public statements and audits dependencies, and runs a fresh kernel replay on the final module. No API credentials, model calls or network access are needed for this replay once dependencies are installed. As with all portable proof builds, inspect new source before running it.

Willy Nilsson authorized integration of this research through a pull request after checking the final proof chain and repository tests. The worker has no authority to submit articles or change the published editions.
