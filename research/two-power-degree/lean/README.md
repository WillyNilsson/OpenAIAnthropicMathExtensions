# A replay for the repeated quadratic upper bound and the local cell estimate

This is a focused extension of [the decision project](../../frontier/decision/lean). It leaves the earlier sources intact. See [Upper.md](../Upper.md) for the mathematical argument. Willy Nilsson directs the project. Codex constructed the extension from the existing proof sources after a review by Claude Fable.

## Reproduce the checks

Use Lean 4.33.1 with the dependencies in the decision project's committed Lake manifest. A prepared package cache must have those revisions and their compiled library files. For example from the repository root in a POSIX shell, if that project's dependencies have already been built, run

```sh
python3 -I -S -B research/two-power-degree/lean/replay.py \
    --packages research/frontier/decision/lean/.lake/packages
```

A different directory of the same pinned packages can be passed explicitly. Python 3.11 or newer is suitable. The script checks Git revisions for the packages and the Lean version. It expects a working Lean toolchain and a trusted dependency installation. It rebuilds the project sources in a fresh temporary directory, using the existing dependency cache only for third-party libraries. It does not rebuild mathlib from source. Use `--core` to point to a separate checkout of the decision project if required. The default compares the source hashes, theorem names, types and axiom lists to [the inventory](theorems.json). The maintainer option `--record` refreshes that inventory after a successful replay.

* [generate.py](generate.py) creates two deterministic Lean sources inside the temporary directory. `Extensions.Separated` generalizes the existing fixed-query block proof to a computable sequence with a proved cut property. `Extensions.TraceCode` specializes the coded syntax and Tarski argument to that interface. Generated statements and proofs are elaborated and checked like the handwritten ones. The inventory includes normalized SHA-256 digests of these generated sources.
* [TraceFive.lean](Extensions/TraceFive.lean) supplies the concrete recurrence, its computability and the cut proof. [TraceUpper.lean](Extensions/TraceUpper.lean) relates it to the real-root formula and discharges the hypotheses for the coded oracle bounds. The theorem names use the existing FixedQuery definitions and namespaces.
* [Middle.lean](Extensions/Middle.lean) is independent of those bounds. It proves the estimate for one fixed length and label pair under explicit transport, size and inverse-map assumptions. It is included in the replay through an import.
* [Audit.lean](Audit.lean) scans all declarations of the five extension modules. It rejects local axioms and any dependency beyond propext, Classical.choice and Quot.sound. It registers public theorems with their full names and types, leaving private helpers and automatically generated declarations out of the public tally.

## Local result on 16 December 2026

The run passed with 44 imported FixedQuery project modules and five extension modules rebuilt with warnings as errors. It recorded 43 public theorems. The combined `leanchecker --fresh -v Extensions.TraceUpper` replay checked the imported environment and target declarations afresh. No additional axioms were found.

This certifies the ordinary-decision and oracle **upper** statements for the specific trace sequence and a local counting inequality under its displayed hypotheses. The number-field argument supplying those hypotheses, the discrepancy theorem, the reduction in [Period.md](../Period.md), the rotating example, and the general simple-root proposal are outside this replay.
