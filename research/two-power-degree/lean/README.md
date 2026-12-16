# A replay for the repeated quadratic upper bound and selected lower-bound steps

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
* [Incidence.lean](Extensions/Incidence.lean) proves the non-rich counting bound, the two-scale incidence estimate and the normalized growth obstruction under the premises listed in [Rigidity §8](../Rigidity.md).
* [Log.lean](Extensions/Log.lean) proves the integer polynomial identity and its specialization at a nilpotent in any commutative ring. [Period.lean](Extensions/Period.lean) proves the cleared implication `Extensions.Period.logarithm_implication` with three power hypotheses, the integer order argument and three-offset interpolation. The coefficient hypothesis specifies the signed cleared reciprocals. The manuscript applies this theorem in a specific annihilator quotient. Constructing that quotient and proving the lattice congruences remain written steps.
* [Guard.lean](Extensions/Guard.lean) proves the two-row floor equivalence under its size bounds and the logic of a forbidden-pair test under totality and correct decoding. The existence of all the required translated marker tables in [Neutral §5](../Neutral.md) is not formalized.
* [Audit.lean](Audit.lean) scans all declarations of the nine extension modules. It rejects local axioms and any dependency beyond propext, Classical.choice and Quot.sound. It registers public theorems with their full names and types, leaving private helpers and automatically generated declarations out of the public tally.

## Local result on 16 December 2026

The run passed with 44 imported FixedQuery project modules and nine extension modules rebuilt with warnings as errors. It recorded 60 public theorems. The combined `leanchecker --fresh -v Extensions.TraceUpper` replay checked the imported environment and target declarations afresh. No additional axioms were found.

This certifies the ordinary-decision and oracle **upper** statements for the specific trace sequence and the listed lower-bound steps under their explicit hypotheses. The number-field argument supplying those hypotheses, the discrepancy theorem, the reduction in [Period.md](../Period.md), the rotating example, and the general simple-root proposal are outside this replay.
