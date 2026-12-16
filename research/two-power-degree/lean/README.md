# Lean replay for the quadratic offset network

This is a focused extension of [the decision project](../../frontier/decision/lean). It leaves the earlier sources intact. See [Quadratic.md](../Quadratic.md) for the return proof, the finite square test and the network, and [Upper.md](../Upper.md) for the separate upper bound. Willy Nilsson directs the project. Codex developed the Lean extension with mathematical input from GPT-6.3 Astra and Claude Fable.

**Read the exact theorem first.** [Networks.infinitude](Extensions/Networks.lean) describes complete solutions of an offset network that uses powers and weighted powers at signed integer indices. The remaining obligation is to compile that network into coded sentences using only the original unary predicate, order, addition and numerals. No theorem here establishes the complete degree lower bound for that language.

## Reproduce the checks

Use Lean 4.33.1 with the dependencies in the decision project's committed Lake manifest. A prepared package cache must have those revisions and their compiled library files. For example from the repository root in a POSIX shell, if that project's dependencies have already been built, run

```sh
python3 -I -S -B research/two-power-degree/lean/replay.py \
    --packages research/frontier/decision/lean/.lake/packages
```

A different directory of the same pinned packages can be passed explicitly. Python 3.11 or newer is suitable. The script checks Git revisions for the packages and the Lean version. It checks that the imported OpenAI family 242 sources match the full set of single-fold module names vendored in the decision project. It uses up to three concurrent builds in dependency order. It expects a working Lean toolchain and a trusted dependency installation. It rebuilds the project sources in a fresh temporary directory, using the existing dependency cache only for third-party libraries. It does not rebuild mathlib from source. Use `--core` to point to a separate checkout of the decision project if required. The default compares the source hashes, theorem names, types and axiom lists to [the inventory](theorems.json). The maintainer option `--record` refreshes that inventory after a successful replay.

## Proof map

* [generate.py](generate.py) creates two deterministic Lean sources inside the temporary directory. `Extensions.Separated` generalizes the existing fixed-query block proof to a computable sequence with a proved cut property. `Extensions.TraceCode` specializes the coded syntax and Tarski argument to that interface. Generated statements and proofs are elaborated and checked like the handwritten ones. The inventory includes normalized SHA-256 digests of these generated sources.
* [TraceFive.lean](Extensions/TraceFive.lean) supplies the concrete recurrence, its computability and the cut proof. [TraceUpper.lean](Extensions/TraceUpper.lean) relates it to the real-root formula and discharges the hypotheses for the coded oracle bounds. The theorem names use the existing FixedQuery definitions and namespaces.
* [Middle.lean](Extensions/Middle.lean) is independent of those bounds. It proves the estimate for one fixed length and label pair under explicit transport, size and inverse-map assumptions. It is included in the replay through an import.
* [Incidence.lean](Extensions/Incidence.lean) proves the non-rich counting bound, the two-scale incidence estimate and the normalized growth obstruction under the premises listed in [Rigidity §8](../Rigidity.md).
* [Log.lean](Extensions/Log.lean) proves the integer polynomial identity and its specialization at a nilpotent in any commutative ring. [Period.lean](Extensions/Period.lean) proves the cleared implication `Extensions.Period.logarithm_implication` with three power hypotheses, the integer order argument and three-offset interpolation. The coefficient hypothesis specifies the signed cleared reciprocals. The application to the exact lattice test is checked below.
* [Lattice.lean](Extensions/Lattice.lean) constructs the ideal in the commutative polynomial ring over the integers and applies the logarithm proof inside its quotient. It proves the converse for genuine square parameters.
* [Quadratic.lean](Extensions/Quadratic.lean) verifies the planar endomorphism, the integer lattice, nonsingularity of every positive period difference, the 23 cleared coefficients and the numerical soundness from a nonzero small lift and the lattice tests.
* [Amplify.lean](Extensions/Amplify.lean) proves uniqueness recursively modulo powers of the period difference. It uses exact fractional parts and finite counting for the small nonzero displacement.
* [Certificate.lean](Extensions/Certificate.lean) derives the orbit separation from a modular witness in a commutative ring, including rings with zero divisors. [Shadow.lean](Extensions/Shadow.lean) transports the amplified vector to the expanding line, controlling the loss in the sup norm.
* [Bridge.lean](Extensions/Bridge.lean) gives the earlier conditional certificate. `Extensions.Bridge.sound` proves that acceptance implies the requested square identity with no supply assumption. `Extensions.Bridge.certificate_iff` adds completeness under a finite density and accuracy hypothesis. The new proof below uses a different supply argument, with no primitive-ideal witness.
* [Common](Extensions/Common.lean) and [Separation](Extensions/Separation.lean) prove the period product and the spectral estimate for the actual companion operator. The two endpoints of a failed period test give complementary shorter periods.
* [Orbit](Extensions/Orbit.lean), [Pins](Extensions/Pins.lean) and [Counts](Extensions/Counts.lean) give the one-sided counting theorem. [Scales](Extensions/Scales.lean) proves the finite contradiction with integer exponents. [Supply](Extensions/Supply.lean) derives the interval of useful moduli for every positive precision scale. The statement concerns distinct orbits and does not require the earlier prime-ideal lemma.
* [Exact](Extensions/Exact.lean) removes the supplied-return assumption. [Growth](Extensions/Growth.lean), [Measure](Extensions/Measure.lean), [Annulus](Extensions/Annulus.lean) and [Readout](Extensions/Readout.lean) replace matrix congruences by integer comparison tests.
* [Cap](Extensions/Cap.lean) bounds the search by a fixed tower of floors. [Flatten](Extensions/Flatten.lean) proves the signed weighted-power difference identity, and [Offsets](Extensions/Offsets.lean) treats the comparison thresholds and uniqueness. [Fibres](Extensions/Fibres.lean) proves that complete witness records are finite at each pair of input and proposed result and nonempty precisely for squares.
* [Networks](Extensions/Networks.lean) is the replay root. It joins those records to the [single-fold network theorem](../../frontier/decision/lean/FixedQuery/Single.lean). [Rows](Extensions/Rows.lean) independently recovers successive weighted and unweighted trace values using the original range.

* [Representatives.lean](Extensions/Representatives.lean) gives cleared representatives, exact transport and a one-embedding rich-site estimate under explicit ideal norm, move and endpoint hypotheses. See [Rigidity §8](../Rigidity.md).
* [Sparse.lean](Extensions/Sparse.lean) verifies the complex trace and the equivalence of value and time congruences at every power of five on the stated tail. The other results of [Thin.md](../Thin.md) are written arguments.
* [Guard.lean](Extensions/Guard.lean) proves the two-row floor equivalence under its size bounds and the logic of a forbidden-pair test under totality and correct decoding. The existence of all the required translated marker tables in [Neutral §5](../Neutral.md) is not formalized.
* [Audit.lean](Audit.lean) scans all declarations of the 35 extension modules. It rejects local axioms and any dependency beyond propext, Classical.choice and Quot.sound. It registers public theorems with their full names and types, leaving private helpers and automatically generated declarations out of the public tally.

## Local result on 16 December 2026

The run rebuilt 116 modules with warnings as errors. It comprised 53 FixedQuery modules, 28 OpenAI single-fold modules and 35 extension modules (including the two generated ones). The inventory records 254 public extension theorems. The combined `leanchecker --fresh -v Extensions.Networks` replay passed. The axiom audit admitted only propext, Classical.choice and Quot.sound. The separate [sparse congruence](Extensions/Sparse.lean) and [guard](Extensions/Guard.lean) results are in that dependency closure too.

## Limits

* The offset theorem is a semantic encoding. A fixed-size expansion into elementary signed expressions and the uniform marker compiler of [Period §6](../Period.md) still need formal syntax-level proofs. See [the precise handoff](../Quadratic.md).
* The conditional number-field arguments retained for other generators, the rotating case, and the general simple-root claims are outside the new result.
* This is local verification with pinned dependencies. No claim is made of independent human review or any new external verification tier.
