# P1 target: four-laboratory actual-state theorem

This work implements [P1 request #12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12). Willy Nilsson set the scientific priority and directs the research. ChatGPT performs the mathematical and formal work. The research supervisor retains integration and publication responsibility.

## Source and ownership

Discovery source: `0ea48977eb5831fd03b8fa08d5ce628e680fb21a` on `research/2026-12-14-observation-thresholds`. The relevant statement is Proposition 69 (`powercriterion`) in `research/observation-thresholds/observation.tex`, supporting Theorem 67 (`allorders`). Read the [specialist handoff](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/0ea48977eb5831fd03b8fa08d5ce628e680fb21a/research/observation-thresholds/README.md#p1-request-for-the-formalization-specialist).

Implementation branch: `formalize/2026-12-14-four-lab-state-bridge`. Reservation: `research/tasks/2026-12-14-four-lab-state-bridge.json`. This work owns only its new directory, reservation and brief. It imports the discovery branch's proof unchanged and preserves that branch's manuscript, tests and existing sources.

## Exact intended observation theorem

Let `C` be a finite helper register and `E` the combined remaining system. Let `W0,W1` be positive semidefinite trace-one complex matrices on `C × E` with identical partial traces on `E`. For a finite label set `I`, positive normalized probabilities `p_i` and complementary type choices `t_i`, define the actual block matrices

\[
\omega_+=\sum_i p_i |i\rangle\langle i|\otimes W_{t_i},\qquad
\omega_-=\sum_i p_i |i\rangle\langle i|\otimes W_{1-t_i}.
\]

The unknown unitary acts on **the entire `I × C` register**. One Haar-distributed unitary is drawn and reused across every copy. Labels are independently drawn by each preparation. No average is taken on `E` for the sufficiency theorem.

If the signed power sums vanish at every order from two through `k`, the claimed conclusion is equality of the two Haar-averaged joint `m`-copy matrices for all `1 <= m <= k`, retaining the full operator on `E^m`. This task starts with the existing explicit rational labels `ObservationComparison.Tag R k`, with `R >= 2`, to use their already proved exact power sums. General real labels and their optimal count are later extensions.

## Bounded implementation milestones

1. Define the actual block matrices and the open copy-permutation contraction. Prove cycle constancy of labels directly from the matrix entries. Different cycles may choose the same label.
2. Derive the reduction of each singleton cycle from the assumed equality of the actual helper partial traces. For all other cycles, derive the full complex-valued coefficient function of the type assignment and apply the existing cancellation theorem. The remaining-system matrix indices stay arbitrary.
3. Prove equality of the resulting open-operator contractions for every helper copy permutation. This is the first actual-matrix endpoint and must be named and reported as such.
4. Prove the unitary tensor-power commutant/Schur–Weyl and Haar-projection interface needed to infer equality of the actual averaged states. This is a separate substantive dependency. No supplied assumption asserting permutation completeness may be presented as a completed physical theorem.

The main acceptance target remains the actual-state sufficiency direction of Proposition 69. A completed contraction milestone alone does not close it. The exact `(k+1)` witness, global spectrum and all proper reductions, Bell-fidelity separation, real-label size and reliable sample bound remain separately tracked obligations.

## Physical scope to preserve

The final four-laboratory theorem must use the same normalized positive states, four laboratories, dimensions and helper partition in its observation and conversion experiments. Conversion knows the source and local bases. Observation does not know the persistent frame. The Bell target is the full terminal dimension and fidelity is unconditional squared fidelity. A first nonzero invariant does not establish reliable discrimination at fixed error.

Separate label/data frames and frames redrawn independently on each copy define different experiments. The author's order-four return under separate label/data frames is a useful negative control. Finite tests such as `partial_tag_contractions` support definition checking and do not replace the universal proof.

## Verification state at reservation

No new proof is claimed verified by this reservation. The implementation must preserve the pinned Lean and Mathlib versions, compile actual source with warnings treated as errors, audit all new exported declarations and their dependencies, and freshly replay the composed target. Actual source hashes, commands, exit codes and logs belong with each completed milestone. No theorem-count or whole-paper status upgrade follows from a narrower endpoint.

The active specialist work is [PR14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/14), with its initial reservation at `51ad0365c8f5ec32fb10531695c057057eb9f602`. Read that branch for later checking evidence.
