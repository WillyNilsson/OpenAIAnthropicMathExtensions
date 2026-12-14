# CapacityZero: proof and manuscript correspondence

Status: strict Lake compilation and the full new-module axiom/type audit passed.
All 11 public declarations have only `Classical.choice`, `Quot.sound` and
`propext` as axiom dependencies. A separate fresh kernel replay of the entire
integrated repository has not been run by this workstream; this note is not a
replacement for that aggregate receipt.

Worktree: `/workspace/scratch/cdaaf14d7ee9/omega-channel-formal`.
Preserved branch: `supervisor/2026-12-14-channel-zero` (renamed locally from
`supervisor/omega-channel-zero-20261214`; commit unchanged).
Base: `0ebc61d774cc6a33b6d4f05f2b6eda59a9ea2218`.
Proof commit: `c3cb0523d3a59c0a019c1c32282e6b21c3a9d3dd`.
Module: `Extensions/CapacityZero.lean`.
Source SHA-256: `67a3bdc6c1850bfe50eb1ff53a31d9c053939fb374f1571ab7d4ebed83eeb2c9`.

Validation commands, run in the isolated worktree with Lean 4.33.1 and the
repository's pinned mathlib revision:

```text
LEAN_NUM_THREADS=1 /home/agent/.elan/bin/lake build Extensions.CapacityZero
LEAN_NUM_THREADS=1 /home/agent/.elan/bin/lake env lean -DwarningAsError=true /workspace/scratch/cdaaf14d7ee9/CapacityZeroAudit.lean
```

The integration rebuild publishes its compiled signatures, input hashes, axiom audit and fresh replay in the `lean-evidence` workflow artifact. The generated [theorem index](../theorems.md) and paper-specific claim maps provide the current exact statements. Original per-module logs were inspected during integration; they do not replace the combined replay.

## What is actually formalized

The statements use the repository's existing `Laws.Prob`, `Laws.out`,
`Laws.rowD`, `Laws.information`, `Laws.capacity`, `Prescribe.joint`,
`Prescribe.possible` and `Endpoints.Realizes` definitions. No stand-in channel,
assumed optimizer, claimed capacity formula or mathematical axiom is added.

| Declaration in `Extensions.CapacityZero` | Exact content and hypotheses | Manuscript correspondence |
| --- | --- | --- |
| `information_nonneg` | Every stochastic matrix and probability prior have nonnegative actual mutual information. | Standard probability/channel foundation underlying `notes/laws.tex`. |
| `information_zero_iff` | Mutual information is zero iff every row whose input probability is positive equals the actual output distribution. Inactive rows are unrestricted. | Support-sensitive form needed for the zero-capacity endpoint in `notes/fields.tex`. |
| `capacity_zero_iff` | On finite nonempty input and output alphabets, capacity is zero iff all stochastic rows coincide. | Direct formalization of the sentence after the capacity corollary in `notes/fields.tex`: zero capacity forces all rows to coincide. |
| `zero_capacity_priors` | At zero capacity every probability prior is optimal and its output equals any channel row. | Endpoint consequence; does not assert uniqueness of an optimal input. |
| `zero_information_variance` | At any probability prior with zero mutual information, the actual joint information variance is zero. | Stronger than the optimizer-only zero-capacity variance consequence. |
| `zero_capacity_possible_iff` | At zero capacity the complete attainable set of optimal information variances is exactly `{0}`, with an actual prior attaining it. | Completes the variance endpoint excluded by the `B > 1` assumption of `Endpoints.classification`. |
| `optimal_output_unique` | Any two actual capacity-achieving priors of a finite stochastic channel induce the same output law. | Uniqueness sentence of `notes/laws.tex`, Lemma “The output at capacity.” |
| `capacity_attained` | The actual supremum over all probability priors is attained, for finite nonempty alphabets. The proof uses compactness of the simplex and continuity of the entropy expression. | Existence sentence of the same lemma. |
| `optimal_output_exists_unique` | Exactly one output law arises from a capacity-achieving prior. | Packages the preceding existence and uniqueness statements. It includes identically unused columns, whose actual output is zero. |
| `rational_zero_capacity` | A rational stochastic matrix of zero capacity has exactly one rational common row/output vector; every real probability prior induces it, has zero information and zero joint variance. | Rational endpoint of `notes/fields.tex`. This does not formalize the separate generated-subfield equality notation used in the paper. |
| `zero_capacity_interval` | For `u ≤ v` and either positivity flag, `Endpoints.Realizes 1 u v positive` iff `u = 0 ∧ v = 0`. The converse constructs the one-entry rational channel. | Exact `B = 1` endpoint complement to the existing `B > 1` classification. |

## Proof mechanism and support care

The module proves the scalar Gibbs inequality and equality condition under an
explicit support inclusion. Positive-prior rows have support contained in the
actual output; this is derived from nonnegativity of the summands in `pW`.
Thus zero output columns and inactive input rows are included. A full-support
uniform prior detects every channel row and proves the zero-capacity equivalence.

For general output uniqueness, the midpoint prior's output dominates the
supports of both endpoint outputs. A change-of-reference identity and the two
nonnegative KL terms force both outputs to equal the midpoint output. For
attainment, the same identity with constant reference one identifies the actual
information with a continuous entropy expression on the compact probability
simplex. This avoids an invalid blanket continuity claim about `log` at zero.

## Limits that the registry and papers must preserve

1. These are formalizations of standard channel facts and a correction of
   endpoint coverage. They are not claimed as new mathematical discoveries.
2. The remainder of the general output-at-capacity lemma is not closed here:
   strict positivity on every reachable output, all-row divergence bounds and
   the full active-row/KKT optimizer characterization remain outside this module.
3. The general number-field prescription, algebraicity classification and
   likelihood-polytope converse are not promoted to Lean status by these proofs.
4. `rowD` is a real-valued expression using totalized division and `Real.log`.
   It represents ordinary finite KL divergence only when the necessary support
   condition is met. Unsupported arbitrary pairs must not be assigned the
   nonnegativity/equality conclusions proved here. For example, on two symbols,
   `v = (1/2, 1/2)` and `q = (1, 0)` give the formal expression
   `(1/2) * log(1/2) < 0`, since the second term is totalized to zero. The module
   proves support containment for every actual row/output pair where it uses
   KL nonnegativity, so this issue does not weaken its stated channel results.
5. Capacity and existence statements retain nonempty alphabets. A normalized
   probability vector cannot live on an empty input alphabet; the endpoint
   interval proof derives nonemptiness from an attained endpoint.
6. The ordering assumption `u ≤ v` in the interval theorem is essential to
   that derivation and is retained.
7. `Endpoints.Realizes` uses `log B`, so it is not itself a globally valid
   encoding of “exponentiated capacity is B” for unrestricted rational B:
   `Real.log 0 = 0`. Existing theorems use `B > 1`; the new endpoint fixes `B = 1`.
8. Formal information and variance are measured in nats and nats squared.
   Zero/equality/uniqueness claims are unaffected by the manuscript's bit units;
   no nonzero quantitative unit-conversion theorem is added here.
9. Alphabets are in `Type`, matching `Endpoints.information_le`, `castW` and
   `Realizes`. This imposes no bound on finite alphabet cardinality.
10. These are exact finite classical channel results. No quantum channel,
    entanglement-assisted capacity, regularized capacity or asymptotic coding
    theorem is asserted by these declarations.

## Attribution

Mathematical formalization and technical implementation: OpenAI ChatGPT
(supervisor child agent). Research direction and orchestration: Willy Nilsson.
The underlying channel theorems are standard facts and are not represented as
new human or AI discoveries.

## Independent review

On 2026-12-14, a separate OpenAI ChatGPT supervisor agent (`external_reviews`)
read the full module and this correspondence note. It found no conceptual scope
mismatch and specifically checked the support conditions, midpoint KL argument,
continuity/compactness route, nonempty alphabets, ordered interval hypothesis,
actual one-entry converse and stated remaining gaps. This is independent AI
conceptual review, not independent human expert review and not machine
verification. Compilation and the axiom audit are reported separately above.

## Reproduce the integrated result

Use the [repository reproduction commands](../../README.md#reproduce-the-results) on the final supervisor source. They build the whole project, audit every compiled declaration and perform the fresh combined kernel replay. The individual worktree paths and commit IDs above record the local implementation history; the integrated public proof-source checkpoint is `f4d69b3f452b3076ad7751a4fef406797318388c`. The final release receipt records the exact source hashes and combined validation.
