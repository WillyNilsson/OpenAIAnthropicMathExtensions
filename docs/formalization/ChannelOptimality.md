# ChannelOptimality: actual-channel optimality certificates

Status: strict Lake compilation and the full new-module axiom/type audit passed.
All three public declarations depend only on `Classical.choice`, `Quot.sound`
and `propext`. This note is not a replacement for the root's independent clean
aggregate build and fresh kernel replay.

Reserved module: `Extensions/ChannelOptimality.lean`.
Namespace: `Extensions.ChannelOptimality`.
Branch: `formalize/2026-12-14-positive-channel-optimality`.
Isolated worktree: `/workspace/scratch/cdaaf14d7ee9/omega-channel-formal`.
Actual phase-two base: `c3cb0523d3a59c0a019c1c32282e6b21c3a9d3dd`.
Proof commit: `ce05c0a4785cdf4a351663b773e414a485e0800d`.
Source SHA-256: `261e4a43223d79adfd6d10e1f164d127f8008e51ccad299cdb094262cc8c59df`.
The completed first package is preserved on `supervisor/2026-12-14-channel-zero`.

## The three public interfaces

| Declaration | What it establishes | Essential premises |
| --- | --- | --- |
| `capacity_certificate` | A finite certificate determines the actual supremum capacity as `C` and characterizes every input attaining `C`. | Stochastic rows; normalized strictly positive reference output `q`; every row divergence at most `C`; one actual probability prior with output `q` and equality on all of its positive-weight rows. Neither optimality of the witness nor the value of capacity is assumed. |
| `optimality_of_positive_output` | At an actual maximizing prior, all row divergences relative to its output are at most capacity, and an arbitrary probability prior is optimal exactly when it has the same output and uses only equality rows. | Stochastic rows; an actual maximizing prior; strict positivity of its actual output. The channel rows themselves may contain zeros. |
| `positive_channel_certificate` | Every finite strictly positive stochastic channel has a unique positive output distribution satisfying the complete row-bound and optimizer characterization. | Nonempty finite alphabets and every channel entry strictly positive. Existence of an actual maximizing prior is obtained from the compiled `CapacityZero.capacity_attained` theorem. No optimal input or its output positivity is assumed. |

All statements use the repository's existing `Laws.Prob`, `Laws.out`,
`Laws.rowD`, `Laws.information` and `Laws.capacity`. The support condition is
`0 < p x → rowD q (W x) = C`. For a probability prior, whose coordinates are
nonnegative, this is precisely the restriction that its weights vanish off the
equality rows.

## Why the derivative argument concerns the actual capacity

For each channel row, the proof mixes an actual optimal prior with the point
prior selecting that row. Every mixture with parameter in `(0,1)` is a valid
probability prior. The output follows the corresponding affine segment.

At a positive reference output, the derivative of relative entropy along a
normalized output segment is zero at its start: each coordinate contributes
the change of its probability, and those changes sum to zero. The change-of-
reference identity therefore makes the directional derivative of mutual
information equal to the selected row divergence minus capacity. The actual
supremum bounds every legal mixture. `StarFactor.right_max` converts this
one-sided maximizing property into the required nonpositive derivative.

The remaining optimizer characterization follows from two exact equality
conditions: relative entropy vanishes only at the reference output, and a
weighted sum of nonnegative row-divergence gaps vanishes only on equality rows.
The sufficient certificate additionally proves equality with the actual
supremum using its attaining prior and a bound valid for every prior.

## Correspondence and remaining gaps

This closes the row-divergence bound and complete active-row optimizer formula
in `notes/laws.tex`, Lemma “The output at capacity,” under its explicit positive-
output premise. Together with `CapacityZero`, it provides the whole analytic
lemma end-to-end for strictly positive channels.

The written likelihood-polytope converse allows zero transition entries.
For that full class, the fact that an optimal output is positive on every
reachable column is still outside this workstream. Its rational-vertex and
likelihood-polytope arguments also retain their existing written/partial status.
The field prescription, algebraicity classification and logarithmic-independence
claims are not promoted to Lean status by this module.

These are exact finite classical channel results, in nats. They do not prove a
coding theorem, a quantum-channel statement, uniqueness of the maximizing input,
full support of that input, or rationality of the optimizer or output. Positivity
of the channel is used to prove positivity of every actual output; a single
positive prior weight suffices. The manuscript's bit-valued convention rescales
both information and relative entropy by the same positive constant; the
formal statements themselves remain in nats, and no separate unit-conversion
theorem is added here.

The reuse of the graph paper's generic one-sided derivative lemma is a concrete
shared optimization argument. It does not assert a physical equivalence between
the two research areas or a new general physical law. The classical optimality
facts themselves are standard mathematics; the contribution is their precise
formal integration into the manuscript's actual definitions.

## Dependency and verification provenance

The first package was freshly compiled and axiom-audited in this isolated
worktree. For the new import of `StarFactor.right_max`, the unchanged inherited
`StarEntropy`, `StarMeasure` and `StarFactor` source files, toolchain, Lake config
and manifest were byte-compared with the helper worktree, and both worktrees'
package paths were verified to resolve to the same pinned package directory.
Only the corresponding successful local compiled artifacts were copied into
private build directories; differing existing artifacts would have caused a
refusal. No trace was edited.

`lake --rehash build Extensions.StarFactor` then passed (2619 jobs, exit 0).
This is explicitly incremental local cache reuse, separate from the root's
clean aggregate verification. Details are in
`/workspace/scratch/cdaaf14d7ee9/channel-optimality-dependency-reuse.json` and
`/workspace/scratch/cdaaf14d7ee9/channel-optimality-dependency-validation.log`.

The new source was then compiled with all configured strict lints enabled:

```text
LEAN_NUM_THREADS=1 /home/agent/.elan/bin/lake build Extensions.ChannelOptimality
LEAN_NUM_THREADS=1 /home/agent/.elan/bin/lake env lean -DwarningAsError=true /workspace/scratch/cdaaf14d7ee9/ChannelOptimalityAudit.lean
```

The build passed at 2629 jobs; the new module took 47 seconds under the shared
resource limit. The audit reports `TOTAL 3` and records all exact theorem types.
Evidence logs:
`/workspace/scratch/cdaaf14d7ee9/channel-optimality-build.log` and
`/workspace/scratch/cdaaf14d7ee9/channel-optimality-audit.log`.

## Attribution

Mathematical formalization and technical implementation: OpenAI ChatGPT.
Research direction and orchestration: Willy Nilsson. Independent AI review,
machine verification and independent human review must remain distinct.

## Reproduce the integrated result

Use the [repository reproduction commands](../../README.md#reproduce-the-results) on the final supervisor source. They build the whole project, audit every compiled declaration and perform the fresh combined kernel replay. The individual worktree paths and commit IDs above record the local implementation history; the integrated public proof-source checkpoint is `f4d69b3f452b3076ad7751a4fef406797318388c`. The final release receipt records the exact source hashes and combined validation.
