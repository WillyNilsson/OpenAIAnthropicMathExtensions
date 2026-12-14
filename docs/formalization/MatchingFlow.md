# Finite matching decomposition for physical flow achievability

## Scope and ownership

This task starts from public main
`5c90add69809e281d8403e2cef156a7eb64932f2` on the isolated branch
`formalize/2026-12-14-matching-flow`. A fresh fetched preflight on
14 December 2026 found no published reservation for these new paths.

The source is `Extensions/MatchingFlow.lean`. Mathematical and Lean work is
by ChatGPT; Willy Nilsson provides research direction and orchestration.
This is a formal bridge for the existing graph manuscript's finite flow
argument. No new paper or mathematical priority claim is proposed.

The exact checked source is preserved locally at commit
`74600cf654e61e714deb4e6823a4fe54a5135182`, with source SHA-256
`c04dbbb7dce98898a68fd4317792c5e78dcef935f0a48a9c3d02234e1d02a5f3`.
This commit is a source handoff locator; it is not presented as a public
GitHub link before the supervisor publishes an exact checkpoint.

**Current status: strict emitted-object compilation and the compiled recursive
axiom/type audit both passed, exit 0.** The source exports two authored public
statements; every local private declaration was audited as well. Only
`Classical.choice`, `Quot.sound` and `propext` occur. Exact types, source/object
hashes and the reproducible audit runner are in
[MatchingFlowEvidence.json](MatchingFlowEvidence.json).

The first bounded compiler attempt terminated with exit 137 before producing
any diagnostic or object while the supervisor checker was also running. That
execution history is preserved separately. After strict one-process
serialization was restored, ordinary elaboration corrections were completed
and the exact final source passed with explicit `-j1`, `autoImplicit=false`
and `warningAsError=true`. The physical worker completed a separate AI source
review and found no domain or boundary defect. No independent human review
is claimed. Combined project replay and public integration remain pending.

## Compiled actual theorem statements

For finite types `A` and `B`, an ordered matching of size `k` is
`(Fin k ↪ A) × (Fin k ↪ B)`. Its incidence at an edge is the sum of the
indicators of its ordered pairs. Both coordinate embeddings are injective.

`decompose` takes a real table `a` on `A × B`, not a supplied matching
mixture. Its hypotheses are nonnegative entries, total mass `k`, and every
row and column sum at most one. It constructs a natural number `n`, actual
ordered size-`k` matchings indexed by `Fin n`, and real nonnegative weights
whose sum is one and whose incidence expectation equals `a` at every edge.
The theorem includes `k = 0`; feasibility itself implies that both local
cardinalities are at least `k`.

`flow_decompose` takes `z > 0`, `k > 0`, a nonnegative real table `x` of
total mass `z`, and row and column bounds `z / k`. It constructs actual
matching weights `w` with total `z` and the pointwise identity

\[
x_e=\frac{1}{k}\sum_j w_j\,\mathbf 1_{e\in M_j}.
\]

There is no rational-entry assumption, no positivity assumption on each
edge, and no assumed convex decomposition. The finite alphabets may be
rectangular or empty when feasibility permits. Zero-weight mixture entries
are allowed and contribute nothing.

## Construction and dependencies

Write `m = card A` and `n = card B`. The source first proves `k ≤ m,n`.
It adds `n-k` dummy rows and `m-k` dummy columns. The real block is `a`;
the row deficits and column deficits are distributed uniformly over the
opposite dummy indices. The dummy–dummy block is zero. A deficit with zero
available dummy indices is itself zero, since all deficits are nonnegative
and their sum is zero. Thus this boundary case does not involve dividing
a nonzero deficit by zero.

The two padded index types have the same finite cardinality. Reindexing
gives a square doubly stochastic matrix. The existing primary formal
dependency is Mathlib's
`exists_eq_sum_perm_of_mem_doublyStochastic`, in
`Mathlib/Analysis/Convex/Birkhoff.lean`, at the unchanged repository pin
`0df444a360eaa60ab8c11dca51a86af692955474`.

Because every mixture coefficient and every permutation indicator is
nonnegative, the zero dummy block forces every positive-weight permutation
to avoid that block. Counting its real–dummy pairs leaves exactly `k`
real–real pairs. Their two coordinate maps are injective. A finite
enumeration turns them into the required ordered matching. Arbitrary valid
matchings may fill zero-weight indices; those indices do not affect the
pointwise expectation. A final finite enumeration supplies `Fin n` weights.

The flow wrapper applies this construction to `a = k*x/z` and scales its
probability weights by `z`.

## Reusable finite assignment insight

The same checked statement applies to a fractional bipartite assignment:
if each vertex has budget one and the total assigned mass is the integer
`k`, the assignment is the expectation of conflict-free assignments with
exactly `k` pairs in every realization. The zero dummy block enforces the
cardinality of every positive-weight component, not only its average.
The ordered embeddings make these realizations usable as explicit finite
protocol or scheduling branches.

This is direct reuse of the proved finite-table theorem. Applying it to a
different quantum-network or resource-packing model remains a hypothesis
until that model's legal choices and capacities are reduced to these
bipartite constraints. The result does not assert hypergraph matching
integrality, general multipartite resource compatibility, a new
communication-capacity theorem, an efficient-size decomposition, or a
max-flow cut theorem.

## Physical composition and remaining scope

The physical worker can use the matching weights to construct signed
uniform success branches, complete the residual diagonal distribution by
failure outcomes, and prove terminal correction to the specified Bell
state. Those are separate actual operation statements. The zero-flow
endpoint uses an empty success family, including when `k` exceeds a local
dimension; this file does not manufacture an impossible size-`k` matching
at zero flow.

This matching bridge alone proves neither max-flow existence from all cut
inequalities nor the physical converse, the full adaptive-LOCC optimum,
fidelity optimization, or an asymptotic rate. The `assist-flow` queue target
must remain open until those distinct interfaces are composed and checked.

## Integration fragment

Register these exact declarations together as the finite matching component
of `assist-flow`:

- `Extensions.MatchingFlow.decompose`
- `Extensions.MatchingFlow.flow_decompose`

The physical protocol should import this exact checked module and use its
`Matching` and `incidence` interfaces. Its private compilation object is a
local handoff convenience; the integrated project must rebuild the source.
The public base link above identifies the unchanged foundation. The new
source is not claimed to exist at that base commit; the supervisor should
publish an exact source checkpoint and pin the final registry/summary to it.
