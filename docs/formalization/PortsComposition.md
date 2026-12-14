# Composition of the completed Ports orientation proofs

14 December 2026. Research direction and orchestration: Willy Nilsson. The original mathematical formalization and this source-composition review were performed by ChatGPT/Codex workstreams. This record preserves the earlier proof's provenance; it does not count the recovered declarations as new discoveries.

## Status and source identity

The eight selected source files passed strict local compilation with `autoImplicit=false`, `warningAsError=true` and one Lean thread. The bounded compiled axiom audit also passed: it inspected 88 imported public theorem statements, including all 29 recovered declarations, and checked every imported project declaration for nonstandard axioms. Only `Classical.choice`, `Quot.sound` and `propext` were found. The parent supervisor must integrate the aggregate imports, claim registry and manuscripts, then run the combined evidence and fresh replay gates before reporting integrated completion.

The isolated branch is `formalize/2026-12-14-ports-composition`, based exactly on public commit `80367c69836992b2e616154f4778ac56b7e4b88c`. The recovered source is from [the completed Ports snapshot](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/40b816dae8276ec45c88d65755437db63fbd4cd9), commit `40b816dae8276ec45c88d65755437db63fbd4cd9`. Its original PR is [#1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/1). The frozen publication repository and its submitted editions are unchanged.

The seven new modules and `Duo.lean` match that upstream commit byte-for-byte. The difference in `Duo.lean` relative to the supervisor base consists only of insertions: one import and the concrete component-count section. The current `Filter.lean` is preserved, including its newer general fourth-moment constant. Copying that file from the older Ports snapshot would regress an unrelated proof.

## What this composition supplies

| Claim group | Recovered declarations | Exact scope |
|---|---:|---|
| `two-components` | 9 | The four actual clique-component counts of a resource subinventory determine the concrete rounding rows, including pure helper-pair resources. Integer points of those rows are equivalent to resource-disjoint minimal connected tree profiles. |
| `two-orientation` | 11 | Explicit nonnegative allocations on allowed indexed pairs, with endpoint flows for every root and shared resource capacities, imply the actual component bounds and construct disjoint trees at the stated integer demands and appearance counts. |
| `two-plan` | 9 | Actual minimal connected trees construct root flows in the converse direction. The concrete orientation formulation and tree packing agree for every natural demand and pair of appearance counts; a feasible real second count can be replaced by an integer count when the demand and first count are natural. |

The principal equivalences are `Extensions.Duo.Stock.orientation_iff_packing` and `Extensions.Duo.Stock.orientation_one_count_iff`. Their objects are the actual `RootAllocation`, `OrientationFeasible`, `Trees` and `ProfilePacking` definitions. The construction does not replace root flows with assumed cut inequalities.

The model is finite, with indexed unit-capacity resources that may each choose an allowed pair. A tree is an inclusion-minimal connected family. This result does not assert that every vertex of the full allocation polytope is integral. It does not impose a nonleaf helper restriction, implement a quantum GHZ protocol, or prove an operational/asymptotic rate.

## Source and build order

The selected source files are:

- `Extensions/Duo.lean`
- `Extensions/RootFlow.lean`
- `Extensions/TreeCounts.lean`
- `Extensions/FlowTransport.lean`
- `Extensions/Orientation.lean`
- `Extensions/AllocationSum.lean`
- `Extensions/TreeOrientation.lean`
- `Extensions/TreeAllocation.lean`

They were compiled in that order using the existing immutable dependency cache and a private project build directory. The toolchain remains Lean 4.33.1 with the repository's pinned Mathlib revision. No dependency or mathematical source was changed to obtain a passing compile.

Local compilation commands, durations and logs are recorded in `build/ports-compilation.json` and `build/ports-compile-*.log`. `build/ports-source-provenance.json` records all eight source hashes and the preserved Filter hash. These local logs are supporting handoff material; the parent release must produce the final combined compiled evidence maps and replay record.

The bounded audit ran successfully on 14 December 2026 at 01:48 UTC. Its script is the repository's compiled-environment audit with the aggregate import replaced by `Extensions.TreeAllocation`; it retains the recursive axiom checks for all imported project declarations, including private and generated declarations. The 88 public statements are the imported closure, not 88 new theorems. `build/ports-audit-receipt.json` records the exact 29 recovered names, their compiled types and axiom lists. The audit log SHA-256 is `a07ff9cbcd2eb1ce5a7e297322fd8aba19af798684c6bb3aa12b46ad55457143`; the audit script SHA-256 is `d79637c7f2bc6542759af2e59c073dd6b05591ffac691d779dca9830268775e6`.

The parent can take the original three claim entries from `build/ports-registry-fragment.json`, which is extracted from the exact upstream commit. The recovered source does not close the separate `packing-nonleaf-extension` queue target. No new proof-source claim should be credited to this composition step.

## Remaining nonleaf extension: a precise target

The manuscript's separate nonleaf theorem remains written. Its target can be stated without first encoding the endpoint formulas. Let `ProperRealized K p` require an actual resource-injective minimal connected packing on the existing inventory, exactly `p` helper slots, and helper degree at least two in each such slot. Let `Y` count helper-capable resources, and let `forced t` count those whose terminal support is exactly the singleton `{t}`. The intended equivalence is

\[
\operatorname{ProperRealized}(K,p)
\iff
\operatorname{Realized}(K,p)
\;\land\;2p\le Y
\;\land\;\forall t\in T,\ p\le Y-\operatorname{forced}(t).
\]

The existing ordinary interval theorem would then give the manuscript's endpoint formula. This formulation retains zero demand, a one-terminal inventory, repeated resources and arbitrary nonempty terminal port sets. No exchange hypothesis should be added to the final theorem.

The proof should be developed through the following actual graph interfaces:

1. Define helper degree from the selected indexed pairs and their slot labels. Prove resource-injective counting and the necessary two-spoke and non-forced-resource inequalities. Minimality rules out two indispensable parallel spokes to the same terminal.
2. Prove a finite edge-replacement lemma: removing an edge of a minimal connected selection creates two components, and a legal pair joining those components restores a minimal connected selection. The recovered cardinality and root-flow lemmas are useful inputs.
3. Prove the resource-preserving exchanges used in the written argument. This includes redirecting a helper-capable terminal edge toward the helper, exchanging an edge between two helper-containing trees, and transferring a helper-capable resource out of a helper-free tree. Each exchange must preserve the original resource identity, legal ports, slot connectivity and resource injectivity.
4. Choose, from the finite family of packings with a fixed helper-slot set, one maximizing total helper degree and then minimizing helper leaves. Derive the contradiction for a remaining leaf from the two numerical resource bounds.
5. Compose that equivalence with `Inventory.tree_interval`. Verify that the count is of nonleaf occurrences and that no separate physical GHZ interpretation has been smuggled into the combinatorial statement.

The main missing development is the finite exchange interface, especially the two-tree transfer. The existing `Graph.connected_cuts` theorem supplies a crossing edge, but an arbitrary crossing edge need not be removable from the other tree while keeping the required endpoints separated. The simultaneous exchange needs a path argument or a genuine graphic basis-exchange lemma. The helper-free/helper-containing case has different vertex sets; a possible reduction temporarily adds a fresh auxiliary spoke to the helper-free tree and proves that the exchange avoids it. This reduction is a proof plan, not an established lemma.

The written manuscript credits Claude Fable with suggesting the necessary conditions and the unchanged lower endpoint in the ordinary graph case. The ordinary orientation equivalence alone does not supply the nonleaf exchange. This pass preserves that provenance, records the missing proof interfaces and does not mark `nonleaf` complete.

## Short summary for other research threads

**Result:** completed upstream Ports proofs can now be composed with the supervisor source: actual endpoint-flow allocations and resource-disjoint tree packings are equivalent in the finite two-helper indexed-resource model. **Evidence:** eight exact upstream source files passed strict local compilation; all 29 recovered declarations passed the bounded compiled audit with standard axioms only. Parent integration and combined fresh replay remain separate gates. **Reusable ideas:** concrete component-count formulas, transport and addition of root flows, and construction of root orientations from minimal connected selections. **Next question:** prove the resource-preserving exchanges needed to exclude helper leaves, then separately connect the combinatorial packing to actual quantum protocols. **Ownership:** this task composes existing source; PR #1 and the frozen publication snapshot remain untouched.
