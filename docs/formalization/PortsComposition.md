# Composition of the completed Ports orientation proofs

14 December 2026. Research direction and orchestration: Willy Nilsson. The original mathematical formalization and this source-composition review were performed by ChatGPT/Codex workstreams. This record preserves the earlier proof's provenance; it does not count the recovered declarations as new discoveries.

## Status and source identity

The eight selected source files passed strict local compilation with `autoImplicit=false`, `warningAsError=true` and one Lean thread. The bounded compiled axiom audit also passed: it inspected 88 imported public theorem statements, including all 29 recovered declarations, and checked every imported project declaration for nonstandard axioms. Only `Classical.choice`, `Quot.sound` and `propext` were found. These isolated receipts are preserved below.

The supervisor subsequently completed the combined root verification on 14 December 2026 for public proof-source checkpoint [32e93bcae72fdab084ef06f350fa7a2df32af3c2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/32e93bcae72fdab084ef06f350fa7a2df32af3c2). `build/final-steps.json` records exit 0 for strict aggregate compilation, default compiled replay, the compiled type/axiom audit and `leanchecker --fresh -v Extensions`. `build/audit.log` reports `TOTAL 650` exported theorem statements for the combined project, including all 29 recovered declarations, with only `Classical.choice`, `Quot.sound` and `propext`; `build/kernel.log` records `Fresh replay passed`. This closes the combined machine-verification gates for the recovered source. The 650 is a project-wide count, and the 29 recovered statements retain their earlier provenance.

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

Local compilation commands, durations and logs are recorded in `build/ports-compilation.json` and `build/ports-compile-*.log`. `build/ports-source-provenance.json` records all eight source hashes and the preserved Filter hash. These local logs remain the supporting isolated provenance; the supervisor's completed combined audit and replay are recorded in `build/final-steps.json`, `build/audit.log` and `build/kernel.log` as described above.

The bounded audit ran successfully on 14 December 2026 at 01:48 UTC. Its script is the repository's compiled-environment audit with the aggregate import replaced by `Extensions.TreeAllocation`; it retains the recursive axiom checks for all imported project declarations, including private and generated declarations. The 88 public statements are the imported closure, not 88 new theorems. `build/ports-audit-receipt.json` records the exact 29 recovered names, their compiled types and axiom lists. The audit log SHA-256 is `a07ff9cbcd2eb1ce5a7e297322fd8aba19af798684c6bb3aa12b46ad55457143`; the audit script SHA-256 is `d79637c7f2bc6542759af2e59c073dd6b05591ffac691d779dca9830268775e6`.

The original three claim entries are preserved in `build/ports-registry-fragment.json`, extracted from the exact upstream commit. The recovered source does not close the separate `packing-nonleaf-extension` queue target. The later checked `TreeExchange` and `NonleafPacking` components are separate source developments, not discoveries recovered from this snapshot.

## Nonleaf extension: checked components and remaining target

The full converse and upper endpoint of the manuscript's separate nonleaf theorem remain written. Its target can be stated without first encoding the endpoint formulas. Let `ProperRealized K p` require an actual resource-injective minimal connected packing on the existing inventory, exactly `p` helper slots, and helper degree at least two in each such slot. Let `Y` count helper-capable resources, and let `forced t` count those whose terminal support is exactly the singleton `{t}`. The intended equivalence is

\[
\operatorname{ProperRealized}(K,p)
\iff
\operatorname{Realized}(K,p)
\;\land\;2p\le Y
\;\land\;\forall t\in T,\ p\le Y-\operatorname{forced}(t).
\]

The existing ordinary interval theorem would then give the manuscript's endpoint formula. This formulation retains zero demand, a one-terminal inventory, repeated resources and arbitrary nonempty terminal port sets. No exchange hypothesis should be added to the final theorem.

The combined 650-declaration audit also includes 14 authored statements from `TreeExchange` and 10 from `NonleafPacking`. These later components prove actual same-graph simultaneous exchange, edge replacement, protected-edge exchange, leaf attachment/pruning, the necessary resource bounds, finite degree/leaf optimization and the unchanged least feasible helper count. Their exact scope and provenance are recorded in [NonleafPacking](NonleafPacking.md). The full equivalence displayed above is still open.

The composition now has the following status:

1. `NonleafPacking` defines helper degree from selected indexed pairs and slot labels and proves resource-injective counting, the necessary two-spoke and non-forced-resource inequalities, and their combined necessity statement. Minimality rules out two indispensable parallel spokes to the same terminal.
2. `TreeExchange.Tree.replace_edge` and `TreeExchange.simultaneous_exchange` now supply actual edge replacement and simultaneous exchange in the same finite labelled graph. Their resource and union identities preserve the used labels. Leaf attachment/pruning and protected-edge exchange are also proved.
3. The remaining sufficiency proof must map these exchanges to actual inventory slot tags and permitted endpoint choices. It must handle redirection of a helper-capable terminal edge, exchanges between helper-containing slots, and transfer from a helper-free slot, while preserving resource identity, legal ports, connectivity and global injectivity.
4. `NonleafPacking.optimized_selection` now constructs the finite maximal-degree, minimal-leaf choice. `Selection.drop_leaf` and `minimal_count_proper` establish the unchanged least feasible helper count. The contradiction excluding all remaining leaves at other feasible counts from the two numerical bounds is still open.
5. After that sufficiency proof, the full equivalence can be composed with `Inventory.tree_interval` to obtain the upper endpoint. The count must remain one of actual nonleaf occurrences. Physical GHZ interpretation and operational/asymptotic rates remain separate obligations.

The same-graph simultaneous exchange is now proved through component-count modularity and endpoint-linking intersections; it does not choose an arbitrary crossing edge. The main remaining development is its composition with the inventory's actual slot labels and permitted resource endpoints, especially the helper-free/helper-containing case with different vertex sets. The current proof plan temporarily adds the leaf-helper tree's existing unique helper spoke to the comparison tree, uses exchange outside that shared edge, then prunes the spoke. No fresh physical resource is assumed. The graph interfaces needed for attachment, exchange and pruning are checked, but the complete inventory transfer and ensuing no-leaf contradiction are not yet established.

The written manuscript credits Claude Fable with suggesting the necessary conditions and the unchanged lower endpoint in the ordinary graph case. The later machine-verified necessity and lower-endpoint components preserve that provenance. The ordinary orientation equivalence and the new exchange components do not by themselves establish the full nonleaf converse, which remains open.

## Short summary for other research threads

**Result:** completed upstream Ports proofs are composed with the supervisor source: actual endpoint-flow allocations and resource-disjoint tree packings are equivalent in the finite two-helper indexed-resource model. **Evidence:** eight exact upstream source files passed strict local compilation; all 29 recovered declarations passed the bounded compiled audit and are included in the successful 650-declaration combined standard-axiom audit and fresh replay at `32e93bcae72fdab084ef06f350fa7a2df32af3c2`. **Reusable ideas:** concrete component-count formulas, transport and addition of root flows, and construction of root orientations from minimal connected selections. **Next question:** compose the now-checked graph exchange and inventory necessity/lower-endpoint components into the full nonleaf sufficiency proof, then separately connect the combinatorial packing to actual quantum protocols. **Ownership:** this task composes existing source; PR #1 and the frozen publication snapshot remain untouched.
