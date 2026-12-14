# Nonleaf packing: actual finite exchange work

Research direction and orchestration: Willy Nilsson. Mathematical and technical work in this task: OpenAI ChatGPT. The written manuscript credits Claude Fable with suggesting the necessary conditions and unchanged lower endpoint in the ordinary graph case.

## Status

The two new modules compile strictly and their 24 authored public statements pass a recursive standard-only axiom audit as of 2026-12-14T02:20:33Z. Development is based on the recovered Ports commit 8610ea1556e24fac019f5dec32ede97f5b2722f6. The previously recovered proof source and Filter remain unchanged. The full nonleaf converse and its upper endpoint remain open; the actual necessary conditions and the unchanged lower endpoint are now machine-verified components.

The later combined root project at public source [32e93bcae72fdab084ef06f350fa7a2df32af3c2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/32e93bcae72fdab084ef06f350fa7a2df32af3c2) passed strict compilation, the compiled type/axiom audit covering 650 registered public theorem statements, and the fresh combined replay; all three exited 0. This combined evidence includes these two modules and is separate from the isolated 24-statement receipt below. It does not discharge the remaining nonleaf sufficiency argument.

## Intended criterion

For the actual finite Inventory model, define ProperRealized(K,p) by resource-injective minimal connected selections with exactly p helper slots and helper degree at least two in each selected helper slot. If Y counts helper-capable resources and forced(t) counts those with terminal support exactly {t}, the intended theorem is

    ProperRealized(K,p) iff Realized(K,p) and 2*p <= Y
      and for every t in T, p <= Y - forced(t).

No exchange assumption may be added to this statement. The criterion includes zero demand, singleton terminal sets, unused resources and arbitrary nonempty terminal port sets.

## First proof interface: simultaneous exchange

For two actual minimal spanning selections A and B in the same finite labelled graph, and e in B but not A, find a in A but not B such that both A-a+e and B-e+a remain minimal spanning selections. The union of used edge labels, and hence any resource identity assigned to those labels, remains unchanged.

The checked proof uses only the existing component semantics. Inside a tree, component count plus selected edge cardinality equals node cardinality. Hence component counts are modular on subsets of that tree. For a fixed active query edge e, subsets which link e's endpoints are closed under intersection: apply component supermodularity after adding e, and the tree's modular identity. Intersecting deletions of all noncritical edges gives a connected endpoint support. A cut separating e's endpoints in B-e must cross that support. The selected edge therefore repairs both trees simultaneously. Cardinality and connectivity then establish minimality of both replacements.

This avoids the invalid shortcut of choosing an arbitrary crossing edge, which need not be removable from the other tree. The later inventory proof still needs the two different vertex-set cases, endpoint redirection for helper-capable resources, global resource injectivity and the finite degree-maximization argument. For a helper-free tree B and a leaf-helper tree A, temporarily add the existing unique helper spoke a0 of A to B. It is then a common edge of both trees, so simultaneous exchange returns an edge outside it. Removing that same spoke from the repaired auxiliary tree recovers B on the terminal vertex set; the exchanged helper-capable resource in A can then be redirected toward the helper. This is a proof plan requiring the actual slot/resource transfer lemmas, not a new resource assumption.

## Inventory necessities and additional exchange interfaces

`NonleafPacking` defines actual `Selection`, slot restrictions, helper degrees, helper-capable resources and forced resources. It proves that each slot restriction is an actual labelled tree. Resource injectivity bounds the sum of all helper degrees by Y, giving 2p <= Y for a nonleaf packing. Two forced-t resources would be parallel h--t edges in one minimal tree, which is impossible; every nonleaf slot therefore consumes a distinct nonforced helper resource, giving p <= Y - forced(t). These are checked necessary conditions, not a proof of their sufficiency.

The tree module also proves actual edge replacement, an exchange avoiding any protected edge subset that does not link the new endpoints, and leaf attachment/pruning that changes the prescribed vertex set. The disjointness and union identities preserve per-tree label multiplicity as well as an injective resource assignment. These interfaces support the two different vertex-set cases without assuming a fresh physical resource.

## The least feasible count

`Selection.drop_leaf` removes the unique helper spoke in slot j and changes the helper-slot set to H.erase j. Every remaining selected endpoint in that slot is terminal, so the same physical resources remain legal. A coloring of the surviving terminal edges extends to the old helper by f(h)=f(t), where t is the removed spoke's terminal neighbor; original connectivity then proves terminal connectivity after pruning. Other slots and their prescribed vertices are unchanged, and global resource injectivity restricts to the remaining selection.

`minimal_count_proper` uses this actual pruning operation to prove that a least ordinarily feasible helper count is attained without helper leaves. Every counted helper has positive degree by connectivity to the nonempty terminal set. If one had degree one, pruning it would realize a strictly smaller count. This establishes the unchanged lower endpoint, independently of the unproved upper-endpoint converse. `optimized_selection` also constructs the finite maximal-degree, minimal-leaf choice used in the intended sufficiency proof.

The simultaneous-exchange argument and the actual leaf-pruning/lower-endpoint argument received independent AI conceptual reviews from the physical formalization worker. The reviews found no circular exchange premise and no endpoint, slot or resource-identity defect. They specifically preserve the boundary that the nonleaf converse remains open. These reviews are not compilation or independent human expert review.

## Verification and provenance

Both modules were compiled with the repository's unchanged Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 pins, `autoImplicit=false`, `warningAsError=true` and `LEAN_NUM_THREADS=1`. Each compilation emitted its own object and interface files into the isolated copied build cache. Both final compiler logs were empty and exited 0.

`build/NonleafAudit.lean` imports the compiled new module and inspects every declaration of every imported Extensions module, including private and generated declarations. It rejects project axioms and any recursive axiom dependency outside `Classical.choice`, `Quot.sound` and `propext`. The audit exited 0, emitted 95 imported public theorem statements and matched all 24 expected new authored statements. Definitions and generated declarations are also audited but are not counted as authored theorems.

| Artifact | SHA-256 |
| --- | --- |
| `Extensions/TreeExchange.lean` | `c541cc64309f7ccacec84ce06bb116302b2850a3a30750bc15887a5039fcca43` |
| `Extensions/NonleafPacking.lean` | `6f7fef27fef9a6c82e290bfb49c02ebaf2c580612a848e9832efd7ffd196f304` |
| `build/NonleafAudit.lean` | `14deac33080ba00d2ec1d7f9f94973b5817f3b017fca9f0d84732e7e9c59d1d7` |
| `build/nonleaf-audit.log` | `eecbae8c59781e177d06c7e8c5570f3aacba3d80b0b5683d1cab5d5ce3b29e78` |

The local receipt `build/nonleaf-audit-receipt.json` contains exact audited theorem types and axiom lists. Its script and logs remain reproducible isolated build artifacts; the subsequent 650-statement combined audit and successful fresh replay are recorded separately at the source checkpoint above. The selected source depends on `TreeOrientation.lean` recovered byte-for-byte from 40b816dae8276ec45c88d65755437db63fbd4cd9, and on the existing `Components.lean` and `Packing.lean` interfaces at 80367c69836992b2e616154f4778ac56b7e4b88c. The finite component-label argument in `linked_of_count_insert` is adapted from the existing private `Graph.strict_if` proof; the remaining new exchange and inventory composition proofs were developed by ChatGPT under Willy Nilsson's direction.

Fresh fetched preflight at 2026-12-14T02:20:55Z observed origin/main c1cc4ed2175f0a132aceaeaaf729dcab3da87dc0. No remote reservation overlapped these two proof files. The isolated local base remains 8610ea1556e24fac019f5dec32ede97f5b2722f6. No remote branch was pushed or merged by this workstream.

## Scope and next steps

A compiled exchange component alone does not close the nonleaf theorem. The remaining sufficiency proof must map exchanges back to actual slot tags and permitted endpoint choices, redirect helper-capable resources while preserving global injectivity, and derive the no-leaf contradiction for the checked finite optimization witness. It must handle both helper-containing and helper-free comparison slots. The final criterion must retain the existing inventory and actual leaf degrees. Physical GHZ interpretation and asymptotic rates remain separate obligations.
