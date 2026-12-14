# Complete finite nonleaf packing criterion

Research direction and orchestration: Willy Nilsson. Mathematical and technical work: OpenAI ChatGPT. The existing manuscript credits Claude Fable for the ordinary-graph necessary bounds and unchanged lower endpoint.

## Result and exact scope

The complete single-helper nonleaf criterion now strictly compiles in the original finite `Inventory` model. Actual allowed endpoint pairs, global resource injectivity, slot connectivity, tree minimality and helper degrees all occur in the theorem and its construction. No exchange operation, unused resource, or fresh-resource supply is assumed.

For ordinary realization of exactly `p` helper slots, write `Y` for the number of resources offering the helper and `y({t})` for those whose terminal support is exactly `{t}`. The checked equivalence is

\[
\operatorname{ProperRealized}(p)
\quad\Longleftrightarrow\quad
\operatorname{Realized}(p)\ \land\ 2p\le Y\ \land\
\forall t\in T,\ p\le Y-y(\{t\}).
\]

The checked interval theorem composes this criterion with the ordinary packing interval and leaf pruning. It preserves the ordinary lower endpoint `L` and gives the exact upper endpoint

\[
\min\!\left(U,\lfloor Y/2\rfloor,
             Y-\max_{t\in T}y(\{t\})\right).
\]

The formal statement supplies an actual terminal attaining the finite maximum, along with the ordinary interval itself. The Inventory already requires a nonempty terminal set, nonempty terminal support for every available resource, and a helper outside the terminal set. Zero demand and singleton terminal sets are included. This is a finite combinatorial resource theorem; physical GHZ/key realization, operational converses and asymptotic rates remain separate.

Exact local proof-source checkpoint: `2ac2945777c55d8d9cae77f4815e9af16627f3c2`. New source SHA-256: `daf6718fa21e9d0dd0aa58dd567d8e024479a4f259ac0dcd6c264fd22ce82fbf`. This source is local and awaits parent-owned publication, theorem registration and combined fresh replay. This workstream has not pushed or merged it.

| Declaration in `Extensions.NonleafSufficiency` | Checked conclusion |
| --- | --- |
| `eliminate_leaf_with_high_degree` | A helper leaf and another helper slot of degree at least three admit an actual legal exchange preserving the selected resource set and total helper degree while removing exactly one helper leaf. |
| `insert_unused_spoke` | An actually unused helper-capable resource with a terminal port outside a slot's current spoke neighbors gives a legal global selection with total helper degree increased by one. The full sufficiency proof derives the unused resource rather than assuming it. |
| `sufficient` | Ordinary realization and the two stated physical-resource count bounds produce an actual proper realization. |
| `proper_iff` | Necessary and sufficient conditions for proper realization in the unchanged Inventory model. |
| `nonleaf_interval` | The complete nonleaf count interval, with unchanged ordinary lower endpoint and the stated explicit upper endpoint. |

The public definition `spokeTo` describes an actual selected helper-terminal pair; it is audited but does not count as an authored theorem statement.

## Construction and manuscript correspondence

The proof begins with a finite maximum of total helper degree and, among selections at that maximum, a minimum number of helper leaves. This optimization ranges over actual legal selections supplied by ordinary feasibility, using `NonleafPacking.optimized_selection`.

If a helper leaf exists and another helper slot has degree at least three, two distinct root spokes cannot both be critical for reaching the leaf's terminal neighbor. Deleting both leaves exactly three components, whereas simultaneous criticality would force four distinct component blocks. A suitable spoke therefore exists in the comparison tree. Simultaneous tree exchange avoids the leaf's unique spoke; the returned terminal edge and chosen spoke are retagged into their actual legal slots. Exact cardinality identities preserve total degree and remove one leaf. Consequently a least-leaf maximum, if it still has a leaf, has total helper degree strictly below `2p`.

The frozen resource-transfer interface is essential here. It proves that every selected helper-capable resource is a spoke when a maximum still has a leaf, including resources originally used in helper-free slots. Its helper-free comparison uses the existing unique leaf spoke temporarily in an auxiliary graph and removes it before actual resource reassembly. It does not require a new physical resource.

For the remaining contradiction, a resource that is actually unused can supply a helper-terminal edge whenever that terminal is not already a spoke neighbor in the target slot. The protected-edge exchange theorem removes a terminal edge, preserves every old spoke, and increases total helper degree. Thus every port of every unused helper resource must already be a spoke neighbor in every helper slot at a maximum.

Let a leaf have unique neighbor `t`. The preceding fact forces every unused helper resource to have support exactly `{t}`. An unused helper resource exists because all selected helper resources are spokes, the total spoke count is below `2p`, and the hypothesis supplies at least `2p` helper resources.

Every helper slot therefore contains an `h–t` spoke. Replace any such selected spoke by the unused forced resource, retaining its actual slot and endpoints. The construction preserves every helper degree and every spoke-neighbor predicate, while injectivity makes the old resource unused. Maximality and the leaf's unique neighbor force every port of that old resource to equal `t`. Hence all these selected `h–t` spokes themselves use forced resources. Each helper slot contributes a distinct forced spoke; all nonforced helper resources are selected and belong to the remaining spoke pool. These disjoint counts contradict total helper degree below `2p` under `p ≤ Y − y({t})`.

The final equivalence uses the checked necessary bounds from `NonleafPacking`. The interval theorem uses the ordinary `Inventory.packing_interval` and `minimal_count_proper`, so the lower endpoint is both unchanged and attained.

This formalizes the written nonleaf argument already present in `notes/ports.tex` at `07bab8640c21eb9e7e89cc9c2d134754cdb4c585`. It is not a claim to a new mathematical theorem or a new paper. The mathematical improvement is that the previously written exchange, resource and counting obligations are now discharged through actual finite objects.

## Verification and preserved checkpoints

At `2026-12-14T04:14:22Z`, strict source compilation with object/interface emission and the complete imported-project recursive axiom audit both exited 0. The compiler used Lean 4.33.1, unchanged Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `autoImplicit=false`, `warningAsError=true` and one thread. The final compiler log was empty.

The audit imports the emitted object and examines all declarations in every imported `Extensions` module, including private and generated declarations. It rejects project axioms and recursive dependencies outside `Classical.choice`, `Quot.sound` and `propext`. It reported 106 imported authored public statements, exactly five in this module. Definitions and generated declarations were checked without inflating the theorem count.

The [evidence receipt](NonleafSufficiencyEvidence.json) retains the exact five compiled types and their axiom lists, the audit program, commands, log hashes and the source hashes of all 12 imported project files. The private forced-resource, neighbor-preservation and counting lemmas are within the recursive audit. Local logs are `build/nonleaf-sufficiency-compile.log` and `build/nonleaf-sufficiency-audit.log`.

The previously checked helper-containing exchange remains recoverable at `d202ebb62fd687e450888406f1d4fb6a686b6400`, with its original stage-one receipt nested in the new receipt. That checkpoint passed at `2026-12-14T04:00:47Z` with one new public statement and source SHA-256 `c6bd2e63c2fc4a36de3afb50de21ae1d73b07c0c7f02088b00c5f5768e8a5053`.

The new branch starts from `a6014acdbc0edc22ef93d6293f35abd6c4e23632`. The frozen `NonleafTransfers.lean` remains byte-for-byte unchanged at SHA-256 `6054a9161ca462f3bec04a04ec6dac2abb956837dc914a2bc0e647aad7024b40`, as do `TreeExchange`, `NonleafPacking`, `Filter`, the toolchain and dependency pins.

The physical workstream independently reviewed the two-spoke component argument. The channel workstream independently reviewed actual forced-resource replacement, neighbor preservation, maximality, counting and interval composition, including zero demand and singleton terminals. Both found no conceptual defect within their reviewed scope. These are AI source reviews, distinct from machine verification. No independent human expert review is claimed.

## Integration handoff

Import the new module once, register its five fully qualified public theorems, and run the combined strict build, compiled audit and fresh replay. Only then update the shared queue and manuscript status for the finite nonleaf packing criterion. The imported physical GHZ/key and rate claims must retain their separate operational obligations. This isolated handoff does not change central registries, manuscripts or frozen release bytes.

The current lexical coordination guard flags the English verb `admit` in the source docstring at line 462 ("A leaf helper and another helper slot of degree at least three admit an ..."). This is a conservative comment-text match, not a Lean proof placeholder or an axiom; the compiled recursive audit above passed. To preserve the exact checked source and receipt, this workstream has left that immutable checkpoint unchanged. The parent will replace that one docstring word with `allow` in the integration candidate, record both hashes and the textual delta, and compile/audit/replay the resulting source. The local full coordination gate is therefore not reported as passed; the other metadata and history validations are checked separately.

A fetched preflight at `2026-12-14T04:15:17Z` observed main `5c90add69809e281d8403e2cef156a7eb64932f2` and no remote path overlap for this bounded new module and its own documentation/brief. The exact task base remains the earlier local checked checkpoint; no claim is made that this branch was rebased onto that newly observed main.
