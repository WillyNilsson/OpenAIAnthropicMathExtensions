# Actual resource transfers for nonleaf packings

Research direction and orchestration: Willy Nilsson. Mathematical and technical work: OpenAI ChatGPT.

## Scope

This separate follow-on starts from the checked local commit f4c3bd92bc0b62f16d55f2d44f14b2ae79898b22. The unchanged tree-exchange and nonleaf foundation is also in the public combined proof checkpoint 32e93bcae72fdab084ef06f350fa7a2df32af3c2. The frozen supervisor release is a5f301f7207c103d8a4a829f4367bae795c90aec, merged into main at 7128a410ccfd9c31536ae1d9ff149e34763ca209. This new module is a separate follow-on and is not part of that 650-declaration release.

The new target is actual legal Inventory reassembly after exchanging or redirecting selected resources, followed by the maximal-degree/minimal-leaf contradiction where feasible. Resource identities, permitted terminal supports, helper status and slot tags must be proved compatible. A helper-free comparison tree uses the existing unique helper spoke as a temporary common edge; no fresh resource is assumed.

## Result

Exact local proof-source checkpoint: `c864e3c65464e014e954854af9e4da493576d72f`. The six statements have now been registered in the root666 union and passed combined strict compilation, recursive axiom/type audit and fresh replay. The [combined receipt](../../supervision/2026-12-14/formalization-continuation/FORMALIZATION_EVIDENCE.json) maps the isolated source to the public checkpoint and records separate release gates.

Six authored public statements in `Extensions/NonleafTransfers.lean` now strictly compile and pass the complete recursive imported-project axiom audit. They close the actual slot/resource reassembly and endpoint-redirection interfaces, including the helper-free comparison case. They do not close the full nonleaf converse.

| Declaration in `Extensions.NonleafTransfers` | Actual conclusion |
| --- | --- |
| `replace_selection` | A same-resource, same-slot endpoint replacement reassembles into a legal global minimal-tree selection when the new local slot is a tree. |
| `redirect_selected` | A helper-capable resource used between two terminals of a helper slot can be redirected toward the helper. The selected resource set is unchanged, the affected helper degree increases by one, and all other helper degrees remain unchanged. |
| `maximal_helper_resources_are_spokes` | In a maximal-degree selection, every helper-capable resource used in a helper slot is already a spoke. |
| `exchange_selection` | Two local exchanged trees reassemble with their actual permitted endpoints and destination tags. Global resource injectivity, the exact selected resource set and every other slot are preserved. |
| `redirect_from_avoiding_slot` | If one helper slot is a leaf, a helper-capable resource used in a helper-free slot can be transferred and redirected. An actual global selection with exactly the same physical resources has total helper degree larger by one. |
| `maximal_used_helper_resources_are_spokes` | If a maximal-degree selection still has a helper leaf, every selected helper-capable resource belongs to a helper slot and is a spoke. |

The generic reassembly statements explicitly require their local tree and legality premises. The two redirection statements discharge those premises through the checked tree operations; they do not assume the missing exchange result or add an exchange hypothesis to the intended packing criterion. All statements use the existing `Inventory`, `Selection`, `helperDegree` and `totalHelperDegree` definitions.

## Why the helper-free transfer preserves physical resources

Let A be a slot whose helper has a unique spoke a0, and let B be a slot avoiding the helper. Retag B's existing selected edges into A's graph and temporarily attach the existing spoke a0. This auxiliary object is a graph-comparison tree, not a physical packing: the proof does not claim that the physical resource can be used twice.

Apply simultaneous exchange between A and this auxiliary tree to the specified terminal edge of B. Since a0 is common to both trees, the returned edge of A is different from a0. The unique-spoke condition therefore proves that the returned edge is terminal. Pruning a0 from the repaired auxiliary tree restores B's terminal vertex set. Retagging both replacements back to their actual destination slots preserves every resource identity and permitted terminal endpoint.

The resulting actual global selection has the same helper degrees as before. The transferred helper-capable resource is now a terminal edge in A. `redirect_selected` reconnects the two components of its deletion by joining the helper to a separated old endpoint using that same resource. This raises total helper degree by one. No unused or fresh resource is assumed anywhere in this construction.

Both endpoint orientations of a0 are covered. The right-oriented leaf attachment/pruning arguments are endpoint-swapped versions of the coloring and cardinality proofs already checked in `TreeExchange`; all other frozen foundation files remain byte-for-byte unchanged.

## Verification and reproducibility

At 2026-12-14T03:32:08Z, strict compilation with object/interface emission exited 0 using Lean 4.33.1, the unchanged Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`, `autoImplicit=false`, `warningAsError=true` and `LEAN_NUM_THREADS=1`. The final compiler log was empty.

The audit imports the emitted object and checks every declaration in every imported `Extensions` module, including private and generated declarations. It rejects project axioms and every recursive axiom dependency outside `Classical.choice`, `Quot.sound` and `propext`. It exited 0 and reported 101 imported authored public statements, exactly six in the new module. Definitions and generated declarations are checked but not counted as authored theorems.

The durable [evidence receipt](NonleafTransfersEvidence.json) includes the exact six compiled theorem types, their axiom lists, source/log hashes, commands and the audit program. The program is `tools/Audit.lean` with only its umbrella import changed to `Extensions.NonleafTransfers`. Local logs are `build/nonleaf-transfers-compile.log` and `build/nonleaf-transfers-audit.log`. The compiler used this isolated worktree's copied build cache and the unchanged pinned dependency cache. No other worker's proof objects were modified.

| Source | SHA-256 |
| --- | --- |
| `Extensions/NonleafTransfers.lean` | `6054a9161ca462f3bec04a04ec6dac2abb956837dc914a2bc0e647aad7024b40` |
| Unchanged `Extensions/TreeExchange.lean` | `c541cc64309f7ccacec84ce06bb116302b2850a3a30750bc15887a5039fcca43` |
| Unchanged `Extensions/NonleafPacking.lean` | `6f7fef27fef9a6c82e290bfb49c02ebaf2c580612a848e9832efd7ffd196f304` |

This is an isolated strict compile and compiled dependency audit. The six statements subsequently passed registration and fresh combined-project replay in root666, as recorded in the combined receipt. The earlier 650-declaration replay concerns the unchanged foundation, not these new statements. The independent channel workstream reviewed the actual Selection reassembly and helper-free transfer source and found no conceptual defect. Its only requested change clarified that the preserved resources are the originally selected resources, not all inventory resources; this wording was corrected before the final strict recompile and audit. This is AI conceptual review, separate from the machine evidence. No independent human review is claimed.

## Remaining sufficiency obligations

The full criterion still needs the following mathematical compositions.

1. **Eliminate another slot with at least three spokes while a leaf remains.** Choose a spoke of that slot whose deletion leaves its helper connected to the leaf's terminal neighbor. Simultaneously exchange it with a terminal edge from the leaf slot, reassemble the actual selections, and prove that total helper degree is unchanged while the number of helper leaves decreases. This must be proved for actual graph components; choosing an arbitrary crossing edge is insufficient.
2. **Force the unused resources.** The previous step would bound total helper degree by `2 * H.card - 1`. Combined with the checked maximal-degree invariant and `2 * H.card <= Y`, this produces an unused helper resource. Show that every such unused resource has terminal support exactly the leaf's neighbor, by constructing a legal degree-increasing insertion otherwise.
3. **Complete the forced-resource contradiction.** Prove that every helper slot already contains a spoke to that neighbor and that each such spoke uses a resource forced to it. If a spoke were flexible, replace it by an unused forced resource and exploit the freed flexible one in the leaf slot. Preserve actual resource injectivity through both replacements. Then the number of nonforced helper resources is at most `H.card - 1`, contradicting the second stated resource bound.
4. **Conclude the intended equivalence and endpoint formula.** Compose these steps with `optimized_selection`, the checked necessary conditions and `minimal_count_proper`. Keep the unchanged Inventory hypotheses and cover zero demand and singleton terminal sets. Only a complete compiled theorem may close the nonleaf sufficiency queue item.

Physical GHZ/key realization, operational converses and asymptotic rates remain separate tasks. This work strengthens the existing paper; it is not a new publication or a claim of mathematical originality for the underlying classical tree-exchange method.
