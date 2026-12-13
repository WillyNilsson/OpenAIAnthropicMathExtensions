# Concrete orientation sufficiency for Ports

13 December 2026. Project direction: Willy Nilsson. Mathematical development and Lean implementation: ChatGPT/Codex. Existing contributor credit, including Claude Fable's named contributions, is preserved.

## Confirmed extension

The forward implication from the paper's concrete root-orientation formulation to actual integer tree profiles now compiles with pinned Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The work starts from current main `46076d8a5777b2e0bcf186c04b7e6888372fb83d`, preserving its additional manuscript and proof modules. The first implementation commits on the isolated preparation branch are `ed5482d` and `620440a`. No mathematical statement in another paper was weakened or replaced.

The formal chain is concrete throughout:

1. `Duo.Stock.component_count_formula` calculates the components of each actual resource-subinventory clique graph, using an explicit coloring and the existing component upper bound. It includes a resource whose only ports are the two helpers.
2. `component_row_coefficients` identifies every coefficient with the actual clique-component increment. The stock proves both structural rounding conditions; callers do not supply them.
3. `concrete_component_projection` proves an equivalence between actual integer tree profiles and the integer points of these concrete component rows. The output selects permitted endpoint pairs, uses each resource at most once across all slots, and makes each selected slot minimal connected.
4. `Choice.RootFlow` specifies actual nonnegative endpoint flows for one root. `RootedAllocation` requires these splits for every root of the same undirected allocation. Its internal-set and component bounds are proved from the flow equations.
5. `Duo.Stock.RootAllocation` couples the four helper types through capacity one on each indexed resource. `orientation_to_packing` realizes every feasible integer demand and two appearance counts by actual disjoint trees. `orientation_to_one_count` also permits the second count to be real before rounding.

`ProfilePacking k p q` is an explicit existential statement about four natural type counts and `Stock.Trees`. Their sum is `k`, the first helper appears in exactly `p` slots, and the second in exactly `q`. It is not an abstract predicate whose interpretation or feasibility is assumed.

## Remaining boundary

At this checkpoint the converse construction of root orientations from minimal connected trees remains under implementation. Consequently the registry retains `two-plan` as partial. The two new Lean claims identify the concrete component equivalence and the proved orientation-to-packing implication separately. The nonleaf exchange, cut-network operation counts, general optional-vertex mixed-integer running time and three-helper example keep their existing written status.

The formal input uses finite indexed unit resources. The paper's compressed binary-multiplicity representation and its size/running-time argument remain written. Nothing here claims integrality of the full allocation polytope or extends two-helper rounding to three helpers.

## Validation and release state

The strict local builds for `Extensions.Duo`, `Extensions.RootFlow`, `Extensions.FlowTransport` and `Extensions.Orientation` succeeded. The new committed modules are imported by the default `Extensions` root. Compilation uses the existing strict options: automatic implicit parameters are disabled, and warnings are errors. No new explicit axiom or admitted proof was introduced.

The public preparation commit `992c8df8c93b9142181beb18b1d17bab6e8e6223` passed the full strict source build, the audit of all 264 exported declarations, the default-root check, and `leanchecker --fresh -v Extensions` in [GitHub Actions run 49156235369](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49156235369). All eleven numerical suites then reproduced their recorded outputs. The run stopped afterward because the tracked theorem index had not yet been regenerated for the new proof. Its genuine proof artifact, `16694850244`, has SHA-256 `8c0faeaae529f810397550e7ea461bf60dd24e1feec6ccfc3dcf3714cc010f0d` and ends with `Fresh replay passed`.

The downloaded artifact was checked against that digest and its complete Lean input inventory was matched to this checkout before regenerating the theorem index, manuscript sources, PDFs and release manifest. The evidence generator confirmed 264 declarations, 165 claims and eleven manuscripts. This is a fresh replay of the actual combined library. It is not a venue certificate or an independent human review; the later manuscript validation and venue status have separate receipts.
