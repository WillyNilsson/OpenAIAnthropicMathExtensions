# Reading record for the tree manuscript

The [2026-12-13 comparison](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49061613163) used Claude Fable 5.2 on [the initial manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/abc64d123357b7b7bae0d95154f4268e04f84321/notes/tree.tex). Its response stopped at the token limit, midway through the ordered projection estimate. The preceding attempt had yielded no report. This record covers only the text actually returned. The model was unable to run tests or check the literature.

## Finding and disposition

The report questioned whether the price of an edge from a new relay to a branch vertex had to satisfy the same triangles as all other prices. We had intended a metric on all vertices. If one were allowed to keep two unrelated tables of distances, a relay could bridge two distant branching points at arbitrarily small prices. That geometry would invalidate the step extending the map by intersecting tree balls.

The revision explicitly uses one metric on the union of tree vertices and relays. It distinguishes what is sufficient for the converse (fixed terminal distances) from what is needed to attain the optimum (available tree realization). The proof does not need any independent assumption about projecting the new relay to a particular branching point.

The returned reasoning agreed with the simultaneous choice of cuts and the order used to attain the projection bound. The incomplete report supplies no independent check of the limit argument. None of these comments changes the Lean status.
