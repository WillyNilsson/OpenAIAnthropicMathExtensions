# Reading record for the tree manuscript

The [2026-12-13 comparison](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49061613163) used Claude Fable 5.2 on [the initial manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/abc64d123357b7b7bae0d95154f4268e04f84321/notes/tree.tex). Its response stopped at the token limit, midway through the ordered projection estimate. The preceding attempt had yielded no report. This record covers only the text actually returned. The model was unable to run tests or check the literature.

## Finding and disposition

The report questioned whether the price of an edge from a new relay to a branch vertex had to satisfy the same triangles as all other prices. We had intended a metric on all vertices. If one were allowed to keep two unrelated tables of distances, a relay could bridge two distant branching points at arbitrarily small prices. That geometry would invalidate the step extending the map by intersecting tree balls.

The revision explicitly uses one metric on the union of tree vertices and relays. It distinguishes what is sufficient for the converse (fixed terminal distances) from what is needed to attain the optimum (available tree realization). The proof does not need any independent assumption about projecting the new relay to a particular branching point.

The returned reasoning agreed with the simultaneous choice of cuts and the order used to attain the projection bound. The incomplete report supplies no independent check of the limit argument. None of these comments changes the Lean status.

## Publication reading of 2696045d

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2696045d75d055338aebb1593fe041aa55b57834/notes/tree.tex), its claim records and diagnostic code in [run 49096592387](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49096592387). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

* **New argument.** Fable derived the logarithmic third-order term in the equal-label example by the binomial quantile, layer counts and Stirling's formula. We adapted that calculation and proved the independent example and the more general commuting-marginal result by a different argument. The latter uses a union bound weighted by the candidate support projector and a uniform spectral counting bound. Only target marginals, and no candidate projections, are assumed to commute as stated.
* **Fixed supply.** Fable pointed out that an expected-price constraint would permit random preparation at full price on a fraction of trials. We state the hard budget explicitly, explain the counterexample, allow zero-distance relays and isolate the support replacement as a lemma.
* **Checks.** At Fable's suggestion we count both direct searches, vary the fidelity, change the length ratio and record the log-corrected residuals. The 324 small cases are counted by the program. We also added an exact rational computation with nested, noncommuting projectors to check the order of application.
* **Scope.** The three portable Lean tools address finite slice choices, scalar telescoping and comparison. The quantum reduction, ordered operator limit and rate expansions remain written results.

The request SHA-256 was `b231c2014bf7c0d8d990be89fc198f68dd469be92aa05ce27e6b8ef4ec0fe35a`. The GitHub archive for the round was artifact 16668559884, with SHA-256 `5505eac822d6fc855f527a233740b4355b48fa20c89ec8a392f3e876d685cc91`. Artifact retention is temporary. The paper and the decisions above are kept in Git.
