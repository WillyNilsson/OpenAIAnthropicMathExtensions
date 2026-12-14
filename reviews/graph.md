# Reading record for Graph entropy and entanglement of assistance

## Earlier material and focused readings

The exact finite flow formula and several examples were developed in [the earlier many-helper manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/eb1facf817a080494f8f3664497a9b78714f9cf0/papers/assistance.pdf). Its public [review record](assistance.md) documents the review inputs and distinguishes the limitations of each reading. The corresponding chapter and checks have moved here. The two current manuscripts address different questions.

In its reading of [the preceding version](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/8b16271d0b752905a9c5b460df477c59af85dcd8/papers/assistance.pdf), GPT-6.3 Astra proposed a complementary-dimension argument proving multiplicativity of full-row success for separate helpers. It clarified why middle capacities need only hold after averaging a matching ensemble. Both points are used in the finite section.

Astra's next reading gave a dual-norm proof of exact fidelity multiplication above the largest supported rank. Claude Fable 5.2 independently checked the finite optima and gave a short argument for the last eight-row table by separating the patterns at the vertices. It proposed the parity correction to the fidelity. The excerpt request had SHA-256 `4c63162883472d993404998945521aa731576ec2de63f6411c55c5688cc0c792`.

### The graph entropy argument

Codex derived the price formula, the operational rate proof by edge types, the entropy of collaboration argument, the comparison of the three tables and the constant correction for growing blocks. A focused reading through Claude Code by Claude Fable 5.2 checked these mathematics on a proof sketch, with no external tools. Its prompt file had SHA-256 `5b96c78540a8c410b20805ea49341c1754aab7ec166c2660399a49eb9e43d107`. This was a separate request from the manuscript readings. It did not check the later Lean files or identify the original references.

Fable pointed out that an information-rate citation alone would not establish an exact heralded extraction claim for a merged helper. The proof using the word table now establishes that directly. Fable also gave a star decomposition and a matching mixture for the high-rank fidelity formula, consistent with Astra's dual approach, and suggested the intermediate power inequality. The article proves it via the resolvent bound and gives a strip argument for the corresponding operational inequality.

The dimension-free Fourier test, the pure-state replacement criterion, the unbounded family, the general Lean optimization proof and the verification of the two examples in the 1998 publication were developed by Codex. The specific application to the older two-copy question uses the original radical amplitudes. The old numerical prediction has not been used as evidence for a theorem. No first-solution or peer-review claim is made.

## Publication reading of 7749116f

GPT-6.3 Astra reviewed the [complete graph paper](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7749116fb2681a678a2aa9b94f3b15c6093e0049/papers/graph.pdf) together with its formal and computational sources. The independent [GitHub fingerprint](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49180023833) was artifact 16703476960, SHA-256 `3ba82d0734f60a00fc2ee0e73440bc0fc41f0bb3ccd1947280012f1b1bca1db7`. The common input hash was `c316637e810d11e13651f31a0b0846ca0cb3eee0615f211a41aae04ef414a1bb` and the Astra request hash was `24cc420ce4c885ab86f0ad1bd8fe44ad3e8966855169157d39b310e79057d02d`. The returned record matched. No Fable API call was made in that workflow.

The review supported the entropy identity, Fourier bound, all-copy flow and fidelity examples, and the constant-order correction. The reader did not run Lean, execute the diagnostics or audit external bibliography records. It raised a valid ambiguity about adjoining a pure auxiliary pair. The old proof showed that an existing replacement still works with a pair. It did not rule out a different representative first becoming possible after adjoining the pair.

The revised proof establishes that stronger necessity, including the case of tied price sums. It uses Astra's alternating-path idea to preserve every earlier covered level and transfer a small mass on a larger matching. The program independently computes the cover hull on its proposed four-row example. At three positive perturbation sizes the reduction in the expected top-three sum equals exactly 27/200 times the transferred scale.

Astra's example with coherent helper outcomes extends the exact-success range for the original three-edge table. We checked the binary Schmidt list, the boundary entropy and the time-sharing argument, including demands changed by sublinear rounding. No exact upper bound throughout the rest of the success regime is inferred from this extension. The new Lean module StarGraph also verifies the equivalence with the stable set definition of graph entropy. This module was written after the reading.

The earlier public bibliography used legacy arXiv identifiers. A title lookup incorrectly associated the first citation with a different paper published in 2025. The replacement bibliography supplies the DOI of the 1999 conference chapter and retains the direct link to the 1998 preprint for the equation numbering. The other two pre-2007 identifiers that the checker converted to DOIs were replaced by those publication DOIs after independent inspection.

### Additional challenge of the revised statements

Claude Fable 5.2 received the auxiliary-pair proof and the extension for coherent outcomes as separate excerpts with the earlier results stated as hypotheses. Prompt SHA-256 `0741d1799299bf2597d49da418b83f6ea9f75c0844a6db41653a608d03d48425`. It checked the transferred weights on the four-row example and pointed out the need to identify the finite set of price levels before considering arbitrary thresholds. This identification now appears explicitly. The reading confirmed the coherent protocol's extension up to about 0.85049 bits. It did not determine the unrestricted exponent above that point.

Fable proposed bounding the rank loss on both terminal factors using the product of leading singular values. It identified a missing concavity argument and proposed a quadratic estimate at just one power. The subsequent argument by Codex proves the full scalar concavity on the necessary interval, keeps one terminal map inside a tensorizable quadratic bound, and obtains an exact restricted-feedback exponent and a stronger separation threshold for unrestricted success. The new comparison with the 1998 appendix is also checked algebraically by `StarExamples.appendix_optimum`. The paper distinguishes checking the transcribed expression from proving that the printed source was correctly transcribed.

### Scope of the last verification

The two focused Claude Code readings had prompt digests `0741d1799299bf2597d49da418b83f6ea9f75c0844a6db41653a608d03d48425` for auxiliary pairs and `8a0efc0e64c94e33c5f7f9c3568190cd49bbdd6f977ca0eff9ac46f90282b45b` for the one-terminal feedback theorem. Both used Claude Fable 5.2 without tools. The second checked the scalar derivative sign, one-sided tensor calculation, complex transpose and rational separation, conditional on the earlier exponent statements. In response the paper makes the optimized bound explicit and explains why its unrestricted half also bounds separable product Kraus protocols. The previous 1−R bound is still convenient. The report did not establish its sharpness. We do not infer an impossibility of closing it.

The last claims were tested by checking the quadratic inequalities on 450 matrix products and the strict rational comparisons in the standard-library program. The large-rate and auxiliary statements remain mathematical arguments outside the Lean results. StarGraph now ties the price calculation directly to the graph definition. The source of that formalization, and the Lean comparison with Eq. (29), postdate Astra's review.
