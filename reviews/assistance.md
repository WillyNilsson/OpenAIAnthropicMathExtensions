# Reading record for Reliability of entanglement distillation with many helpers

## Origin of the question

The starting point is Péter Vrana’s [discussion on page 29](https://arxiv.org/pdf/2507.13778#page=29). The extension of the deterministic rate to several helpers is already described there. The paragraph distinguishes a difficulty for exponentially small error. Several cuts demand projections that a single laboratory cannot carry out.

GPT-6.3 Astra suggested a scalar sign-frame argument in a [reading of a different paper](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/f89457df7a9a647e84e9cdb4eb7225277d6f99e2/notes/advantage.tex). See the [subsequent record](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d9121c695022d603916677340701119bb0c363e2/reviews/advantage.md). Its original task was erasure after a conference key. ChatGPT/Codex asked whether the argument could control many matrix slices at once, then used separate hypothetical truncations to obtain the direct bound. The Gaussian proof develops the ordered projection argument from our [tree preparation work](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d9121c695022d603916677340701119bb0c363e2/notes/tree.tex) for overlapping minimum cuts in the opposite task of distillation.

The scalar measurement inspiration, the original project direction and the new mathematical development are distinct contributions. The earlier conference-key reading gives no review of the proposed direct exponent or second-order law.

## Publication reading of d4602e0b

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d4602e0b8a7ec28460954c4e0f6a7b64733208ca/notes/assistance.tex), its claim records and diagnostic code in [run 49161631638](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49161631638). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

GPT-6.3 Astra read the same public material separately. Its request SHA-256 was `c31845270b0846134a30e1483ccfe8431ee578068c498fbfcc2bde7cd3cccd85`. The common input digest was `e9eb4f42592f47c13d8667334ee75a17aca0e5dda646b4215925715315e8fd48`, recorded in paired artifact 16696196901 with SHA-256 `a76c58716264482154ed0c365080e8283fcb3d309413e80922873191016632ee`. The two receipts matched. Neither model had the other report.

### What the draft established on its own terms

Both readers found the finite comparison, direct exponent, ordered central limit argument, W fluctuation example, simultaneous smoothing statement and regularized fidelity formula sound on mathematical inspection. The source packet contained no execution facility. The reviewer context is a report of what the external sources say. Neither report supplies independent verification of those publications or of priority. The ordinal labels in this record refer to the revision linked above.

### Follow-up on the criticisms

Claude Fable 5.2 emphasized the distinction between evidence for individual inequalities and formal proof of the operational statements. The registry now marks the limiting formulas as written. Fable suggested a sharper two-subspace converse, the single-cut optimization for fidelity and a near-extremal fourth-moment test. The cut estimate is strict in the two-W calculation. The finite one-sided depth proof in Lean uses a weaker sufficient constant of 27. The written pairing proof gives 15. The contribution labels are specific to those changes.

GPT-6.3 Astra suggested differentiating in every direction to get a vector relation on the minimum-cut lattice. It identified the supermodularity limitation on shifted thresholds, proposed the two-W exact strong exponent by excitation sectors, and gave the perfectly anticorrelated example with a rank obstruction. We retained the earlier scalar sign-frame credit as well.

### Subsequent work outside the reviewed packet

Codex developed a common sequence of simultaneous helper basis measurements, a binned variational formula for general pure targets, a sector criterion and its use for networks of independent pairs and triples. The two-W fidelity calculation uses that criterion. The logarithmic regime of the opposite-fluctuation example uses a simultaneous construction for all orientations, a determinant bound and an exact normalized-rank comparison. The first numerical expectation that the parity pattern would already hold at length 100 failed. The exact even crossing occurs at 188.

The later proofs and the additional Lean modules were not part of this reading.

The Fable request SHA-256 was `8254177f8a1a54f82a51b56d3e07bd57270071768d30eac7df78879af6d9a93d`. The GitHub archive for the round was artifact 16695769991, with SHA-256 `5b1ebf15ac9829351b17577f522a4f889b975cc43ca4ed90a870a63f9c78ec8b`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 612f037c

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/612f037c56b35f3f3ff63a318060444acd8fb944/notes/assistance.tex), its claim records and diagnostic code in [run 49165501121](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49165501121). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

GPT-6.3 Astra read the same public material separately. Its request SHA-256 was `3384f057b428a7f223a18e62b4cfafe0814af59a4d9db8336e7d966485401dd4`. The common input digest was `8abe749bb402957cb8f5df4df1f7e914817b9b1fad49e9659eb0bf4911b9bb56`, recorded in paired artifact 16697627771 with SHA-256 `21c3b6f1bda8aaa4ddd063c23d178402f7a8dfaf6ccd3ef845a4c46f2654826e`. The two receipts matched. Neither model had the other report.

### What these readings covered

Both readers assessed the proofs of the simultaneous basis measurements, the finite partition formula for nonuniform targets, the sector bounds and the opposite-fluctuation example. They had the source of the optional NumPy tests. They did not execute those tests, inspect the external papers or replay Lean. Both found that the mathematical arguments held under the intended hypotheses. In particular the sector argument must use independent repetitions that permit concatenating blocks. The uniform estimate on auxiliary vectors is an additive norm estimate. These qualifications are now explicit.

Claude Fable 5.2 proposed the multiple-W covariance example that attains the rank bound and its fixed-helper Chernoff calculation. It also suggested a finite rational check excluding odd lengths and a detached pure-helper negative control. For one qubit the sign test produces 0 and 2. At larger block dimensions a uniform superposition gives a squared sign sum of variance tending to two, so the phenomenon persists without the values being limited to 0 and 2.

GPT-6.3 Astra proposed a four-qubit obstruction to the incidence-wise Schur construction and a rectangular Gaussian argument extending the odd-length success estimate to the last feasible rank. The obstruction concerns a specific local sector method. It is not a counterexample to the many-helper direct or Gaussian laws.

### Further work after the readings

Codex developed a new bound for arbitrarily many independent groups of helpers. It uses a variable output rank for one group and an orthogonal decomposition built from nested spans for the converse. Tensor products of the rank representations use different separating sets across the separate groups. A two-sided probability estimate gives an exponential law for either joint limit, including the actual growing-group W result. The numerical bracket on the base of the exponential follows from rational interval arithmetic. These extensions were outside the material sent for the reading above.

The two earlier notes from this repository are credited in the body with stable links. An external title lookup associated our tree note with an unrelated publication on a different topic. The manuscript now distinguishes these internal antecedents from its journal and preprint bibliography.

### Local diagnostic record

The extended NumPy program has SHA-256 `098a3ea802da00688e75c900a5490c15cd604aa9be0343ae3a68ecfa32571b7d`. It reported the covariance rows beginning with 4, 1, 1, -2 in units of one ninth, a nonzero commutator test of 0.33647032248 against numerical derivative 0.33647032249, and 246 recursive comparisons including 123 interior and 89 zero-residual cases. The program also passed 60 product columns, the detached helper tests at dimensions 2, 4 and 8, the first five orientation spectra, the Schur ranks 1, 4, 25 and the two nested-span checks. These are local numerical tests, separate from the portable proof replay.

The Fable request SHA-256 was `0416c572ca6b42e98ab1f52da5c17382ffa8d4d7bb8c7e7a18dc7faf5a4650db`. The GitHub archive for the round was artifact 16697744013, with SHA-256 `41f24b5ace8e3de31988bb54835775518e54d761b62131231c9f1d26c03354a9`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of ee2166da

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ee2166da5ea0b7751098ba5e56123912395640e5/notes/assistance.tex), its claim records and diagnostic code in [run 49167710107](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49167710107). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

GPT-6.3 Astra read the same public material separately. Its request SHA-256 was `55f74b8cac5e4a6af868321a9fa1ec82c602cc0134da8bfe59359c2fa0d8ffa1`. The common input digest was `aac634be1e040df984c6cd385316657228c96dd1aba202c31ea673b67035cc6d`, recorded in paired artifact 16698746646 with SHA-256 `ed7f1d7498e2fd5248aac6dca07ffd1c93439aa5f09e5398a59b6062738dd2e5`. The two receipts matched. Neither model had the other report.

### Growing groups

Both readers assessed the two-sided limit at arbitrary relative speeds and found no fatal mathematical error. In particular neither reading used a product of asymptotic fixed-group fidelity guarantees to justify a limit with arbitrarily many groups. The exact variable ranks, orthogonal increments and the rapidly decaying additive bound matter. The earlier finite tests usefully check parts of the argument, though neither model ran them.

Fable suggested grouping the low-surprisal ranges by cut before adding rank bounds, allowing moving endpoints explicitly in the ordered lemma and separating the triangular-array tilt argument. Its parallel-W follow-up gave the critical offset and a sharp prefactor for the Gaussian probabilities. The manuscript proves the latter using the normal component of the tilted law. The prefactor is for a particular order of limits. The growth theorem makes no claim to a uniform prefactor.

Astra supplied an independent argument from excitation sectors and emphasized the complementary error bound. Most importantly it found a flagged resource with a flat terminal marginal where the excluded endpoint substitution actually fails. It proposed a pattern-controlled Bell protocol with Fourier erasure. That construction suggested the question of what extra information would identify the endpoint.

### New work requiring its own inspection

The subsequent unique-flat-cut theorem, the compressed Gaussian mean, its signed matrix variance argument, the family interpolating between distinct answers at identical cut spectra and the rectangular flow calculation were developed by Codex after these reports. Our endpoint example has a helper holding an orthogonal copy of each pair of labels. It realizes the same three distinct bases as Astra's flag example. The exact finite formula uses its protocol with uniform padding.

The revised optional program has SHA-256 `81b5f988433bcbeee2fceded54321f272dd9638d540b16a733bfa3948725e9e0`. A local rerun covered all 18 signed variance cases and the conditional compression tests. Fable's proposed convolution was run by exact truncated polynomial multiplication for 300 and 3000 repetitions at group counts 2, 4, 8 and 16 using python-flint 0.9.0. At 3000 repetitions the last root was 0.51472946. These numbers concern the classical proxy. The code separately checks all 4228 listed flow instances with rational capacities and constructive matching decompositions.

The Fable request SHA-256 was `a4c7badb073d42af029e14dd81e57468bc2ef9dfcd4b594d395a0dd9917d3fb2`. The GitHub archive for the round was artifact 16699082597, with SHA-256 `2f0f011905ae343431e0dcd2f04f4c1c43bd710756829986e27a4d2794b72ca7`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Publication reading of 8b16271d

GPT-6.3 Astra (OpenAI) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/8b16271d0b752905a9c5b460df477c59af85dcd8/notes/assistance.tex) and the supporting material prepared by [run 49170174687](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49170174687). The input SHA-256 was `0fe70f52af74f2219ce4adb980cfe8abcb412d87f0fe52a6d32be7784ac57d2e` and the Astra request SHA-256 was `48160e5ae4eb5bac94bca5201355fc4fdbe05a559677c30b8066f3a8ab228d90`. The paired fingerprint was artifact 16700170043, SHA-256 `93256ae4d7244c0d0d960075caccef1143ba730bd0db6cecc14695869af364a0`.

The Fable 5.2 API request `06691b69f0c89f487924163de887e21dc15b8ec5e1440ccb67c1324030177d20` used the same material but reached the output cap. There was no report. Artifact 16699708975, SHA-256 `5afb1cdfdcf74198deaf0a8ebc3e586b11bbf10e00f03973d77f8b59cc403683`, records usage. The paired completion test correctly refused to count this as two completed reports.

A separate one-turn Claude Fable 5.2 reading through Claude Code received the resource conventions and the endpoint section of that revision, with the earlier results supplied as hypotheses. Prompt file SHA-256 `f3091ae8a345c3ef1b1bc1bc0e1e8b24b0fd5a25dc6280fff209a32d216e2b7f`. Neither reviewer had tools or saw the other's report. The focused reading was conditional on the upstream results and did not verify their proofs. These are AI contributions, with no external peer review implied.

### Decisions on the endpoint

Both completed readings supported the compressed trace formula, the reuse of the logical Gaussian and a new noise draw per compressed factor. We checked the weighted spectral measure step in the earlier ordered lemma. Its replacements act from the right, and their vector errors are evaluated under the resulting weighted law. The endpoint section now spells out that conditional Gaussian laws may have atoms. The telescoping convention puts the rejected projector on the left in each summand, as the focused Fable report requested. An opposite order would not justify the rank bound.

Astra caught an incorrect description of a numerical test. The square root is inside the trace. The implementation and the reported numbers already used it. An explicit control now checks that dropping it gives a constant one quarter at odd lengths. We included Astra's opposite-side example, checked the sign of the compressed covariance in a complex Schmidt basis, and used its sharper restoration cost from orthogonality of the discarded columns. The flow argument now distinguishes average middle capacities from the unit capacities used to split the flow into matchings. The proof of full-row multiplicativity follows Astra's construction with a branch-dependent complementary dimension.

### Subsequent work

The finite fidelity optimization, the three uniform edge states with identical local density matrices, the independent asymptotic proof from that optimization, recovery of the conditional distribution and the fixed number of bits per group were derived after the reviewed revision. The discrete matrix argument follows Tropp's sign-flip recurrence with a paired trace proof. Codex formalized the complex rectangular simultaneous bound and the change in spectral tails in Lean. Neither of the readings above assessed those additions. The one-copy rational intervals and sparse flows test the classical optimizations. Their operational interpretation still requires the written proofs.

## Publication reading of eb1facf8

GPT-6.3 Astra read [the full public revision](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/eb1facf817a080494f8f3664497a9b78714f9cf0/papers/assistance.pdf). [The source check](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49174951528) generated input SHA-256 `4d85ffe7fffe509b0f6f278e38b88988bd323cf2c82b972b01a55df91857f0eb` and Astra request SHA-256 `a7cc0fcf6a71b3245a961215e499e55747059e8a6f2d535a2e81f61fe1fd7dbf`. The returned record matched the release and the requested input. GitHub artifact 16701154774 had SHA-256 `681100d55e8889d1660c2b53f4e2f42495d85957e43bdd932fee2cab8a510a6f`. There was no Fable API call in that workflow.

Claude Fable 5.2 separately considered the new finite-graph, recovery and fixed-bits-per-group excerpts through Claude Code. The earlier analysis was supplied as hypotheses. Prompt SHA-256 `4c63162883472d993404998945521aa731576ec2de63f6411c55c5688cc0c792`. Both responses completed. These reports are AI feedback with no execution or bibliographical verification by the readers.

Both readings supported the inverse transform, the tilt calculation and the proof by grouping at fixed length before taking two limits. The focused reading asked for a clearer account of the fixed-channel rank estimate and of the rounding and dimension-reduction steps. The revised proof identifies where it applies to discarded terms and invokes majorization even for nondivisible dimensions.

Astra identified a domain issue. The rescaled approximate Schmidt lists can exceed one even though the ideal rescaled list is bounded by one. The scalar optimization is now defined for all nonnegative integrable variables. Only the bounded ideal laws are used in the continuity step for weak convergence. The exact flat dimension now has notation distinct from a rounded power of two. Astra's example with dimension three illustrates the difference. We also tightened the optional moment check to the new discrete bound.

The finite flow and table material in that revision has moved to [Graph entropy and entanglement of assistance](../papers/graph.pdf) together with its own [record](graph.md). There is no separate duplicate chapter here. The other manuscript investigates a fixed number of copies per helper, proves an entropy formula and separately treats growing group size. The present paper covers general pure states and the ordered comparison of overlapping quantum cuts.

### Inverse question about the transition

The final section on attainable fluctuations was developed by Codex after the readings above. A concurrent project on [conditional information fluctuations](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/5c0745ad5bb87f0836fdc06f8fc49cc21ed2c511/research/entropy-fluctuation-rigidity/MANUSCRIPT.md) proves a general constraint on fluctuations and studies stability. It motivated checking which data can actually be realized. The proof here specifies each pure state using coherent flags, Bell dimensions and penalties for order violations. The quantile argument uses the Ehrhard inequality and identifies the additional effect of centering. Theorem 4.3 of [Fernández-Unzueta, Melbourne and Palafox-Castillo](https://arxiv.org/abs/2510.06676) already treats the convex-image criterion. We do not claim priority for a general probability characterization.

Lean verifies the scalar shape result, compact approximation by supporting lines, preservation under pointwise limits and the signed tilt comparison. The Gaussian argument, physical constructions, weak closure, arithmetic classification and helper-count bounds are written proofs. The independent enumeration ranges over all nonempty closed families on three helpers. The source excerpt from the other project is cited for context. The new proofs do not assume its quantitative estimates.

## Publication reading of ab3509bc

GPT-6.3 Astra read [the complete manuscript at ab3509b](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/ab3509bccf6494ba9f5da2e7687f85bdf7db9542). The [public preview](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49193478017) and the separate local reading agreed on input SHA-256 `27dab0b6c9f38de8c0abae6ca35abf6651833118e74778b8f0215edcf5915088` and request SHA-256 `cbd0db560a8a0425eb8553688beb7cd4b73578bbbe555217d1476c1c92420328`. This was a tool-free AI review. It checked the covariance correction, active cuts, negative-tail slope, weak closure, trace compression and the signed tilt argument against the supplied material. It had no independent access to the publications or proof execution.

The text now says explicitly that the local dimensions and common entropy are outputs of the construction. Astra identified the one-helper consequence for half-space intersections of probability one half. Codex extended this to the median condition including flat cuts and proved the equivalent criterion using a single affine interval, via analyticity on the positive half-line. This final rigidity argument has a written proof. It postdates the reading.

### Challenge of the final rigidity argument

Claude Fable 5.2 examined the [inverse section at dc80140](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/dc80140db9b51115f4c87e09fc65d9411ee585b2) in one restricted Claude Code turn with the earlier Gaussian reduction stated as a premise. The prompt had SHA-256 `7a407e36fc85df84a1cdeb146ccab1c6742ac50db5330c8d74661c56d8616e3b`. Fable checked the construction, lower slope, atom case, antichain bound, arithmetic tilt and the implication from analyticity to a single helper. The revision specifies the sign restriction on the tilt, explains why positive arguments matter and distinguishes an exact constraint from what can be inferred at finite precision. The new physical example with two independent flat-cut resources is a realization by Codex. Fable did not inspect the compiled proofs or run the tests.
