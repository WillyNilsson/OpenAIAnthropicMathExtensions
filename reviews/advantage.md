# Reading record for When Bell pairs beat private bits

## Exploratory stage

The [companion release](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/07bab8640c21eb9e7e89cc9c2d134754cdb4c585) contained the exact two-helper result. Two tool-free Claude Fable 5.2 sessions on December 13, 2026 considered mathematical briefs before this article was assembled.

* In the first, Fable independently proposed the same six-site graph and classical value. It described a matching packing across four copies. The initial expectation that a stabilizer construction was unlikely was overturned by the explicit circuit in the paper. Codex developed the circuit and checked its amplitudes separately.
* In the second, Fable read the circuit and a draft of the measurement inequality. It checked the argument and proposed the two-parameter simplification of the quantum rate. The general partition and matching classification, exact integer decomposition, separate-link converse and split-helper tradeoffs were subsequently developed by Codex. The two early sessions did not see the complete paper.

The input SHA-256 digests, in order, were `0c2150c25f2693f80f1cd999fc46064a096ddf4a2b1265b43bf1d5a3642841c7` and `88a33def891664cf69292529a5a339d6ae3a5b7ab2412e5739c1c0c05f32f1d7`. These identify the early briefs. Model readings are AI assistance. They do not establish mathematical truth, independent human review or priority.

## Publication reading of 324e1588

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/324e15884e61c1752a0ff58844c5782d298125be/notes/advantage.tex), its claim records and diagnostic code in [run 49142521270](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49142521270). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

Fable rederived the measurement, classical packing, transcript and finite-yield arguments. The revised manuscript incorporates its general two-partition inequality, the quantitative bound on the gap and the distinction between the direct protocol and the computer-assisted integer proof. The internal GHZ routing argument is in an appendix. We checked the two-helper Lean statement at the pinned revision and confirmed that [Pathegama and Bhattacharya, Proposition VI.1](https://arxiv.org/pdf/2611.29616#page=13) uses dependent XORs. The printed theorem index now excludes automatically generated recursion principles while auditing their dependencies. We kept the short title and paraphrased the precise question with a page reference.

### Independent GPT-6.3 Astra reading

Astra received the same public evidence in a separate, local Responses API call. The [GitHub preview](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49142521270) produced artifact 16688215985 with SHA-256 `31de7f27d65808847d015b16c00563cbd3f65c25900341adbd1ed51de5470ce4`. The two completed receipts match that revision and their distinct prompt fingerprints. The common UTF-8 input digest is `781470f85d89ab7aa84d8112ac91f04ffbebe8b53f4ec4a81b0c796fe82a7189`. The Astra request digest is `70b8d1a634f34df5eceb0e9feec072ac651c0cff533af40a63bc3f1d26169b97`.

Astra flagged that entangled ancillary pairs between supposedly separate processors would themselves enable joint operations. We made the separation condition explicit. Its main contributions were the uncrossing and chain allocation for arbitrary helper counts with three terminals, the simplex vertex proof for three helpers, and the explicit matching-deficit coordinate change and residual trees. Codex rechecked the algebra on all sixteen basis vectors, implemented the two inverse maps and rigidity in Lean, and added the coherent omniscience argument. This removes reliance on the enumeration for the rates. The integer assertion still uses a finite calculation. Neither reading is a substitute for checking the proofs.

### Independent checks

Following Fable's replication suggestion, Codex generated both cones independently from all three-color labelings and constructed comparison trees from Prüfer words. [Normaliz 3.11.1](https://github.com/Normaliz/Normaliz/releases/tag/v3.11.1) in dual, arbitrary-precision mode matched all 225 and 219 Hilbert generators. The downloaded Windows64 archive matched the publisher's SHA-256 `22bf4417bb4f123d8dcd651f87f8ff1234228351b18432384448bc106d4b02a3`. The [standalone test](../tools/normaliz_check.py) is optional. Astra's unequal-budget test passed with thirteen perfect key bits in both cases and thirteen versus twelve GHZ bits.

The Fable request SHA-256 was `b408857aacf23e2901db100b2ea25005924e31ba4a80bac8b7b4a4e76c00e5f5`. The GitHub archive for the round was artifact 16688816534, with SHA-256 `66caadb68fdfacf7860bf323966279c81e69db7a2e2c523285d84b96658d86ae`. Artifact retention is temporary. The paper and the decisions above are kept in Git.
