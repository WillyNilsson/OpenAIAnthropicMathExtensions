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
