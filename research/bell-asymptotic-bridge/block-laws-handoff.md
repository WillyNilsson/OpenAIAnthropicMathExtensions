# Independent Bell blocks: component handoff

`Extensions/BellBlockLaws.lean` defines the actual independent concatenation and repeated-block laws on Boolean words, using explicit coordinate equivalences. The definitions and algebraic identities include zero-length blocks and zero repetitions. Nonnegativity and normalization are separate hypotheses exactly where they are needed.

`joinEquiv n m` identifies a word of length `n+m` with its two coordinate blocks. `joinLaw mu nu` multiplies the two actual block weights. Its total mass, Walsh transform and Fourier budget factor exactly. Its plus count is the sum of the two block counts.

`blockEquiv k m` identifies a word of length `k*m` with `k` words of length `m`. `repeatLaw mu k` multiplies their weights. Its mass is the `k`th power of the original mass, its Walsh transform is the product of the block transforms, and its Fourier budget is exactly `B(mu)^k`. The plus count is the sum of the block counts. A general product-expectation identity supplies the independent-coordinate calculation needed for moment and concentration proofs, without imposing probability hypotheses on that algebraic identity.

The count bridge proves `plusCount + hammingWeight = n` and identifies `plusLevel` with the reversed shell level. `plusMass_eq_sum_plusLevel` and `plusMass_expectation` connect the manuscript's shell-indexed count law to the actual count of false coordinates. These bridge the original plus-mass formalization to the concrete filter and independent blocks.

The elementary normalized-reserve budget bound is already `BellAsymptotic.fourierBudget_le_dimension`, so this module does not duplicate it or create an import cycle. Concentration, count histograms, clipped reserves, permutation averaging and the resulting channel are owned by the other integration modules.

All 25 public theorems have a printed-type and axiom audit in `block_laws_audit.txt`; exact hashes and the observed component checks are recorded in `block_laws_verification.json`. The final combined fresh replay belongs to the root integration gate. This component does not assert an every-length mean-to-product asymptotic theorem or the potential-theory extremal curve.

Willy Nilsson directs this research. ChatGPT performed the formalization and component audit. No independent human review or scientific priority conclusion is asserted.
