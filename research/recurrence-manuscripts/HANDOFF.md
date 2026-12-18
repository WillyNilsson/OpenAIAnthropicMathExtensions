# Review handoff, 18 December 2026

Willy Nilsson directs these research candidates. The [manuscript snapshot](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/f65fa87caa0b4a8f452078951d19c1e6e8204cd5/research/recurrence-manuscripts) holds the three PDFs, their complete TeX, bibliographies, finite examples, supporting notes and metadata. No registry entry, published article, prior claim, Lean dependency or submission state is changed here. These drafts await separate scientific and publication intake.

## Questions for readers

- [Hidden indices](../admissions/hidden-indices.json). Check the order of quantifiers in the two-sided moving window, the soundness of the partial product for spurious witnesses, the fixed number of summands and the offset-zero upper bound in §12. Compare the general theorem with previous definability results for sparse polynomial sets.
- [Shrinking targets](../admissions/shrinking-rotations.json). Check the transition between adjacent scales, the hypotheses of Theorem 1 and the comparison of modular and unlabelled words in Theorem 4. In particular distinguish the fixed Gaussian example from the angle constructed to encode an input.
- [Recurrence ranges](../admissions/recurrence-ranges.json). Review the number-field estimates in Part I, the projection argument for arbitrary ordinary parameters, the finite-range convention in Part II and both directions of the residue-word transfer in Part III. The order-105 presentation gives an upper bound on the minimal order.

## Evidence at handoff

The three papers are written proofs for review. Each PDF was typeset twice using pdfLaTeX with shell escape disabled. A fresh build on TeX Live 2025/dev produced identical layout-preserving extracted text. All three standard-library scripts ran on Python 3.12.14 with assertions enabled. [Recorded output](replay/expected/) covers the specified examples only. The six supplemental verification programs ran in scratch copies and preserved the generated JSON data. No optional search was needed.

The independent [replay snapshot](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/78e8370877fb1dc0a3bf1bf4f025e7f5f0646ffd) contains only the replay directory at the root. It is an export for checkout by commit, never a branch to merge into the project. A form that accepts only the default branch of a repository needs that export hosted at the root of its own repository. The main project URL alone does not select this snapshot.

A specialist should review the proofs and compare the claims with primary sources before any priority or independent verification statement. The projection and return arguments deserve separate checks. The constructed intermediate degrees do not decide the conjecture for integer recurrences. The external arithmetic inputs in the sparse-geometry notes retain their stated hypotheses.
