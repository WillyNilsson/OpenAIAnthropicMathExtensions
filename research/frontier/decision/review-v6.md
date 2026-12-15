# Response and crosswalk for the sixth edition

[Journal article](https://certxiv.org/abs/certxiv:2612.00110v6) · [immutable source snapshot](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/5bf37d40be65d583ad449b3fc6ffde152123fe7a) · [new mathematical supplement](one-call.pdf) · [new proof guide](oracles.md)

Willy Nilsson directed the research. ChatGPT and Codex developed the proofs, code and response. These clarifications and the new Lean work follow the sixth edition. The journal's Python replay and the later Lean checks have separate scopes.

**Subsequent work.** This note describes the status at the first response to v6. The [seventh edition response](v7/RESPONSE.md) records the changes. The raw construction, coverage, fixed-query front end and time model listed below now have proofs. See the current [Lean guide](lean/README.md) for precise limits.

## 1. The two commits in Appendix B

The article links the already published [combined script from edition five](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/blob/000a4c66ee078ba4b43a861b06d6ca786c7974d6/verify.py). The journal ran the [copy at the edition-six commit](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/blob/5bf37d40be65d583ad449b3fc6ffde152123fe7a/verify.py) in job `job-876367d66064`. Both copies have the same bytes. The two transcripts also agree byte for byte.

| File | SHA-256 |
| --- | --- |
| [verify.py](v6/verify.py) in both editions | `c9724ffa571149bd3df7e3a2194347d7091664ab2d7a4d7c8399e77e0a43fdff` |
| [expected.txt](v6/expected.txt) in both editions | `a1a96168e27db952fe858bf2cb91b31f0497fe828287c0c6c0fc98adbb6a97d3` |
| [table_excerpt.py](v6/table_excerpt.py) | `77fd801f342f5991af30c359f929debcc7a009a4f1c97d748bdf038e173d8967` |

The printed program uses combined-source lines 5–136 and 352–389, separated by a blank line. The final line calls `print(check_finite_caps())`. Its result is 16. The reference to four import lines in the introductory prose of Appendix B should read **five import statements from four standard-library modules**. Two statements import from itertools. The printed code is correct. The transcript following it covers the complete suite. The [workflow](../../../tools/lean-ci.sh) compares the original files, verifies hashes, checks the printed code and compares the transcript after line wrapping.

## 2. Source identification and dependence

The following locators identify the underlying works independently of the journal's automated bibliography match. The external registry association is outside the authors' control. The [source map](v6/source-map.json) and Appendix A identify the editions and contain the mathematical transcriptions.

| Source | Primary locator | Input used here |
| --- | --- | --- |
| Evertse (1984) | [NUMDAM catalogue](https://www.numdam.org/item/CM_1984__53_2_225_0/), [scan p. 5](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5), MR0766298, Zbl 0547.10008 | Theorem 2 on printed p. 228, with the normalization on pp. 225–226. The norm is the maximum over all conjugate coordinates. The estimate applies simultaneously to every nonempty subset of the chosen places after deleting zero subsums. |
| Matiyasevich (2010) | [POMI original](https://www.mathnet.ru/eng/znsl3816), [full text](https://www.mathnet.ru/php/getFT.phtml?jrnid=znsl&option_lang=eng&paperid=3816&what=fullt), pp. 79–81 | Equation (2) supplies exponential single-fold representation. Equation (6) isolates the one-exponent normal form, including its exponent among the unknowns. Section 6 also gives a route using the general exponential expression alone. The [journal version](https://doi.org/10.1007/s10958-010-0179-4) has pages 745–752. |
| Semënov (1984) | [Publisher record](https://www.mathnet.ru/eng/im1415), [English edition](https://doi.org/10.1070/IM1984v022n03ABEH001456) | English pp. 601 and 616–617, scan pp. 15 and 30–31. The compatibility tests concern effective periodic residues with preperiod and the boundedness or shifted domination of integer linear combinations of translates. Theorem 2 applies to the unary function. |

The basic sequence $A_n=nB^n$ has an elementary separation argument. A high sum with all indices at least $m$ is divisible by $B^m$. If nonzero, its absolute value is at least $B^m$. This removes dependence on the Evertse estimate **for this family**. Lemma 3.1 supplies the broader recurrence result.

## 3. Prior results and the two languages

[Karimov, Nieuwveld and Ouaknine, arXiv:2609.20415v1](https://arxiv.org/pdf/2609.20415v1#page=9), §1.4, introduce the nonnegative range on page 8. On page 9 the last positive-discriminant paragraph invokes the unary exponential function for multiplicatively dependent roots. The following zero-discriminant paragraph gives the repeated-root range example $n2^n$ and its recurrence $u_{n+2}=4u_{n+1}-4u_n$. The historical attribution concerns that version. It supplies neither an independent verification nor a current priority determination.

[Recovering time, version 2](https://certxiv.org/abs/certxiv:2612.00109v2), [Section 7 source](../time/v2/recovering-time-v2.tex), already proposes existential undecidability for the range and a fixed mixed system with one varying entry. In the fixed-query article the additional steps include the arbitrary-alternation upper bound, nonuniform versus uniform complexity, and single-foldness down to raw auxiliary columns. The [one-request reduction](one-call.pdf) is a subsequent strengthening of the call count relative to Section 7 of the fixed-query article.

## 4. Which unary tests enter a high key

Fix a disjunct and a high set $I$ in Section 4. For coordinate $j$ let $u_j(n_j)$ be the finite vector of individual outcomes retained when separating a transient, a periodic part or other index case for that coordinate. The stored field is exactly $(u_j(n_j))_{j\in I}$ in the original coordinate order. An empty list requires no field. Its entries and the joint sign and residue data must be witnessed by **the same high tuple**. The definition of the cutoff maximizes the minimum high index over that fiber.

For $j\notin I$ evaluate $u_j$ on the enumerated low index. Insert these low outcomes at their original positions and the stored high outcomes at positions in $I$. Compute bounded terms from the resulting full case vector. Use the high sign only when it dominates. On a zero high sum use the remaining terms, including the target. For residues add the low contribution and target modulo the required modulus. At $I=\varnothing$ every unary outcome is computed locally. Range nonnegativity conditions survive until they have been tested. The case $I=\{1,3\}$, for instance, restores $(u_1,u_2(n_2),u_3)$, with the second outcome evaluated on the low choice. This convention never requires a low variable to witness a high-table entry.

## 5. Formal interfaces and the next proof obligation

- **Template.** Each tag needs one fixed finite list of rows, one ordered list of raw columns, and one distinguished position for the numerical coefficient. Specializing the coefficient must leave every other coefficient and slot fixed. Use the allocation after Theorem 6.1 to fix the row order, including repeated pairs. Distinct slots may have equal values. Upon invalid decoding, return a default label zero and reject via the validity test. The realized test must check validity as well as equality to the claimed label. The current `Numerical.Realization` supplies a formula pair for every coefficient. That alone does not force the formulas to arise from one fixed row list.
- **Active values.** [Slots](lean/FixedQuery/Slots.lean) lists exactly the active vector in index order for each tag. The theorem quantifying over every column requires `Covers`, agreement of membership on valid events with the representation's value list. The [geometric argument](lean/FixedQuery/JumpGeometry.lean) separately needs an index bound on every actual active column. This is what the allocation must prove, including paths and power pairs. No test on inactive zeros can replace it.
- **Time.** [Clock](lean/FixedQuery/Clock.lean) now proves the inclusive first-halt condition from computable start, transition and readout functions. The clock stops at the first returned bit even if the underlying transition would later change it. The outstanding specialization is to a universal encoding of the stipulated multitape machines with the stated binary input convention and one transition per step.
- **Upper versus lower bounds.** The new [oracle proof](oracles.md) for the numerical two-record query avoids the general first-order upper-bound machinery once the arithmetic and index-window inputs are available. The upper bound for **all** first-order queries still needs a formal translation from arithmetic into the point language and the required effective automata. The general recurrence statement also needs the number-theoretic input.

Read the precise statements in the [declaration registry](lean/theorems.json). The additional formal work leaves the journal's original files unchanged.

## Supplement scope and adversarial checks

The supplement asks whether the two adaptive requests in Section 7 can be replaced by one computable request that works for **every** index of a correct ordinary program. The comparison is with Section 7 of the [sixth edition](v6/fixed-query-v6.tex). The strengthening concerns this reduction. Its novelty in the wider computability literature has yet to be established. It stays with the same research article.

The proof permits arbitrarily padded replies, empty and finite domains, and partial candidate programs that stall on earlier inputs. All rejection searches run independently. Each candidate can create at most one label. A correct reply may be executed repeatedly, but the postprocessor never requests another solver. A postprocessor required to halt on invalid replies would be a different claim. A second AI review checked those distinctions and the Lean statements. There has been no independent human review.

The [Lean statement](lean/FixedQuery/One.lean) isolates the program example, the general marked case and the recurrence application. Only the last needs the specific arithmetic representation. The general marked theorem takes a unique record for each label in the domain and no other records. A positive finite number of records per such label also suffices in the written argument. This relaxation has no separate formal claim.
