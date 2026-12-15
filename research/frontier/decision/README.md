# Every fixed query is computable, but the theory needs two jumps

[Eighth edition on certXiv](https://certxiv.org/abs/certxiv:2612.00110v8) · [PDF](v8/fixed-query-v8.pdf) · [LaTeX](v8/fixed-query-v8.tex) · [Response](v8/RESPONSE.md) · [Evidence](v8/Evidence.md) · [How to replay Lean](lean/README.md)

[One matrix entry on certXiv](https://certxiv.org/abs/certxiv:2612.00115v3) · [Paper](entry-v3/one-entry-v3.pdf) · [Full labeled statement](lean/FixedQuery/Article.lean) · [Response](entry-v3/RESPONSE-v3.md) · [Source crosswalk](entry-v3/Evidence.md) · [Release](https://github.com/WillyNilsson/one-entry-lean/tree/b31a99e4402af14846fa05932a445d2b21c4760e)

## What has changed

Suppose someone gives you a question about addition, order and the list $0,2,8,24,64,\ldots$. The question may have numerical inputs and arbitrarily many alternating quantifiers. Once you fix the question, an ordinary program exists that will always give the right answer. If you ask for a program that takes the question itself and returns such a program, even an oracle for ordinary halting is insufficient. Exactly the second jump suffices.

The proof of the upper bound uses a finite list of subquestions. There is some total program answering them all because each one has an algorithm. To test a candidate, check that its answers to the compound questions agree with its own answers on the children. A positive existential answer needs a finite run witnessing success. A negative answer must withstand every proposed finite run. This puts the whole test at the second level of the arithmetical hierarchy, even when the question has many alternating quantifiers. See [the satisfaction equations](lean/FixedQuery/TarskiUpper.lean) and [program selection](lean/FixedQuery/Tarski.lean).

In the reverse direction, one coefficient codes a program. [The direct construction](lean/FixedQuery/DirectMarker.lean) represents the inputs on which it halts by complete solutions. A [query about a threshold](lean/FixedQuery/SentenceBind.lean) accepts every threshold exactly when that set is infinite. The lower bound exploits the requirement to output a solver. A single truth value at a single threshold does not reveal infinitude.

| Question | Lean endpoint | Scope |
| --- | --- | --- |
| Can a fixed formula always be evaluated? | [every_fixed_query](lean/FixedQuery/FixedDecider.lean) | All bases at least two, arities and quantifier depths. |
| What if the formula is input? | [compiler_degree and truth_degree](lean/FixedQuery/SentenceDegree.lean) | Turing equivalences on one explicit numbering. Even a compiler promised only positive formulas has this degree. No polynomial-time guarantee in the formal statement. |
| What about asking only for the truth of a positive existential question? | [positive_complete](lean/FixedQuery/SentenceComplete.lean) | Computably enumerable and many-one complete for that class. The same file gives truth-table hardness for full truth. |
| Can the winning tuple be unique on both answers? | [classification](lean/FixedQuery/Classification.lean) and [arbitrary_cost](lean/FixedQuery/TapeCost.lean) | Whole leading tuples, with no free unused coordinates. No uniqueness for the universal block. |
| Can witnesses stay very large when the answer is always yes? | [uniform_long](lean/FixedQuery/AllTargetMatrix.lean) | Fixed dimensions before the computable bound. A shared coefficient occurs twice. One right-hand side varies. |
| Is the marked coefficient literally the supplied number? | [marker_exact](lean/FixedQuery/Pivot.lean) and [article_fibers](lean/FixedQuery/Article.lean) | A forced duplicate eliminates any offset in the power-input family. The separate direct family uses the program number itself, including zero. |

The nonadaptive upper reduction for sentence truth, the particular jump numbering, polynomial bit complexity, the general recurrence theorem, the finite-fiber upper bound and the complete three-column implementation remain partly or wholly outside Lean. [The proof guide](lean/README.md) records the exact boundary. Human review and priority questions remain open.

## Edition history

[Seventh edition](https://certxiv.org/abs/certxiv:2612.00110v7) · [Paper](v7/fixed-query-v7.pdf) · [LaTeX](v7/fixed-query-v7.tex) · [Review response](v7/RESPONSE.md) · [Evidence](v7/Evidence.md)

[Matrix paper v2](https://certxiv.org/abs/certxiv:2612.00115v2) · [PDF](entry-v2/one-entry-v2.pdf) · [Earlier standalone declaration](entry-v2/Article.lean) · [Response](entry-v2/RESPONSE.md) · [First edition](one-entry.pdf) · [Admission](one-entry-admission.md)

[Journal records](../../publications.json) pin the individual edition commits. The seventh fixed-query archive contains 111 local modules and the third matrix archive contains 112. The current proof development contains 134. All three include the same 28 imported OpenAI modules. Counts concern proof files, including supporting arguments.

## Supplement after the sixth edition

[One compiler request decides infinitude](one-call.pdf) · [LaTeX](one-call.tex) · [proof in Lean](lean/FixedQuery/One.lean) · [oracle classification](oracles.md) · [response to the sixth review](review-v6.md)

A single request for any correct ordinary solver suffices where the article used two. The result for tails of halting domains is unconditional and one call is optimal. The [arithmetic realization](lean/FixedQuery/Marker.lean) now discharges the representation premise of the supplement. The [expanded verification guide](lean/README.md) records the exact extra conditions for each result. The public journal snapshot retains its own proofs.

## Journal editions

[Sixth edition on certXiv](https://certxiv.org/abs/certxiv:2612.00110v6) · [PDF](v6/fixed-query-v6.pdf) · [LaTeX](v6/fixed-query-v6.tex) · [review response](v6/RESPONSE.md) · [selected types and transcript](v6/Evidence.md) · [complete review tree](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/5bf37d40be65d583ad449b3fc6ffde152123fe7a) · [decision](v6/decision.json)

Page 23 gives the theorem-by-theorem map of the separate [Lean verification](lean/README.md). Section 4 handles empty ranges separately within each conjunction. Appendix A lists primary sources. Appendix B prints the three-column program and the combined output. Running [the printed control](v6/table_excerpt.py) gives 16. The journal replayed the [full finite suite](v6/verify.py). At that revision the full theory theorem and arithmetic realization still required formal proofs.

[Fifth edition](https://certxiv.org/abs/certxiv:2612.00110v5) · [PDF](v5/fixed-query-v5.pdf) · [LaTeX](v5/fixed-query-v5.tex) · [review response](v5/RESPONSE.md) · [selected types and transcript](v5/Evidence.md) · [complete review tree](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/000a4c66ee078ba4b43a861b06d6ca786c7974d6) · [decision](v5/decision.json)

The fifth edition makes the matrix an explicit compiler input in Proposition 8.3, separates the transformed rows from the original coefficients and adds the written circuit allocation lemma after Theorem 6.1. The preceding PDF incorrectly said third edition on its date line. The publication record distinguishes those versions. The proof inputs and formal scope are unchanged from version 4.

[Fourth edition](https://certxiv.org/abs/certxiv:2612.00110v4) · [PDF](v4/fixed-query-v4.pdf) · [LaTeX](v4/fixed-query-v4.tex) · [six requests addressed](v4/RESPONSE.md) · [decision](v4/decision.json) · [edition-specific proofs and replay](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/d11085e97984296c8e6ecaf252e0ffaeb1cbd927/frontier/fixed-v4)

The fourth edition adds Corollary 6.2, the table projection and a primary-source appendix. Read [Numerical.lean](lean/FixedQuery/Numerical.lean) for the combined theorem under the arithmetic realization hypothesis used in that edition. The stage program and its exhaustive trace, the actual numerical record tests and the real infimum–supremum equality are now proved from explicit premises. The [coverage map](lean/README.md) specifies each premise. certXiv ran the [finite tests](v4/verify.py) under TCB-2. The Lean project has a separate local audit.

[Third edition](https://certxiv.org/abs/certxiv:2612.00110v3) · [PDF](v3/fixed-query-v3.pdf) · [LaTeX](v3/fixed-query-v3.tex) · [six referee requests](v3/RESPONSE.md) · [publication decision](v3/decision.json) · [archived proofs and replay](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/dbf4312c905e79bab8789058fae28c33b407c665/frontier/fixed-v3) · [scope of the Lean proofs](lean/README.md)

[First edition on certXiv](https://certxiv.org/abs/certxiv:2612.00110v1) · [PDF](fixed.pdf) · [LaTeX](fixed.tex) · [publication decision](decision.json) · [admission and audit](ADMISSION.md)

[Second edition](https://certxiv.org/abs/certxiv:2612.00110v2) · [PDF](v2/fixed-query-v2.pdf) · [source](v2/fixed-query-v2.tex) · [answers to the referee](v2/RESPONSE.md) · [Lean coverage and replay](lean/README.md)

**Version 2 and later work.** Both answers can be given unique leading records for every parameter, including ties and the empty system. A second record forces a large coordinate in the designated presentations. The revised article also proves the direct cutoff algorithm. Its [finite journal replay](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/d1d3bf71ab7014a89e671a5949ff8b7c71b03f65) passed as TCB-2. The [theorem-specific deposit](https://certxiv.org/lean/lean-e515174352561983dcbcc0aav1) archives the proof of Theorem 1.3. Lean checked it locally under the project's locked dependencies. The journal's Lean profile does not cover this build.

[Theorem 8.4](minimax.md) in the third edition permits a compiler to propose new solvers forever. In the initial-segment family a worst-case error rate of one half is optimal on growing test prefixes, even when a nonterminating computation gets credit on a positive input. Its original formal application took the arithmetic representation as a hypothesis. The journal replayed all ten finite checks at commit dbf4312c90. The Lean proof of Theorem 1.3 and conditional integer bounds for Theorem 8.4 have a [separate registry](lean/theorems.json).

Willy Nilsson directed the research. ChatGPT and Codex developed the proofs, software and manuscript. These are proposed written results. For the first edition the journal replayed the finite checks at [729315dd9d](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/729315dd9db1817355f30c0fe9f8f357e6c47d6b/frontier/decision). No independent human review, priority determination or proof-assistant verification of the full arguments is claimed.

## What changes when you add the index?

Suppose a program can add natural numbers, compare them and ask whether a number occurs in a given list.

| List | What the proposed proof gives |
| --- | --- |
| $0,2,8,24,64,160,\ldots$, the values $n2^n$ | Every fixed first-order question has an algorithm for all numerical inputs. Producing the algorithms uniformly requires the second jump. |
| $0,3,10,27,68,165,\ldots$, the values $n2^n+n$ | Three consecutive readings recover the actual index. A fixed formula defines multiplication, so even the halting set can be defined. |

The distinction is between fixing a formula and fixing its inputs. In [the earlier construction](https://certxiv.org/abs/certxiv:2612.00109v2), changing a matrix coefficient changes the formula. Varying the right side is a numerical input to a fixed formula. Section 2 reduces arbitrary alternating quantifiers to a question about an infinite word. The upper bound in Section 3 applies to finite families of integer recurrence ranges with only simple roots of unity. Section 8 shows that no one computable time bound covers every fixed query, even with one alternation. Each individual question still has its own computable bound.

## Adversarial review of the starting claims

| Claim reviewed | Stress point and disposition |
| --- | --- |
| Theorem 3, unique witness | [Section 6](fixed.tex) uses the single-fold **exponential** theorem of Matiyasevich. The paired readings, strictly ordered cumulative gaps and the equation $D=C+B^C$ leave no free padding. Each square displacement is unique. All intermediate gates and auxiliary variables are required. No defect found. |
| Theorem 5, infinite entry | Proposition 7.1 uses simultaneous row signs. If only finitely many inputs are accepted, uniqueness prevents infinitely many different paddings for one input. Conversely unbounded inputs force the least index to grow. This is a result about specified rows regardless of elimination strategy. |
| Theorem 6, compilation | Section 7 works with any compiler returning ordinary total programs. A compiler oracle first decides nonemptiness at zero, then uses that recovered halting capability to ask whether a search for a rejected target terminates. The second step would be invalid for outputs allowed to retain the oracle. |
| Upper bounds | A single cut serves all rows. Keep original nonnegativity when projecting signed sequences. In the alternating proof, the nearest retained point fixes the eliminated block. Recompute the entire finite automaton run on each estimated cut. Resuming at an old state would invalidate the proof. |

The original finite controls reproduced exactly, including 5,360 compiler queries and 251,900 candidate exponents. The public tests below are a separate implementation. The arithmetic proof is an existence result. It supplies no small explicit universal matrix.

## Use the solver

The new [compiler](front.py) and [table algorithm](three.py) accept up to **three** restricted columns with arbitrarily many ordinary columns. All unknowns are natural numbers including zero. Targets and matrix entries are signed integers. Column indices start at zero. Preprocessing may be expensive.

```python
from front import solver

accepts = solver([[1, -3, 0], [0, 1, -1]], [0, 1], B=2)
print([b for b in range(16) if accepts([0, b])])  # 0 through 8
```

[Three-column proof and genuine three-column example](three.md) · [Uniform time bound without ordinary columns](fast.md) · [Up to five restricted columns with a halting oracle](k5.md). The last two are additional written arguments. The optimized complexity bound describes a refinement beyond the accompanying implementation. Ordinary compilability for all four-column systems remains open here.

[Comparisons on named indices](sign.md) are a different problem. Once ordinary addition of indices is available, a single four-term relation suffices for multiplication by 28 uses of the same comparison. This result gives no four-column hardness for unnamed values.

## Reproduce the checks

Use Python 3.10 or later in this directory.

```sh
set -eu
(cd v2 && sha256sum --check SHA256SUMS && python3 -I -S -B verify.py | diff -u expected.txt -)
python3 -I -S -B v2/package_drift.py
sha256sum --check SHA256SUMS
python3 bundle.py | diff -u verify.py -
python3 -I -S -B verify.py | diff -u expected.txt -
python3 -I -S -B -O verify.py | diff -u expected.txt -
```

[Compiler tests](three_checks.py) cover 750 target queries and 263,424 signed triples. [Marker tests](markers.py) evaluate large witnesses in sparse form, including deliberate errors. [Block tests](blocks.py) exercise cancellation, projection, synchronized runs on periodic words and drift recovery. [Index tests](sign_controls.py) include 5,000 multiplication examples. [Exact output](expected.txt) records the scope. Typeset the paper with three passes of pdfLaTeX.

## Handoff

Independent review should check the match between syntax and semantics in Sections 2 and 8, the general separation theorem, the complexity bounds and the single-fold input. The next formal targets are the code-level truth-table reduction, compilation for arbitrary coded formulas and polynomial-time accounting. The unrestricted four-column algorithm remains separate. These claims are outside the root Extensions count.
