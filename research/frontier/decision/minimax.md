# Why revising the solver forever still costs half the answers

15 December 2026. A research note following [certXiv 2612.00110v2](https://certxiv.org/abs/certxiv:2612.00110v2), Sections 7–8. The third edition incorporates this follow-up. Willy Nilsson directed the research. ChatGPT and Codex developed the argument and Lean proofs. Priority and independent expert review remain open.

Each set in the subfamily studied here is empty, a finite initial segment, or all the naturals. For any one of them a constant or one cutoff gives a solver. The difficulty comes from supplying that solver given the parameter.

Imagine a computable compiler allowed to revise its proposal at every stage. It can issue different programs forever. It can even choose how slowly to expand the list of inputs on which it is judged. For one fixed parameter, on arbitrarily late rounds, at least half the answers up to a vanishing fraction will be wrong. Always alternating yes and no attains that rate. The lower bound continues to hold if a proposal can run forever on a positive input without penalty.

## Precise statement

Use ordinary program codes $e$ and their halting domains $W_e$. For each $e$, suppose a set of valid raw tuples is in bijection with $W_e$. The label of a tuple is its corresponding input $t$. Its anchor $a$ is a natural number with $a\ge t$. Define

$$
P_e(b)\ \Longleftrightarrow\ \text{some valid tuple has anchor at least }b.
$$

These hypotheses are explicit in [Compiler.Marked](lean/FixedQuery/Compiler.lean). They imply that $P_e$ is downward closed and is all of $\mathbb N$ exactly when $W_e$ is infinite. The proof below needs only this latter equivalence and downward closure. No effective map from labels to anchors is used.

Let $A(e,s)$ be any total computable proposer of ordinary program codes. The programs themselves may be partial. At stage $s$ test the inputs $0\le b<L(e,s)$, where $L$ is any total computable function. Write $R_{e,s}(b)$ if the proposed program terminates on $b$ with output zero, the rejection code. Count an error exactly when $R_{e,s}(b)$ disagrees with $\neg P_e(b)$. Write $E(e,s)$ for the number of errors on the tested prefix.

**Theorem.** For every such $A,L$ there exist one index $e$ and a finite $C$ such that

$$
\forall N\ \exists s\ge N \qquad 2E(e,s)+C\ \ge\ L(e,s).
$$

If $L(e,s)\to\infty$ for every $e$, then the worst-case limit superior of the error fraction is at least $1/2$. For the rule accepting even inputs only, on every line and every prefix, $2E(e,s)\le L(e,s)+1$. Thus the infimum over computable proposers of the supremum over indices of the limit superior is exactly $1/2$, for every such length rule.

The order of quantifiers matters. The index is chosen once after the proposer and the length rule are fixed. The bad stages may be very sparse. The lower bound concerns deterministic algorithms given the parameter and stage. There is no oracle of correct answers or additional sample stream.

## Proof

A stage is a hit if at least half of its inputs are rejected. This event is computably enumerable, including on partial programs. Dovetail the finitely many runs until the threshold is met. If enough runs eventually reject, some common finite fuel witnesses that fact.

Use Kleene's recursion theorem to obtain a program with code $e$ that on input $b$ halts exactly if there exists a hit at some stage $s\ge b$ for the proposer at that same $e$. Dovetail the searches over stages and fuel. This definition never asks what $P_e$ is. The program has infinite domain precisely if hits occur arbitrarily late.

* If hits occur arbitrarily late, $P_e$ is everywhere true. Every rejection is wrong. Take $C=0$ on hit stages.
* Otherwise $P_e$ is bounded, say all positive inputs are below $n$. Eventually fewer than half of the inputs are rejected. At most $n$ nonrejections can be correct. Take $C=2n$.

For the matching upper bound, split a prefix at the end of its positive segment. The odd indices before the cut and even indices after it are the errors. The two counts sum to at most $\lceil L/2\rceil$. This includes the empty line and both extreme cuts.

[Minimax.lean](lean/FixedQuery/Minimax.lean) checks the finite inequalities, their quantifier order, the self-referential program and the specialization to the two-answer family. [Majority.lean](lean/FixedQuery/Majority.lean) proves the computable finite-fuel test and its exactness. [Half.lean](lean/FixedQuery/Half.lean) proves the counting inequalities. The limit-superior reformulation above follows by division for lengths tending to infinity. The Lean statements are the integer bounds.

## What changes for the paper

For the single pair of templates in Theorem 8.1, specialize to programs emitting just positive-tag events for their halting domains. The positive answer is then $P_e$. The same lower bound applies at coefficients obtained by this computable specialization. The theorem does not assert that every coefficient yields an initial segment. The matching upper bound concerns the initial-segment subfamily.

[Revision.lean](lean/FixedQuery/Revision.lean) separately rules out eventual perfect correctness even on computable windows that are merely unbounded. It builds a program that halts on $b$ exactly when some proposal rejects $b$ on a round testing $b$. [Limit.lean](lean/FixedQuery/Limit.lean) and [Learning.lean](lean/FixedQuery/Learning.lean) give another route through an explicit non-limit-computable predicate and arbitrary finite lists of eventually correct guesses.

The distinction between convergence of program texts and eventual semantic correctness is familiar in [learning in the limit](https://d-nb.info/1293371823/34#page=19). Here the proposer receives a program parameter rather than a presentation of the target language. The exact lower bound follows from a general diagonal argument. Its application to the arithmetic in the paper still requires the marked representation from Theorem 6.1 and the effective positive-tag specialization. Those steps are written proofs. No novelty claim is made for the abstract diagonal principle.
