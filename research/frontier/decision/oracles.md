# How hard is it to produce a cutoff?

A supplement to [Every fixed query is computable, but the theory needs two jumps](https://certxiv.org/abs/certxiv:2612.00110v6), 15 December 2026. Willy Nilsson directed the research. ChatGPT and Codex developed the proofs, software and text.

## A theorem independent of the recurrence construction

Take a program $e$. On input $b$ ask whether $e$ halts on **some** input $i\ge b$. Call this predicate $P_e(b)$. If the halting domain is empty the answer is always no. If it is infinite the answer is always yes. Otherwise one integer, the largest input on which the program halts, determines every answer.

**Theorem.** Let $O$ be any set of partial numerical oracles. An algorithm using $O$ can take $e$ to the code of an ordinary total decider for $P_e$ if and only if $O$ can decide whether a program halts on infinitely many inputs. The ordinary halting oracle is strictly weaker. Both assertions have Lean proofs with no arithmetic representation hypothesis.

See [`tail_degree` and `strict_oracles`](lean/FixedQuery/JumpCanonical.lean). The oracle model is Mathlib's `Nat.RecursiveIn`. We use zero for an affirmative answer from an oracle and zero for **rejection** by an output program. [`Compiles`](lean/FixedQuery/Jump.lean) fixes the quantifiers. One oracle procedure must produce the program code for every parameter. Its output programs have no oracle.

### From two calls to one

Given $e$, compile $P_e$ and call the resulting program $d$. Form a program $r$ that ignores its input and searches for a number rejected by $d$. The search proceeds in order since $d$ is total. Compile $P_r$ and run this second program at zero. It rejects exactly when $r$ halts nowhere, which happens exactly when $e$ has infinite domain. This is a reduction using two adaptive calls. A sharper construction needs **one** call.

Read [One compiler request decides infinitude](one-call.pdf) or the [Lean proof](lean/FixedQuery/One.lean). Write $r(c)$ for the first rejected input reached by program $c$ in a sequential scan from zero. The scan can stall. Request a solver for the tail of the enumerable set

$$
V_e=\{b:\exists i\in W_e,\ \exists c\le i,\ r(c)\downarrow=b\}.
$$

Given any correct response with program number $d$, race two searches. The first looks for $i\in W_e$ with $i\ge d$. The second looks for $r(d)$. If both succeeded then the second search would put its own rejected input into $V_e$, a contradiction. When $W_e$ is infinite the first succeeds. When $W_e$ is finite, finitely many program numbers contribute at most one value each, so the second succeeds. This works even if a label $b$ is replaced by any anchor at least $b$, provided the finite case still gives only finitely many records. `One.one_marked` uses unique records. `One.one_line` and `One.one_witness` specialize it under the arithmetic realization. The one-call bound is for reducing infinitude to a solver request. The reverse construction below may use more than one oracle query.

### Why the infinitude oracle suffices

The same construction works for **every** uniformly computably enumerable family of downward closed sets of natural numbers. Suppose $P(x,i)$ is equivalent to $\exists w\,T(x,i,w)$ with $T$ computable. For each $x$ look for the least successful stopping test. Test zero asks $\forall i\,P(x,i)$. Test $k>0$ asks $\neg P(x,k-1)$. Both fit a single computable $\Pi^0_2$ matrix. Some test succeeds. Zero means the whole line, one means the empty line, and a larger least $k$ means precisely $i<k-1$.

The [normal form proof](lean/FixedQuery/JumpNormal.lean) reduces every such matrix to infinitude by one computable query and gives the reverse normal form. The search for the first successful test can make several queries. The [code factory](lean/FixedQuery/JumpCut.lean) specializes an ordinary program to that stopping index. This proves [`initial_segments`](lean/FixedQuery/Jump.lean).

### Why ordinary halting fails

[`relative_limit`](lean/FixedQuery/JumpLimit.lean) proves by induction on relative recursion that if each oracle has computable guesses stabilizing at every defined argument, every relative computation has such guesses wherever it is defined. Minimization needs stabilization only at finitely many arguments up to and including the first successful test. A stage bound keeps each guess computable.

[Ordinary halting](lean/FixedQuery/JumpHalting.lean) has such guesses by finite simulation. [Infinitude does not](lean/FixedQuery/Limit.lean), by diagonalization against a purported converging approximation. The reverse reduction from halting to infinitude is also formalized. These proofs establish strictness and completeness for computable $\Pi^0_2$ matrices directly. [Jump.second_jump](lean/FixedQuery/Second.lean) now proves the exact equivalence with deciding all domains relative to ordinary halting. The project does not build the entire hierarchy of iterated jumps.

## Returning to the two answers

The next claims use the explicit [arithmetic realization](lean/FixedQuery/Numerical.lean) of Sections 6–8. [Wiring.realization](lean/FixedQuery/Marker.lean) now constructs it from the sequence, including both slot coverage and the index window.

1. For a coefficient $z$, let $L_z(b)$ mean that some valid event of either tag has anchor at least $b$. [`line_ce`](lean/FixedQuery/JumpLine.lean) supplies a computable certificate check using the presentation. Every $L_z$ is downward closed. Its compiler therefore has exactly the infinitude degree by [`line_degree`](lean/FixedQuery/Jump.lean) and the two positive-only specializations in the lower bound.
2. Now take the actual two-record answer $D_z(b)$ of Section 8. The lower bound still holds because all events in those specializations have tag one. For the upper bound we need a uniform decision procedure for whether **one specified key** occurs. Compile $L_z$ first. The ordinary output program rejects when the tail is empty. Otherwise it searches increasing keys starting at $2b$ and returns the first occupied key modulo two. The key $2a+j$ incorporates the tie rule. The existence of the second record and uniqueness of both follow separately from the numerical matrix proof. See [`key_factory`](lean/FixedQuery/JumpSearch.lean) and [`witness_degree`](lean/FixedQuery/JumpWitness.lean).
3. [`key_decidable_iff`](lean/FixedQuery/JumpKey.lean) identifies the needed bound. At each occupied key a computable upper bound on the code of one certificate suffices. Conversely a key test allows a search that stops immediately for an absent key and otherwise finds a certificate. No effective bound on the first occupied key above an arbitrary threshold is assumed.

### A cubic bound from the written allocation

Let $a=A_N=NB^N$ be an anchor. Every working position $r$ satisfies $r\le N+D$. Each pair ends at $r$ or $r+D+c_i$ with $c_i\le C$. Since $D+C<N$, both indices in every pair are at most $3N$. Consequently every raw entry is at most

$$
A_{3N}=3N B^{3N}\le 3(NB^N)^3=3a^3.
$$

This includes copies, path intermediates, square starts and zero moves. The program number is bounded by the coefficient, the label by the anchor and the anchor by the key. A finite box thus bounds all the witness coordinates. [`box_bound`](lean/FixedQuery/JumpBox.lean) computes a majorant even if the encoding of tuples is nonmonotone.

[`geometric_degree`](lean/FixedQuery/JumpGeometry.lean) proves the exact compiler equivalence for the two-record query from the arithmetic realization and the index-window property. The proof checks the block inequality and its consequences. [Classification](lean/FixedQuery/Classification.lean) supplies the rows and geometry for every active slot. The bound is in the value of the anchor. It gives no polynomial time guarantee in its binary length.

## What this settles about witnesses and time

The [clock proof](lean/FixedQuery/Clock.lean) constructs the bounded simulator from a computable numbering of deterministic transition systems. It proves that a bit is reported exactly when the original machine first halts with that bit within the inclusive budget. At a single coefficient, every winning record has a designated coordinate exceeding the requested bit-length bound, and every machine misses the time target or the right answer on arbitrarily long inputs. This uses the arithmetic realization and the specified transition model. [Tape.arbitrary_cost](lean/FixedQuery/TapeCost.lean) instantiates the construction for actual finite multitape machine descriptions and canonical binary input.

For the other direction of the compiler argument, [`Slots.high_iff`](lean/FixedQuery/Slots.lean) quantifies over each actual coordinate of the right-hand tuple at the positive specializations. [Tag.covers](lean/FixedQuery/Tag.lean) proves the required relation to the presentation's list. The [review crosswalk](review-v6.md) records the remaining proof tasks. No priority determination or independent human review is claimed.

## More information from one compiler response

The [profile theorem](lean/FixedQuery/OneProfile.lean) returns zero for an infinite domain. Otherwise it returns one plus the least evaluation budget that already gives the entire finite graph. For a finite domain the encoding of any correct solver returned to the designated request is itself an adequate budget. The converse construction obtains an ordinary solver from one profile. The reduction from an arbitrary correct reply uses a partial postprocessor guaranteed to terminate on valid replies.

The reverse information requirement is substantial. [OneMenu](lean/FixedQuery/OneMenu.lean) rules out a computably enumerable list of candidate codes with only finitely many distinct codes per input and at least one correct solver for each input. A partial procedure may repeat codes or diverge. In [Adaptive](lean/FixedQuery/Adaptive.lean) a procedure receives symbols from a fixed finite alphabet. If it compiles correctly, it exceeds every computable input-dependent bound on the number of replies for arbitrarily large inputs. The oracle can be arbitrary. The proof enumerates every short transcript and uses the finite-list obstruction. This counts answers, independently of running time or the cost of evaluating the returned solver.

[Tuple.degree](lean/FixedQuery/Tuple.lean) proves that printing both numerical records, including inactive fields, has the same compilation degree as producing the decision algorithm. The chosen family is fixed for the base. These results do not supply a uniform compiler for all first-order formulas.
