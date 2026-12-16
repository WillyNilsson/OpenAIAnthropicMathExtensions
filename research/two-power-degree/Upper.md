# Does the two-jump upper bound cover the repeated quadratic?

**Yes.** This note records an independent specialization for Willy Nilsson's project, 16 December 2026. Claude Fable flagged the difference between the integer-base theorem and the general statement. Codex checked the manuscript, extended the existing Lean argument and replayed the resulting proofs. The new upper bound uses no orbit-distribution result or number-field noncancellation theorem.

## Which statement applies?

In [Fixed Query v8](../frontier/decision/v8/fixed-query-v8.tex), Theorem 1.1 is about the specific predicate for $nB^n$. Theorem 1.2, labelled `general`, allows arbitrary monic integral recurrences in which any roots of unity have multiplicity at most one. Repeated roots away from roots of unity are allowed. The proof of the fixed-query and oracle claims is in Sections 2–3. The second proof route for the compiler is in Section 7.

For $\beta=(5+\sqrt5)/2,\ \gamma=(5-\sqrt5)/2$ the trace $T_n=\beta^n+\gamma^n$ has $T_0=2,T_1=5$ and $T_{n+2}=5T_{n+1}-5T_n$. The predicate is the range of $W_n=nT_n$, with annihilator $(X^2-5X+5)^2$. Both roots exceed one. Theorem 1.2 therefore covers the example as written. More importantly the special case has the following short proof of its arithmetic input and a dedicated Lean proof of the upper bounds.

## The separation proof for this particular sequence

Starting from $(2,1)$, iterate
$$
 (u,v)\mapsto(2u+v,u+3v).
$$
The first component is $T_n$ by the recurrence and its two initial values. Both components are bounded above by $2\cdot4^n$. The square of the matrix is
$$
 \begin{pmatrix}5&5\\5&10\end{pmatrix}.
$$
Thus $5^t$ divides both components at every index $n\ge2t$. This divisibility persists after multiplication by $n$.

At a cut take $t=2^{i+1}$. In a fixed signed comparison let $H\ge1$ bound the sum of absolute coefficients. The low terms use indices below $t$, the high terms indices at least $2t$, and the ordinary input allowance is $2^i$. Every nonzero high sum has magnitude at least $5^t$, whereas
$$
 2^i+2Ht\,4^t <5^t
$$
for large $i$. For example, put $t=4m$ and use $2\cdot4^4<5^4$ and $8H(1+m)<2^m$. The checked proof uses an explicit sufficient stage for the last inequality. A vanishing high sum leaves exactly the lower comparison. This handles cancellations with arbitrary signs and repeated indices. In particular there is no appeal to Theorem 1.1 with a nonintegral base.

## Why this proves computability and the oracle bound

Here is the logical route checked in Lean, with the older project code used as indicated.

1. Replace range membership by an index witness. Eliminate ordinary value quantifiers using the least witness in its congruence class. If subtracting a common modulus changes truth, some comparison changes at an assignment to the inner indices. This gives a finite set of candidate expressions. Recheck the entire inner formula on each candidate. The original syntactic translation is reused.
2. Arrange indices in dyadic blocks. Split a signed comparison at a missing block, keeping its ordinary part in the initial block. The separation inequality makes the high sign decisive unless zero. The remaining comparisons are local in a bounded window. The existing projection argument eliminates point variables and leaves a finite alphabet of computable block predicates. Input dependence is confined to a finite prefix. Beyond it one reads a suffix of a common computable word.
3. For each fixed formula, the suffix procedure needs only finitely many nonuniform decisions. Runs that start at different absolute times and states are identified if they ever meet at a common time in the same state. There are no more classes than states. The computer can advance until its run meets a stored representative. This proves existence of an ordinary decider at every arity.
4. For a coded formula seek a total program simultaneously returning the answers for every subcode and every environment. It exists by finite choice of the preceding deciders. Totality and the local truth equations, including parallel search for an existential witness, can be tested using the infinitude oracle. Induction on codes forces the table to be the correct one. Specialization gives the compiler. Evaluating its output at the zero environment gives truth for closed sentences.

The oracle in the actual statement is `FixedQuery.Jump.infOracle`, which answers whether a coded ordinary program halts on infinitely many inputs. Its degree is $0''$. The upper proof is a Turing reduction. The [converse](lean/Extensions/Descent.lean) now has a separate Lean proof. No truth-table upper reduction or running-time bound is asserted here.

## What was checked

The [replay instructions](lean/README.md) and [full declaration inventory](lean/theorems.json) specify the exact sources. In particular:

| Declaration | What it establishes |
|---|---|
| `FixedQuery.TraceFive.trace_formula` | The computable trace agrees with the real-root formula for all indices. |
| `FixedQuery.TraceFive.range_iff` | The actual predicate in the coded atomic language is the range of $n(\beta^n+\gamma^n)$. |
| `FixedQuery.TraceFive.cut` | The dyadic high-versus-low inequality with explicit starting stage. |
| `FixedQuery.TraceFive.every_fixed_trace_query` | For every finite arity and fixed query in the original syntax, its satisfaction predicate on all input vectors is computable. |
| `FixedQuery.TraceFive.compiler_upper` | The infinitude oracle produces ordinary total deciders for coded formulas. |
| `FixedQuery.TraceFive.truth_upper` | Coded truth is recursive in the infinitude oracle. |
| `Recurrence.Rigidity.middle_cell_bound` | At most $6^d$ distinct middle cells under the fixed-distance transport, bounds and common-displacement hypotheses of [Rigidity §3](Rigidity.md). |

The first six results concern the upper bound. The last is one component of the counting proof for the opposite direction. A shorter route to the full [quadratic lower bound](Quadratic.md) is now formalized through [the exact degree statements](lean/Extensions/Degree.lean). The new replay does not settle the one-jump proposal for arbitrary simple roots or check the Gaussian example.
