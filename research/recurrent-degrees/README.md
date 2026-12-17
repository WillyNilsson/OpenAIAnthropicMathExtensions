# Two power predicates and the range of an integer recurrence

**Research handoff, 17 December 2026.** This extends [the two-power argument](../two-power-degree/README.md) and [the classification proposal](../two-power-degree/Classification.md) at [the parent revision](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/5989627f90005f02ef6de9cc6405d0e2d7d0a7ba/research/two-power-degree).

| Question | Lean result | Open work |
| --- | --- | --- |
| Do $2^{\mathbb N}$ and $3^{\mathbb N}$ together give exactly one jump? | **Yes.** [Extensions.Exact.two_powers](unified/Extensions/Exact.lean) gives exactly $0'$ for truth and compilation with named predicates or their unlabelled union. Every fixed query has an ordinary decider. | The stronger nonadaptive upper bound remains separate. |
| Can a pool made entirely of thin branches define multiplication? | [ThinRecurrence.realized](unified/Extensions/ThinRecurrence.lean) proves the sequence and range. [ThinFourier.multiplication](unified/Extensions/ThinFourier.lean) proves the decoder under an explicit finite Fourier estimate. | [The written counterexample](ThinPool.md) gives the estimate and checks all normalized branches. The single-angle question remains open. |
| What if the powers share an exponent, as in $2^n+3^n$? | [TwoRoots.lower](unified/Extensions/TwoRoots.lean) proves halting hardness. [Synchronized.sum_degree](unified/Extensions/Synchronized.lean) proves the matching upper bound **conditional on `Geometry`**. | [The written proof](Synchronization.md) gives the bound on rejected shifts and the sparse covers. Both still need formal proofs. |
| Can we classify all second-order equations with integer roots and arbitrary initial values? | [SignedRoots.all_split](unified/Extensions/SignedRoots.lean) proves a complete reduction to the computable case, a weighted power, or a synchronized sum. [SignedRoots.decidability](unified/Extensions/SignedRoots.lean) decides which cases are decidable for signed binary/ternary roots. | [The degree table](Synchronization.md#7-classification-for-a-split-equation-of-order-two) combines this reduction with written arguments for synchronized sums and a separate Lean project for weighted powers. |
| Can an unlabelled union of affine geometric progressions be classified? | **Yes for surviving bases in $\{2,3\}$**, even with an eventually periodic mask. [Extensions.Exact.classification](unified/Extensions/Exact.lean) proves decidability with at most one surviving base and exactly $0'$ with both. | Other bases and masks outside the periodic setting remain separate questions. |
| Which split recurrences have infinite nonnegative range? | [Parity.infinite_iff](unified/Extensions/Parity.lean) decides this for **all orders with integer roots**. For nonnegative roots [Trim.classify](unified/Extensions/Trim.lean) gives a computable case or one canonical reference predicate. | A general degree rule for the reference predicates and for pooled signed branches remains open. |
| Do active roots, multiplicities and leading signs suffice? | **No.** [ResidueMask](unified/Extensions/ResidueMask.lean) gives a positive family with minimal polynomial $(X^2-1)^3$ ranging from decidability to true arithmetic as one constant changes parity. | A classifier needs to account for covered residue classes. |
| What is the obstacle to testing range finiteness in general? | [Parity.ultimate](unified/Extensions/Parity.lean) and [Ultimate.finite_iff](unified/Extensions/Ultimate.lean) prove the two reductions to and from Ultimate Positivity. [Ultimate.progression](unified/Extensions/Ultimate.lean) proves the Skolem–Mahler–Lech property for integer recurrences. | Deciding degrees alone has no demonstrated implication for Positivity. |
| Can the minimal equation alone classify **arbitrary** ranges? | **No.** [Extensions.Obstruction.extremes](unified/Extensions/Obstruction.lean) gives two strictly positive sequences with identical annihilators that differ by at most one at each index. One range is decidable and the other defines true arithmetic. | A general classification must use information beyond the equation. |
| Can an equation determine the degree of a range? | **Yes for eventually strictly increasing sequences sharing a minimal equation.** There are finite sufficient tests for true arithmetic, reductions from the weighted language and a halting lower bound. The common-divisor upper bound applies even without monotonicity. | These tests do not exhaust the possibilities. A general classification of arbitrary recurrence ranges remains open. |

Throughout, $0'$ denotes the ordinary halting degree and $0''$ its jump. The language on $\mathbb N$ uses addition, order, numerals and the stated unary predicates. A compiler receives a formula and returns ordinary code that decides satisfaction on **all** assignments. Only the compiler may consult an oracle. [The coded semantics](lean/Extensions/Substitution.lean) use the decision project's pairing and variable stack. Truth evaluates at the zero assignment, equivalent to closing free variables with zero. The hard instances in the reductions have assignment-independent truth values.

## Thin branches and the two standalone drafts

The [fifteen-row construction](ThinPool.md) tests the proposal that thin ranges do not raise the degree of a pooled predicate. Each row has an exponential leading phase with maximum zero. Three independent rotations give simultaneous visits at equally spaced indices. Two arithmetic progressions with a common anchor recover a partial square graph for each rotation. Taking second differences then defines every square. This gives a written counterexample to unrestricted thin-only decidability. [Section 5](ThinPool.md#5-formal-verification-scope) identifies the exact hypothesis that remains in Lean. Run `python3 -I -S -B thin_pool.py` here for finite checks.

The [two-power draft](https://github.com/WillyNilsson/two-powers-one-jump/tree/bc16e181e3765dbc7a1d701c345c4671e7429d87) and [repeated quadratic draft](https://github.com/WillyNilsson/quadratic-trace-two-jumps/tree/d7e6c8ed3ed0ddd5dc48aa08f49b4d36380591d5) each have a standalone root Lake project, a manuscript and a passage-to-declaration map. Neither manuscript relies on the thin-branch construction or the synchronized upper bound. These are GitHub source records. Journal status requires a separate receipt.

## Arbitrary order

[The normal form and finiteness note](NormalForm.md) gives the reductions, the counterexample, the finite interpolation argument for repeated values and instructions for [the new tool](normal_form.py). For a split equation of order $r$, the signed range test uses at most the first $2r$ terms. For nonnegative roots the first $r$ already determine the active list and select the canonical predicate or the finite case.

## Signed recurrences with two integer roots

For $u_{n+2}=(r+s)u_{n+1}-rsu_n$ with $|r|\le |s|$, put $d_t=u_1-tu_0$. [The checked reduction](unified/Extensions/SignedRoots.lean) uses just the initial pair and the roots. No eventual growth or minimality promise is required.

* Unless $|r|\ge 2$, $r+s\ne0$, $d_rd_s\ne0$ and $(s<0\text{ or }d_r>0)$ all hold, the range theory and compiler are computable.
* Otherwise use $(p,q)=(r,s)$ for positive roots and $(r^2,s^2)$ when a root is negative. The whole range has the strength of $np^n$ when $p=q$, or of $p^n+q^n$ when $p<q$. The Lean translations preserve every assignment. A common positive power in the distinct case can still give a computable theory.

For example, the signed initial vectors $(2,5)$ and $(1,3)$ for $u_{n+2}=5u_{n+1}-6u_n$ give $2^n+3^n$ and $3^n$. The first is provably undecidable, the second provably decidable. [TwoRoots.repeated_codes](unified/Extensions/TwoRoots.lean) connects the repeated case to the existing [two-jump result](../frontier/decision/lean/FixedQuery/SentenceDegree.lean) for the weighted language. The combined checker verifies the reductions and leaves the separate weighted degree proof in its original project.

[The proof for synchronized sums](Synchronization.md) gives a written classification for independent and dependent integer bases. For the one-jump upper bound the Lean argument starts at [Synchronized.Geometry](unified/Extensions/Synchronized.lean). It requires a filter of shifts with elementary return and divisibility properties and a [sparse-row cover](unified/Extensions/SparseRows.lean). The file states these inputs without quantified formulas or computability hypotheses on the colors. [Paths](unified/Extensions/Paths.lean) builds neighborhoods, [Bands](unified/Extensions/Bands.lean) treats signs, [Projection](unified/Extensions/Projection.lean) handles quantified witnesses, and [WindowBound](unified/Extensions/WindowBound.lean) and [SearchHeight](unified/Extensions/SearchHeight.lean) give the coded compiler. [Rotation.supply](unified/Extensions/Rotation.lean) proves the simultaneous return count. [Synchronized.geometry_of_rotation](unified/Extensions/Synchronized.lean) supplies the filter and periods given a bound on rejected shifts. **That bound for the good cuts and the construction of sparse covers are still written arguments.** See [the comparison with Sturmian codings](Synchronization.md#what-the-rotation-argument-proves-in-lean).

Run [the diagnostic](split_order_two.py) from this directory. The lists contain the two initial values and the two coefficients in increasing shift order. Nonsplit equations are rejected. The result separates the written degree from the checked reduction.

```sh
echo '{"initial":[2,5],"coefficients":[-6,5]}' | python3 -I -S -B split_order_two.py
echo '{"initial":[0,2],"coefficients":[-4,-4]}' | python3 -I -S -B split_order_two.py
python3 -I -S -B check.py
```

The tests compare 4,459 signed examples with the closed forms, the reduction test, the normalized bases and the surviving parity where relevant. These are finite checks.

## A verified halting reduction for the two power predicates

[Extensions.OneJump.halting_reduction](lean/Extensions/OneJump.lean) proves the former `Grid` obligation. There exists a total computable function $g$ such that for every program/input code $z$ and **every assignment** $x$, the formula of code $g(z)$ holds at $x$ exactly when the program halts. [Extensions.OneJump.lower_all](lean/Extensions/OneJump.lean) derives the necessary oracle strength for each of the four problems. The argument works with ordinary halting, so it proves a degree lower bound.

In fact [Extensions.OneJump.truth_table_hard and pooled_hard](lean/Extensions/OneJump.lean) reduce every set decidable by a computable nonadaptive batch of halting questions with a total computable answer rule. Each reduction produces **one formula**. Combining halting formulas by Boolean operations is uniform even when the number of questions depends on the input.

### How the computation fits in a word

The starting point is [Hieronymi and Schulz, *A strong version of Cobham's theorem*, Lemmas 2.2, 3.4 and Theorem B](https://arxiv.org/abs/2110.11858). This formalization specializes to bases 2 and 3. It proves an isolation lemma with rational inequalities and uses the resulting word directly as a sequence of counter-machine configurations.

1. Choose powers of two $b=2^k$ and $c=2^{k+R}$. At a power of three $y$, read $x$ if $x$ is a power of two in $[b,c)$ and some power of two $z\ge c$ satisfies $z+x\le y<z+2x$. This reads the second highest set bit of $y$ when the tests pass. [Extensions.Words.unique and realize](lean/Extensions/Words.lean) show that the reading is unique and that **every finite word** of offsets $r$ occurs as $x=b2^r$ at consecutive marked powers, for suitable $k,R$. Unmarked powers can intervene. For example $k=71,R=6$ gives offsets $5,5,4$ at exponents $49,50,53$ with no mark at 51 or 52.
2. [Extensions.Isolation.isolate](lean/Extensions/Isolation.lean) supplies the gap with no intervening mark. Set $D=2^R$, $12D<3^M$ and $D3^M<2^n$. In any interval $[a,a']\subseteq[2^n,2^n+D]$ of length at least one, seek a smaller window with left endpoint $p=2^s/3^t$ and width $w_t=D/3^t$. Take the least $t>M$ with $a+1/3-2w_t<p$ and $p-w_t<a'-1/3$. [Rational density](lean/Extensions/Density.lean) gives existence. Because $w_t<1/12$, the window is inside the target. An earlier overlapping window for $M<v<t$ would have width at least $3w_t$ and would meet the same two inequalities, contradicting minimality. At $0<v\le M$ an overlap would force $3^v$ to equal a power of two by integer spacing. Nest these windows, then use density in the reverse direction to choose an actual terminal power.
3. [Extensions.Trace](lean/Extensions/Trace.lean) encodes each row as a marker $b$, a state letter and one letter per register. The value $v$ uses $b2^{v+1}$, so zero tests, increments and decrements are additive. [Extensions.History.certificate](lean/Extensions/History.lean) proves both directions. Each earlier marker forces a legal move to a strictly later marker no farther than the chosen last one. Induction on the remaining distance reaches the halting row. The initial row may already halt.
4. [Extensions.Formula](lean/Extensions/Formula.lean) and [Extensions.Readout.halting](lean/Extensions/Readout.lean) construct actual syntax and prove computability of the map on codes. For an external input $z$, its initial register multiplier can be put into the formula using repeated addition. The halting reduction therefore gives a **family** of formulas. The required counter machine comes from the decision project's Turing simulation.

### When one fixed formula can take the input

Suppose a structure defines the graph $y=2^x$ and the unary set of powers of three. Now $b=2^k$ allows an input $x$ to be placed into a register by requiring its letter to equal $2^{k+x+1}$. [Extensions.Clock.universal](lean/Extensions/Clock.lean) proves that each computably enumerable unary predicate has one fixed defining formula. [Extensions.Degrees.no_decider](lean/Extensions/Degrees.lean) uses the halting problem to exhibit the existence of a fixed query with no ordinary decider. No oracle can compile every formula to ordinary deciders in this situation.

Our reference presentation of true arithmetic adds the unary set of squares to addition and order. The graph of squaring is recovered from the gap $2n+1$ to the next square. [Extensions.Arithmetic.multiplication](lean/Extensions/Arithmetic.lean) uses polarization to define multiplication. In the other direction, a square is a product $x\cdot x$. Gödel's beta lemma defines both exponential graphs in this presentation. [Extensions.Degrees.Complete](lean/Extensions/Degrees.lean) includes primitive recursive formula translations in both directions preserving **all** assignments, equal truth strength for every oracle, and a noncomputable fixed query. [Extensions.Degrees.recurrence_upper](lean/Extensions/Degrees.lean) gives the arithmetic upper bound for **every fixed signed integer recurrence**. It uses computable clipped enumeration and the exact zero correction below.

## An exact test for the divisibility method

Let $u$ be an integer sequence satisfying

$$
u(n+r)=\sum_{j=0}^{r-1} c_j u(n+j),\qquad c_j\in\mathbb Z,\quad n\ge0.
$$

For the converse take $r>0$ minimal over the rationals, counting the transient from time zero. Define $C$ to mean that for every $M$ some $d>M$ divides every value on a tail. Equivalently, $d$ divides a window of $r$ consecutive values, since the recurrence propagates divisibility.

**[Extensions.Content.criterion](lean/Extensions/Content.lean)** proves

$$
C\quad\Longleftrightarrow\quad \exists b\ge2,\ \forall j<r,\quad b\mid c_j.
$$

The all-zero coefficient vector qualifies. For a fixed sequence let $U=\{x\in\mathbb N:\exists n,\ x=u(n)\}$. **[Extensions.Content.two_jump_upper](lean/Extensions/Content.lean)** proves that the coefficient condition on **any** presentation suffices for every fixed query about $U$ to have an ordinary decider and for both truth and compilation to be computable in $0''$. The theorem uses the domain definition of the second jump via [FixedQuery.Jump.second_jump](../frontier/decision/lean/FixedQuery/Second.lean). It allows negative terms, infinitely many zeros, repeated roots and complex roots.

### Why the test works

If $b$ divides all coefficients, then $b^m$ divides $u(n)$ for $n\ge mr$. For the converse use minimality to eliminate the first $r-1$ coordinates of integer combinations of shifts. This gives a sequence $w$ with those coordinates zero and $w(r-1)\ne0$. At each elimination step a missing pivot would give a rational dependence between earlier shifts, after clearing denominators. Every shift combination satisfies the original equation.

Choose $d>|w(r-1)|$ dividing a tail of $u$, hence also of $w$. Among scalar multiples $aw$ nonzero modulo $d$, choose one with the earliest zero tail starting at $k$. Then $k\ge r$ and $m=aw(k-1)$ survives modulo $d$. For increasing $j$, the recurrence at $k-1-j$ gives $d\mid c_jm$. Later terms are beyond the last surviving position. By induction the earlier coefficients already annihilate the entire sequence $aw$ modulo $d$. Indeed each $c_jaw$ now vanishes from $k-1$ onward, so minimality of $k$ forces it to vanish everywhere. Finally $d/\gcd(d,|m|)>1$ divides every coefficient. This argument works for composite $d$.

### Why a positive test gives the oracle upper bound

[Extensions.Recurrences.supply](lean/Extensions/Recurrences.lean) computes the sequence from its recurrence and searches pairs of divisors and window starts. No modulus of eventual divisibility has to be supplied. First set $f(n)=\max(u(n),0)$. Given a computable function $A(M)$ after which some $d>M$ divides $f$, choose increasing index boundaries

$$
e_0=0,\qquad
e_{i+1}=\max\{e_i+1,A(2^i+i\max_{j<e_i}f(j))\}.
$$

The empty maximum is zero. Any nonzero high sum is divisible by a number larger than the combined bound for low terms and numerical parameters, once $i$ dominates the coefficient budget. [Extensions.Divisors.cut](lean/Extensions/Divisors.lean) proves this directly. [Extensions.Divisors.fixed](lean/Extensions/Divisors.lean) also permits computable unary colours on the index sort of the natural-valued sequence.

[Extensions.Clipping.upper](lean/Extensions/Clipping.lean) removes a possible spurious zero from the clipped range. It uses the single fixed fact of whether $u$ ever equals zero. The query result is for each fixed recurrence. It gives no uniform solution to the Skolem problem when the recurrence is part of the input.

This adapts the separation proof in [the fixed-query manuscript, §§2–3](../frontier/decision/v8/fixed-query-v8.tex). The broader written result there uses other number theory. The replay here uses divisibility and computable boundaries. [The generator](lean/schedule.py) derives two temporary modules from the parent project's generator, generalizing the index intervals while keeping the numerical input bound dyadic. Both generated sources are compiled, hashed and audited.

### Running the test

From this directory, with Python 3.11 or later, give the initial values and the coefficients in **oldest-first** order.

```sh
echo '{"initial":[1,2],"coefficients":[-2,3]}' | python3 -I -S -B content.py
python3 -I -S -B check.py
```

The example gives $2^n$. Its supplied equation has relatively prime coefficients, while the minimal vector is $[2]$. [The program](content.py) eliminates successive Hankel columns over exact rationals. For input order $r$, testing a shift dependence at the first $r$ positions suffices because the residual satisfies the same recurrence. The first monic relation divides the given monic integral polynomial, so its coefficients are integral by Gauss's lemma. The identically zero sequence is handled as order zero. The Python implementation is separate from the Lean proof.

[The tests](check.py) use direct small Hankel determinants, recurrence identities and window divisors. In the primitive case the determinant gives a useful finite cross-check. The adjugate of the minimal Hankel matrix supplies an impulse $w$ with $w(r-1)$ equal to its determinant. A window divisor failing to divide this value would give the same contradiction as above. These tests are finite evidence.

## A degree invariant and tests on the minimal equation

Let $u$ be **eventually strictly increasing**, with a minimal equation as above. Early terms may be negative, repeated or out of order. No hypothesis is made about the other roots in the following tests.

**[Extensions.Recovery.transfer](lean/Extensions/Recovery.lean)** proves that the range of $u$ defines the nonnegative range of **every integer solution $v$ of the same equation**, including nonminimal and oscillating solutions. [Extensions.Recovery.aligned](lean/Extensions/Recovery.lean) also recovers two such readings **at the same index**. Consequently, two eventually strictly increasing sequences with the same minimal equation have equal truth and compiler strength for every oracle, by [Extensions.Factors.invariant](lean/Extensions/Factors.lean).

To see why, for each $j<r$ use the impulse construction below with order $j+1$. It gives a combination of shifts that vanishes before $j$ and is nonzero at $j$. Eliminate across the first $r$ coordinates to match a nonzero integer multiple of $v$, clearing denominators along the way. The recurrence propagates the equality everywhere. This is [Extensions.Solutions.generate](lean/Extensions/Solutions.lean).

At a sufficiently late index $i$, the value $u(i)$ exceeds every earlier observation. Successive shifts of this observation are obtained by taking successors in the unary predicate. Quantify one such anchor, represent signed linear combinations as differences of nonnegative terms, and compare them to the proposed readings after scaling. All tests are additive. A finite disjunction supplies the missing initial indices. The formalized translation is for a **fixed** pair of sequences. It gives no algorithm deciding eventual increase, or computing the exceptional prefix for arbitrary recurrence inputs.

### Consequences

Write $p(X)=X^r-\sum_{j<r}c_jX^j$. Multiplicities in this table are lower bounds. [Extensions.Factors](lean/Extensions/Factors.lean) uses integer moment identities, e.g. $B^r=\sum c_j B^j$ and $rB^r=\sum j c_j B^j$ at a double root $B>0$. These give solutions $B^n$ and $nB^n$. The extra second moment at 1 gives $n^2$.

| Sufficient condition on $p$ | Conclusion for the single range | Checked theorem in `Extensions` |
| --- | --- | --- |
| Triple root at 1 | True arithmetic | `Factors.triple` |
| Double roots at 1 and at an integer $B\ge2$ | True arithmetic, by the [guarded square test](../frontier/decision/lean/FixedQuery/Drift.lean) | `Factors.indexed_weighted` |
| Double root at 1 and roots 2 and 3 | True arithmetic, by reading $n$ and $2^n$ together | `Factors.indexed` |
| Roots 2 and 3 | At least the halting degree for truth and compilation | `OneJump.growing_lower` |
| Double root at an integer $B\ge2$ | The $nB^n$ language reduces to this one | `Factors.weighted` |
| Previous row and a common factor $d\ge2$ in all $c_j$ | Weighted lower reduction and two-jump upper bound | `Factors.weighted_bounds` |

The last row gives **exactly two jumps** on combining it with [FixedQuery.Tarski.truth_degree and compiler_degree](../frontier/decision/lean/FixedQuery/SentenceDegree.lean). The focused replay checks the reductions to the actual `Tarski.sat` statements and the upper bound. The separate lower proof in the decision project is outside this replay. For instance the increasing sequence $n2^n+4^n$ has minimal polynomial $(X-2)^2(X-4)$. Another example, $2^n+3^n$, satisfies the fourth row. Its one-jump upper bound is not established by that row.

### Finite growth certificates

[Extensions.Growth.verify](lean/Extensions/Growth.lean) is a sufficient test for the growth hypothesis. Start at $k$ with $v_0=(E-1)u$, where $E$ denotes the shift. Take a nonempty list of natural rates with $b_0\ge1$ and put $v_{i+1}=(E-b_i)v_i$. Check $v_0(k)>0$, each intermediate $v_i(k)\ge0$ and $r$ consecutive zeros of the final residual starting at $k$. The residual satisfies the same equation, so it remains zero. Propagate nonnegativity back down the list and strict positivity at the first difference.

[The executable test](factors.py) computes the minimal polynomial, attempts to split it over the nonnegative integers, then searches for a growth certificate. When splitting succeeds, discard zero roots after the transient, remove one factor $X-1$ if present and try the remaining rates in increasing order. The search uses offsets $0,1,2,4,\dots,128$ after the transient. Failure gives no evidence against growth. The Lean implications can apply beyond this search, even if the remaining polynomial does not split. The Python certificate producer and minimal-polynomial calculation are separate from the formalization.

```sh
echo '{"initial":[0,3,10,27],"coefficients":[-4,12,-13,6]}' | python3 -I -S -B factors.py
```

Run this from `research/recurrent-degrees`. For $n2^n+n$, the test reports rates $1,2,2$ starting at zero, the initial differences $3,4,2$ and four zero residuals. The double roots at 1 and 2 give true arithmetic.

The report also gives a safe time after which every term is a nonnegative record. Each row of the shift readings represents $s v(n)=\sum_j w_j u(n+j)$ with a positive scale $s$. Solve the Hankel systems over the rationals and clear denominators. For this example the first row gives

$$
n=-4u(n)+12u(n+1)-9u(n+2)+2u(n+3).
$$

The row for $2^n$ has weights $(-2,5,-4,1)$ and scale 2. Thus the user of the range can recover the index and its binary power with fixed additive constraints. The tests compare the computed readings with independent formulas beyond the fitting window.

### A family without eventual monotonicity

For integers $a\ge1$ and $d,c\ge0$, interlace the branches

$$
u(2n)=2(a2^n+dn+c),\qquad u(2n+1)=3^n .
$$

[Extensions.Indexed.recurrence](lean/Extensions/Indexed.lean) checks the common annihilator $(E^2-2)(E^2-3)(E^2-1)^2$. This gives order at most eight, with no minimality claim. The predicate is the single unlabelled range. Its odd members are exactly the powers of three.

* If $d=0$, testing membership of $2(ax+c)$ recognizes binary powers. Conversely the two predicates define the range. [Extensions.Indexed.same_degree](lean/Extensions/Indexed.lean) proves equality of truth and compiler strength for every oracle. [Extensions.Exact.slope](unified/Extensions/Exact.lean) proves exactly one jump in this case.
* If $d>0$, take consecutive even observations $p,q$. The two additive tests $p=2(aw+dx+c)$ and $q=p+2(aw+d)$ force $w=2^x$, and every $x$ has such witnesses. [Extensions.Indexed.complete](lean/Extensions/Indexed.lean) proves true arithmetic and a noncomputable fixed query.

## Why the minimal equation cannot classify unrestricted ranges

[**Extensions.Obstruction.obstruction**](unified/Extensions/Obstruction.lean) works for **every** signed integer recurrence $u$ of order $r$. There are two explicit integer recurrences $v,w$ with all the following properties.

* They satisfy exactly the same homogeneous linear relations, including nonmonic ones. They have the same minimal equation. A common monic integral equation has order at most $4r+8$.
* $|v(i)-w(i)|\leq 1$ for every $i$. If $u$ is nonnegative, both sequences are strictly positive.
* The nonnegative range of $v$ is the set of positive even numbers. Truth and compilation are decidable.
* The nonnegative range of $w$ is interdefinable with that of $u$. Both translations on formulas are primitive recursive and preserve all assignments. In particular truth and compilation have the same oracle requirements for $w$ and $u$.

For example, take $u(n)=n^2$. [Extensions.Obstruction.extremes](unified/Extensions/Obstruction.lean) gives a strictly positive pair with the full contrast from decidability to true arithmetic, including a noncomputable fixed query for $w$. This rules out a classification using only the minimal equation for arbitrary sequences. The earlier invariance theorem uses eventual strict increase. Classification with the initial conditions available remains open.

### The construction and the equation

Use four positions per input value. With $A_n=2n+2$ and $B_n=8u(n)+4$, let

$$
 R_t(4n),\ldots,R_t(4n+3) = A_n,\ B_n+t,\ A_n,\ B_n-t.
$$

Take $v=R_0$, $w=R_1$. For $U=\{u(n):u(n)\ge0\}$ the two ranges are exactly

$$
 V=2\mathbb N_{>0},\qquad W=V\cup(8U+5)\cup(8U+3).
$$

Negative input terms stay negative in both data positions. For a natural number $x$, the test $8x+5\in W$ recovers $x\in U$. Conversely these three pieces of $W$ are definable using only addition, numerals and $U$.

Write $E$ for the forward shift. If $P(E)u=0$, then $P(E^4)(E^4-1)^2R_t=0$. The second difference along a residue class removes the two linear slots and the constant offsets in the data slots. Merely sharing this equation would allow the minimal equations to differ.

To prove equality of **all** annihilators, let $d$ repeat $0,1,0,-1$ and let $J$ multiply entry $i$ by $(-1)^i$. Suppose $p(E)R_t=0$. Then $p(-E)JR_t=0$ by conjugation. The product $p(E)p(-E)$ annihilates $R_t+JR_t$, which keeps only the doubled even positions. On these positions a direct calculation gives

$$
 E(E^2-1)^2(R_t+JR_t)=-4d.
$$

Hence $p(E)p(-E)d=0$. Since $E^2d=-d$, the action of $p(E)$ on $d$ reduces to $a+bE$. The product acts by $a^2+b^2$, so $p(E)d=0$. Now $R_s=R_t+(s-t)d$. The same annihilators work for all offsets, even for an arbitrary input sequence. The Lean proof uses integer shift combinations, commutation, and the sum of squares argument. [Extensions.Obstruction.Same.equation and Same.minimal](unified/Extensions/Obstruction.lean) connect this result to the original recurrence and minimality definitions.

### Reproducing the example

From this directory run

```sh
echo '{"initial":[0,1,4],"coefficients":[1,-3,3]}' | python3 -I -S -B obstruction.py
```

The [constructor](obstruction.py) gives the common order-20 presentation for the two sequences starting $2,4,2,4,4,12,4,12,\ldots$ and $2,5,2,3,4,13,4,11,\ldots$. The [exact rational test](content.py) finds the same minimal polynomial $(X^2-1)(X^4-1)^2$ of order ten for both. One can check the order separately from the generating function for $v$,

$$
 (1+z^2)\left(\frac{2}{(1-z^4)^2}
       +\frac{8z^5(1+z^4)}{(1-z^4)^3}+\frac{4z}{1-z^4}\right).
$$

The poles at $1,-1$ have order three and those at $i,-i$ have order two. This specific order computation and the [30 finite regression cases](check.py) are separate from Lean's proof of equality of all annihilators and the degree conclusions.

## Two other unlabelled ranges

* **Unlabelled powers.** For $s(2n)=2^n,\ s(2n+1)=3^n$ we have $s(n+4)+6s(n)=5s(n+2)$. Write $P$ for its range. Then $P(2x)$ recognizes exactly the powers of two, and $P(3x)$ recognizes exactly the powers of three. Both tests include $x=1$ and exclude zero. [Extensions.Pooling.same_degree](lean/Extensions/Pooling.lean) verifies both primitive recursive formula translations on arbitrary assignments and proves equality of truth and compiler degrees for every oracle set. No tag or enumeration is available in this language.
* **A weighted range together with all odd numbers.** The range of $v(2n)=2nb^n,\ v(2n+1)=2n+1$ has annihilator $(E^2-b)^2(E^2-1)^2$, where $E$ is the shift. The masked predicate at $2x$ recovers $x\in\{nb^n\}$. [Extensions.Masks.weighted_degree](lean/Extensions/Masks.lean) proves equivalence in both directions with the original [Tarski satisfaction predicate](../frontier/decision/lean/FixedQuery/Tarski.lean). For $b\ge2$ the two-jump conclusion follows on combining it with the existing [truth and compiler degree theorems](../frontier/decision/lean/FixedQuery/SentenceDegree.lean). This replay checks the transfer. It does not rebuild that separate lower-bound project. The odd terms alone prevent any common tail divisor larger than one.

## A verified one-jump upper bound

[The witness proof](BoundedWitnesses.md) is a second route to the Turing upper bound. The [Lean 4.36 proof](unified/Extensions/Exact.lean) imports the logarithmic inequality and the compiler in one environment. The axiom audit reports only `propext`, `Quot.sound` and `Classical.choice`. The [combined inventory](unified/combined.json) records the actual theorem types. In particular `Extensions.Exact.two_powers` quantifies over the oracle set alone.

* [Extensions.Logarithms.gap](unified/Extensions/Logarithms.lean) specializes the [pinned rational Matveev proof](https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Consequences.lean) to three factors. [Peel](lean/Extensions/Peel.lean), [BitBudget](lean/Extensions/BitBudget.lean) and [Nested](lean/Extensions/Nested.lean) turn that inequality into the full two-scale loss estimate.
* [Representatives](lean/Extensions/Representatives.lean) proves an elementary bound on representatives of all realized one-point types at suitable cuts. [Witness](lean/Extensions/Witness.lean) recovers a tower bound on numerical witnesses for every fixed formula. The height is chosen nonuniformly.
* [Select](lean/Extensions/Select.lean) uses one halting question per proposed height to detect a missed witness. A correct height exists, so the adaptive search terminates. The selected evaluator is an ordinary program, uniformly correct on all assignments. No effective construction of the sets of types is needed.

[Extensions.OneJump.degree_of_gap](lean/Extensions/OneJump.lean) is the corresponding conditional theorem in the original 4.33.1 build. Its sole extra hypothesis is discharged in the combined build. [Extensions.OneJump.truth_table_upper](lean/Extensions/OneJump.lean) is a **stronger, still conditional** statement. Its separate automata argument requires an effective formula projection to deterministic transitions on the bin diagrams. The new proof does not provide that projection.

## Classification of finite unions with an eventually periodic mask

Let the **single predicate** be

$$
 M\;\cup\;\bigcup_{i\in I}\{a_i p_i^{r_i n}+c_i:n\in\mathbb N\}
$$

with $I$ finite, $a_i,r_i\ge1$, $c_i\ge0$, $p_i$ prime and $M$ eventually periodic. A base survives if a branch with that base has arbitrarily late values outside $M$. The user of the predicate has no branch labels, indices or mask oracle. The hypotheses permit repeated branches and arbitrary overlaps.

| Surviving bases | Result for sentence truth and compilation |
| --- | --- |
| None | Decidable |
| One prime, of any size | Decidable |
| Precisely 2 and 3 | Exactly one jump |

[Extensions.Masked.remove](unified/Extensions/Masked.lean) splits each branch at the eventual period of its residues modulo the mask modulus. A covered class disappears. An uncovered class is another affine geometric progression with a new leading coefficient and stride. Finite exceptions are handled by fixed literals. [Extensions.Masked.active_bases](unified/Extensions/Masked.lean) proves that the resulting list has exactly the surviving bases. These operations are for fixed predicates, so no presentation of an arbitrary eventually periodic set is required as algorithm input.

### Recognition without labels

[Extensions.Rays.defines](lean/Extensions/Rays.lean) proves unconditional definability of each prime base's power predicate in any such finite union after removal of the mask. For base $p$, choose a branch with the largest $p$-free part of its coefficient. Call its coefficients $a,r,c$. For $N$ branches, test $x>0$ and whether for some $0\le e<r$ all $N+1$ numbers

$$
 x a p^{e+r(L+k)}+c,\qquad k=0,\ldots,N
$$

belong to the union. Here $L$ is a sufficiently large fixed integer. If $x=p^t$, choose $e$ so that $r$ divides $t+e$. Conversely two hits come from the same branch. The ratio of their exponential parts is an integer power of that branch's prime. The proposed ratio is $q=p^{r(k_2-k_1)}$. If the two integer ratios differ, their difference times the earlier exponential part is at least that part. The offsets account for a discrepancy of at most $(q+1)(c+c_j)$, too small by the choice of $L$. Hence the primes and offsets agree. The $p$-free part of $a$ times that of $x$ divides the matching coefficient, so maximality forces $x$ to be a power of $p$.

Conversely, an exponent divisible by $r$ can be tested on a power by requiring the value to equal $1+z(p^r-1)$ for some $z$. [Extensions.Rays.stride](lean/Extensions/Rays.lean) checks this including $p=2,r=1$. The named powers therefore recover the union.

### The decision procedure for one base

[Extensions.Digits.pump](unified/Extensions/Digits.lean) works in any integer base $b>1$. At a digit cut retain the addition carry, low-order comparison, literal agreement and whether a low part is zero or a power. At each higher rank retain two child descriptions and the set of possible descriptions when pushing another variable. The number of descriptions has a computable bound $C(0)=1$, $C(n+1)=64C(n)^2 2^{C(n)}$. If the least witness for a code $d\le z$ on stack $x$ exceeds $b^{x+z+C(z+1)}$, two digit cuts between positions $x+z$ and $x+z+C(z+1)$ agree. Delete the intervening digits of the witness. The other inputs are below both cuts, and the formal preservation lemma keeps every quantified subformula correct. This contradicts minimality. [Extensions.Unary.compiler](unified/Extensions/Unary.lean) uses this computable bound directly. [Extensions.Unary.at_most_one](unified/Extensions/Unary.lean) transports the ordinary compiler and truth algorithm to the masked predicate.

### Executable checks

[The diagnostic](rays.py) accepts nonempty lists of rows $[p,a,r,c]$ for $p\in\{2,3\}$. Interlacing $N$ branches gives a single integer recurrence. Indeed $E^N$ shifts each branch once, so take a product of $E^N-p_i^{r_i}$ over distinct rates and add a factor $E^N-1$ if an offset is nonzero. The returned initial values and equation describe the geometric part of the input. The optional mask is listed separately. It can itself be interlaced via its affine progressions.

```sh
echo '[[2,1,1,0],[2,3,1,0],[3,1,1,0]]' | python3 -I -S -B rays.py
echo '{"rows":[[2,1,1,0],[3,1,1,0]],"modulus":2,"covered":[1]}' | python3 -I -S -B rays.py
```

The first example includes both $2^n$ and $3\cdot2^n$, so accepting a packet solely along the first branch would admit false multipliers. The second example covers all odd numbers. Only 2 survives. The Python implementation, the interlacing argument for arbitrary list length and the finite diagnostics are separate from the Lean classification of predicates. The tests include six unlabelled unions and 508 mask cases obtained by trying every subset of residues for moduli 1 through 7 on each of two families.

### Earlier arithmetic and automata steps

* [Extensions.FiniteCut.correct](lean/Extensions/FiniteCut.lean) decides a cut with threshold $d/3$ by finite lists given the loss value at $d$. A violation implies $|B|\le dL(d)$ and $|A|\le d+dL(d)$. To realize a bounded nonzero group total, some nonzero term must have small exponent by divisibility. Remove it, increase the size budget and recurse on the remaining weight. A zero subtotal needs no terms.
* [Extensions.Approximation.approximate](lean/Extensions/Approximation.lean) uses integer pigeonholing to give $P\mid h,l$, $l>0$, $h\le2P^2N+1$ and $N|3^l-2^h|<2\cdot2^h$ for positive $P,N$. The nested budget above suffices for arbitrarily late simultaneous copies. [Extensions.Transport.transport](lean/Extensions/Transport.lean) uses the estimate twice, first at the copied scale and then at the smaller pulled-back scale. The numerator $(3(K+2)+1)2^t$ stays prime to three, giving a strict discrete margin.
* [Extensions.Bins.windows](lean/Extensions/Bins.lean) transports the actual ternary boundaries, good bits and bounded signs including zeros. The shifts are multiples of a prescribed period. [Extensions.Bins.unbounded](lean/Extensions/Bins.lean) counts good cuts to convert bin offsets into unbounded whole-block offsets. No bounded-gap assumption is needed.
* [Extensions.Returns.visit](lean/Extensions/Returns.lean) uses the minimum cardinality of the image of the time-zero states. After this minimum, every visit on a reference run is an infinite visit. For a target state, copy a prefix long enough to contain one later hit from each run that has one, at a position beyond all final visits of runs with finitely many hits. Minimum rank makes the forward map injective. On the finite set of states represented by finite-visit runs it maps into the subset avoiding the target, so the target cannot be in that set. An arbitrary legal start eventually meets a reference run.
* [Extensions.Machine.menu](lean/Extensions/Machine.lean) computes one batch of halting questions and an ordinary program for **every** possible answer list. All programs terminate. Correct replies select a correct decider. [Extensions.Tables.complete](lean/Extensions/Tables.lean) compiles any computable Boolean rule over halting replies to a single formula given a halting reduction. This includes the empty batch. The proof gives no polynomial running time or dyadic interval bound for returns.

## Reproduction and scope

### Combined theorem on Lean 4.36.0

The new arithmetic dependency uses Lean and Mathlib 4.36.0. The original decision project stays pinned to 4.33.1. From the repository root, clone the external proof in a separate directory and run the combined check. The commands require Git, Elan, Python 3.11 or later, space for Mathlib and network access for the initial dependencies.

```sh
git clone https://github.com/jcobosmeta/lean-matveev-theorem.git ../matveev
git -C ../matveev checkout --detach 4ecdc9f1dc6bac40a7f61ca41f620b176704e550
(cd ../matveev && lake exe cache get)
python3 -I -S -B research/recurrent-degrees/unified/check.py --matveev ../matveev
```

[The combined checker](unified/check.py) pins the external source and package revisions. It builds `Matveev.Consequences`, generates a temporary port, compiles all 138 local modules, audits the extension and the counter simulation, compares the inventory and invokes `leanchecker` on each of the 27 combined modules over its compiled imports. It audits 611 public extension proofs, including those from the port. [The port](unified/port.py) updates imports for moved Mathlib results, the strong induction case label and a simplification step. Lean 4.36 deprecation and style warnings in ported and external sources are permitted. The two builds have overlapping scopes, so their counts must not be added.

The checker inspects the [pinned declaration](https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Consequences.lean#L139) `Matveev.matveev_rat'` directly. It requires a theorem and audits its transitive axioms. The [inventory](unified/combined.json) records only `propext`, `Classical.choice` and `Quot.sound` for it, `Logarithms.gap` and `Exact.two_powers`. The two-power theorem has no logarithmic-gap hypothesis in this build. A theorem can still have explicit mathematical premises. In particular `Synchronized.sum_degree` assumes `Geometry` even though its axiom list is standard.

Add `--fresh` to the combined command for an additional full kernel replay. This runs `leanchecker --fresh -v` separately on `Extensions.Synchronized` and `Extensions.ThinFourier` in the temporary build. The second root covers the four thin-branch modules. The first root transitively imports the two-power theorem, the obstruction, the signed reduction, the conditional synchronization argument and the Matveev dependency. It needs additional time and memory.

### Original project on Lean 4.33.1

From the repository root, use Lean 4.33.1 and the pinned dependencies of the [decision project](../frontier/decision/lean/lake-manifest.json). With their compiled libraries already present, run the final command alone. Otherwise prepare the needed imports first.

```sh
(cd research/frontier/decision/lean && lake build FixedQuery.Jump FixedQuery.TarskiUpper FixedQuery.SentenceExpress FixedQuery.Second Mathlib.Algebra.BigOperators.Fin Mathlib.Tactic.Linarith Mathlib.Tactic.Ring \
  FixedQuery.Drift Mathlib.Computability.TuringMachine.ToPartrec Mathlib.Data.Fintype.Sigma \
  Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Pi Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum Mathlib.Tactic.LinearCombination \
  Mathlib.Algebra.Order.Archimedean.Basic Mathlib.Logic.Godel.GodelBetaFunction)
python3 -I -S -B research/recurrent-degrees/lean/replay.py --packages research/frontier/decision/lean/.lake/packages
```

[The counter extraction](lean/counter.py) uses the decision project's [vendored SingleFold sources](../frontier/decision/lean/OAI/NumberTheory/SingleFold) adapted from OpenAI/math under Apache-2.0. It keeps CounterMachine through the halting definitions, changes the imports of that prefix and of MacroMachine, and uses TuringSimulation and RecursiveEnumeration unchanged. This omits the unrelated Diophantine polynomial construction. The two adapted modules are rebuilt in temporary storage. The inventory includes hashes for those exact sources.

This build covers 111 local modules and 361 public extension proofs. The [replay](lean/replay.py) checks package revisions and Lean version, rebuilds the project closure in a temporary directory, audits the extension and four counter-project modules against standard axioms, compares hashes and public statements with [the inventory](lean/theorems.json) and runs `leanchecker --fresh`. The maintainer option `--record` updates the inventory only after a successful replay. The project reuses trusted compiled third-party libraries. It does not run the separate weighted lower-bound, repeated-quadratic or publication builds.

The combined proof uses Javier Cobos del Álamo and the lean-matveev-theorem contributors, [*Matveev's theorem in Lean 4*, version 0.1.0](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550), licensed under Apache-2.0. Their project credits Claude for the formalization under the author's direction. See E. M. Matveev’s [original theorem](https://doi.org/10.1070/im2000v064n06ABEH000314).

Willy Nilsson posed and directed the research. Codex developed the proofs, code and tests in this extension. The parent note credits Claude Fable for the one-jump conjecture and near-dilation idea, GPT-6.3 Astra for two-scale transport, and Codex for the original proof and local reduction. Priority and independent expert assessment remain open. No existing publication or mathematical status is changed by this handoff.
