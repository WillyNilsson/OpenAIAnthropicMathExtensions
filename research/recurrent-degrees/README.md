# Two power predicates and the range of an integer recurrence

**Research handoff, 16 December 2026.** This extends [the two-power argument](../two-power-degree/README.md) and [the classification proposal](../two-power-degree/Classification.md) at [the parent revision](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/5989627f90005f02ef6de9cc6405d0e2d7d0a7ba/research/two-power-degree). Both overall questions remain open in Lean.

| Question | Lean result | Open work |
| --- | --- | --- |
| Do $2^{\mathbb N}$ and $3^{\mathbb N}$ together give exactly one jump? | **Unconditional halting lower bound** for truth and compilation, with either two named predicates or their unlabelled union. Every set truth-table reducible to halting many-one reduces to truth. | Two inputs for the one-jump upper bound remain open in Lean, the cancellation estimate and the effective formula projection. |
| Can an equation determine the degree of a range? | **Yes for eventually strictly increasing sequences sharing a minimal equation.** There are finite sufficient tests for true arithmetic, reductions from the weighted language and a halting lower bound. The common-divisor upper bound applies even without monotonicity. | These tests do not exhaust the possibilities. A general classification, including arbitrary oscillating or pooled sequences, remains open. |

Throughout, $0'$ denotes the ordinary halting degree and $0''$ its jump. The language on $\mathbb N$ uses addition, order, numerals and the stated unary predicates. A compiler receives a formula and returns ordinary code that decides satisfaction on **all** assignments. Only the compiler may consult an oracle. [The coded semantics](lean/Extensions/Substitution.lean) use the decision project's pairing and variable stack. Truth evaluates at the zero assignment, equivalent to closing free variables with zero. The hard instances in the reductions have assignment-independent truth values.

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

* If $d=0$, testing membership of $2(ax+c)$ recognizes binary powers. Conversely the two predicates define the range. [Extensions.Indexed.same_degree](lean/Extensions/Indexed.lean) proves equality of truth and compiler strength for every oracle. The halting lower bound applies and the one-jump upper bound remains conditional.
* If $d>0$, take consecutive even observations $p,q$. The two additive tests $p=2(aw+dx+c)$ and $q=p+2(aw+d)$ force $w=2^x$, and every $x$ has such witnesses. [Extensions.Indexed.complete](lean/Extensions/Indexed.lean) proves true arithmetic and a noncomputable fixed query.

## Two other unlabelled ranges

* **Unlabelled powers.** For $s(2n)=2^n,\ s(2n+1)=3^n$ we have $s(n+4)+6s(n)=5s(n+2)$. Write $P$ for its range. Then $P(2x)$ recognizes exactly the powers of two, and $P(3x)$ recognizes exactly the powers of three. Both tests include $x=1$ and exclude zero. [Extensions.Pooling.same_degree](lean/Extensions/Pooling.lean) verifies both primitive recursive formula translations on arbitrary assignments and proves equality of truth and compiler degrees for every oracle set. No tag or enumeration is available in this language.
* **A weighted range together with all odd numbers.** The range of $v(2n)=2nb^n,\ v(2n+1)=2n+1$ has annihilator $(E^2-b)^2(E^2-1)^2$, where $E$ is the shift. The masked predicate at $2x$ recovers $x\in\{nb^n\}$. [Extensions.Masks.weighted_degree](lean/Extensions/Masks.lean) proves equivalence in both directions with the original [Tarski satisfaction predicate](../frontier/decision/lean/FixedQuery/Tarski.lean). For $b\ge2$ the two-jump conclusion follows on combining it with the existing [truth and compiler degree theorems](../frontier/decision/lean/FixedQuery/SentenceDegree.lean). This replay checks the transfer. It does not rebuild that separate lower-bound project. The odd terms alone prevent any common tail divisor larger than one.

## Two remaining inputs for the one-jump upper bound

[Extensions.OneJump.conditional_degree](lean/Extensions/OneJump.lean) states four equivalences with the ordinary halting oracle, for truth and compilation in the two named predicates and in their union. Its **two upper-bound hypotheses are open**. They are definitions and structure fields, with no added axioms. The same file states the separate truth-table upper bound and hardness.

1. **Arithmetic, `Estimates T`.** For each total coefficient weight $K$ take a tail threshold $T(K)$ and monotone $L$. For signed sums $A$ of binary powers and $B$ of ternary powers on this tail, require $|B|\le sL(s)$ where $s=|A+B|$. This includes the mixed-zero case. For each fixed $C,d$, require $6(d+1)L(d+2dL(d2^h))\le N$ for all sufficiently large $N$ and $h\le CN+1$. The formal definitions are [Loss](lean/Extensions/Transport.lean) and [Slow](lean/Extensions/Approximation.lean).
2. **Formula projection, `Projection T`.** Produce a computable family of deterministic finite-state machines with Muller acceptance, a computable initial state and position from every formula and assignment, and a proof of the satisfaction equivalence. After the finite prefix, transitions must be determined by finite windows of the specified bin diagrams, starting at an appropriate good cut. This includes the effective uniformity needed for a compiler. [Sections 2 and 6](../two-power-degree/README.md) give the written plan.

**Written link to the arithmetic estimate.** In [Lemma 1 of the parent argument](../two-power-degree/README.md), delete minimal zero sublists. Past the mixed-zero threshold each deletion preserves both group totals. For $s>0$ the largest surviving binary bin $M$ satisfies $s\ge 2^{M-O_K(\log^k(M+3))}$, hence $M=O_K(\log(s+2))$. Bounding the ternary subtotal by $K2^{M+1}$ gives a monotone integral majorant with $\log L(s)=O_K((1+\log\log(s+3))^k)$. Thus $\log L(d2^h)=O_{K,d}((1+\log(h+2))^k)$ and the logarithm of the outer loss is $O_{K,d}((1+\log\log(h+3))^k)=o(\log(h+2))$. Monotonicity then gives the stated uniform budget. Effectivity matters for projection. This reasoning and the [Matveev estimate](https://doi.org/10.1070/im2000v064n06ABEH000314) remain outside Lean here.

### Checked arithmetic and automata steps

* [Extensions.FiniteCut.correct](lean/Extensions/FiniteCut.lean) decides a cut with threshold $d/3$ by finite lists given the loss value at $d$. A violation implies $|B|\le dL(d)$ and $|A|\le d+dL(d)$. To realize a bounded nonzero group total, some nonzero term must have small exponent by divisibility. Remove it, increase the size budget and recurse on the remaining weight. A zero subtotal needs no terms.
* [Extensions.Approximation.approximate](lean/Extensions/Approximation.lean) uses integer pigeonholing to give $P\mid h,l$, $l>0$, $h\le2P^2N+1$ and $N|3^l-2^h|<2\cdot2^h$ for positive $P,N$. The nested budget above suffices for arbitrarily late simultaneous copies. [Extensions.Transport.transport](lean/Extensions/Transport.lean) uses the estimate twice, first at the copied scale and then at the smaller pulled-back scale. The numerator $(3(K+2)+1)2^t$ stays prime to three, giving a strict discrete margin.
* [Extensions.Bins.windows](lean/Extensions/Bins.lean) transports the actual ternary boundaries, good bits and bounded signs including zeros. The shifts are multiples of a prescribed period. [Extensions.Bins.unbounded](lean/Extensions/Bins.lean) counts good cuts to convert bin offsets into unbounded whole-block offsets. No bounded-gap assumption is needed.
* [Extensions.Returns.visit](lean/Extensions/Returns.lean) uses the minimum cardinality of the image of the time-zero states. After this minimum, every visit on a reference run is an infinite visit. For a target state, copy a prefix long enough to contain one later hit from each run that has one, at a position beyond all final visits of runs with finitely many hits. Minimum rank makes the forward map injective. On the finite set of states represented by finite-visit runs it maps into the subset avoiding the target, so the target cannot be in that set. An arbitrary legal start eventually meets a reference run.
* [Extensions.Machine.menu](lean/Extensions/Machine.lean) computes one batch of halting questions and an ordinary program for **every** possible answer list. All programs terminate. Correct replies select a correct decider. [Extensions.Tables.complete](lean/Extensions/Tables.lean) compiles any computable Boolean rule over halting replies to a single formula given a halting reduction. This includes the empty batch. The proof gives no polynomial running time or dyadic interval bound for returns.

## Reproduction and scope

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

The [replay](lean/replay.py) checks package revisions and Lean version, rebuilds the project closure in a temporary directory, audits the extension and four counter-project modules against standard axioms, compares hashes and public statements with [the inventory](lean/theorems.json) and runs `leanchecker --fresh`. The maintainer option `--record` updates the inventory only after a successful replay. The project reuses trusted compiled third-party libraries. It does not run the separate weighted lower-bound, repeated-quadratic or publication builds.

Willy Nilsson posed and directed the research. Codex developed the proofs, code and tests in this extension. The parent note credits Claude Fable for the one-jump conjecture and near-dilation idea, GPT-6.3 Astra for two-scale transport, and Codex for the original proof and local reduction. Priority and independent expert assessment remain open. No existing publication or mathematical status is changed by this handoff.
