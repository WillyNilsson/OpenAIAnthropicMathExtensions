# Two power predicates and the range of an integer recurrence

**Research handoff, 16 December 2026.** This extends [the two-power argument](../two-power-degree/README.md) and [the classification proposal](../two-power-degree/Classification.md) at [the parent revision](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/5989627f90005f02ef6de9cc6405d0e2d7d0a7ba/research/two-power-degree). Both overall questions remain open in Lean.

| Question | What the Lean proofs establish | What remains |
| --- | --- | --- |
| Do $2^{\mathbb N}$ and $3^{\mathbb N}$ together give exactly one jump? | A nonadaptive compiler theorem for recurrent transition streams, finite cut tests and simultaneous returns under an arithmetic estimate, and a conditional assembly for the actual language. The two predicates and their unlabelled union have equal degrees unconditionally. | Prove the estimate, construct the effective projection and formalize the halting reduction. |
| Which recurrence ranges have computable fixed queries? | An exact test for unbounded common tail divisors. A positive test implies computable fixed queries and a two-jump upper bound for truth and compilation. | Identify the exact degree within this class and classify the remaining recurrences. |

Throughout, $0'$ denotes the ordinary halting degree and $0''$ its jump. The language on $\mathbb N$ uses addition, order, numerals and the stated unary predicates. A compiler receives a formula and returns ordinary code that decides satisfaction on **all** assignments. Only the compiler may consult an oracle. [The coded semantics](lean/Extensions/Substitution.lean) use the decision project's pairing and variable stack. Truth evaluates at the zero assignment, equivalent to closing free variables with zero. The hard instances in the reductions have assignment-independent truth values.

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

## When the test gives no degree conclusion

* **Unlabelled powers.** For $s(2n)=2^n,\ s(2n+1)=3^n$ we have $s(n+4)+6s(n)=5s(n+2)$. Write $P$ for its range. Then $P(2x)$ recognizes exactly the powers of two, and $P(3x)$ recognizes exactly the powers of three. Both tests include $x=1$ and exclude zero. [Extensions.Pooling.same_degree](lean/Extensions/Pooling.lean) verifies both primitive recursive formula translations on arbitrary assignments and proves equality of truth and compiler degrees for every oracle set. No tag or enumeration is available in this language.
* **A weighted range together with all odd numbers.** The range of $v(2n)=2nb^n,\ v(2n+1)=2n+1$ has annihilator $(E^2-b)^2(E^2-1)^2$, where $E$ is the shift. The masked predicate at $2x$ recovers $x\in\{nb^n\}$. [Extensions.Masks.weighted_degree](lean/Extensions/Masks.lean) proves equivalence in both directions with the original [Tarski satisfaction predicate](../frontier/decision/lean/FixedQuery/Tarski.lean). For $b\ge2$ the two-jump conclusion follows on combining it with the existing [truth and compiler degree theorems](../frontier/decision/lean/FixedQuery/SentenceDegree.lean). This replay checks the transfer. It does not rebuild that separate lower-bound project. The odd terms alone prevent any common tail divisor larger than one.

## The one-jump proof and its three outstanding inputs

[Extensions.OneJump.conditional_degree](lean/Extensions/OneJump.lean) states four equivalences with the ordinary halting oracle, for truth and compilation in the two named predicates and in their union. Its **three hypotheses are open**. They are definitions and structure fields, with no added axioms. The same file states the separate truth-table upper bound and hardness.

1. **Arithmetic, `Estimates T`.** For each total coefficient weight $K$ take a tail threshold $T(K)$ and monotone $L$. For signed sums $A$ of binary powers and $B$ of ternary powers on this tail, require $|B|\le sL(s)$ where $s=|A+B|$. This includes the mixed-zero case. For each fixed $C,d$, require $6(d+1)L(d+2dL(d2^h))\le N$ for all sufficiently large $N$ and $h\le CN+1$. The formal definitions are [Loss](lean/Extensions/Transport.lean) and [Slow](lean/Extensions/Approximation.lean).
2. **Formula projection, `Projection T`.** Produce a computable family of deterministic finite-state machines with Muller acceptance, a computable initial state and position from every formula and assignment, and a proof of the satisfaction equivalence. After the finite prefix, transitions must be determined by finite windows of the specified bin diagrams, starting at an appropriate good cut. This includes the effective uniformity needed for a compiler. [Sections 2 and 6](../two-power-degree/README.md) give the written plan.
3. **Lower bound, `Grid`.** Supply a computable reduction of halting to the coded formulas, valid on all assignments. This is the entire halting lower bound. The intended source is [Hieronymi and Schulz, Theorem B and §3](https://arxiv.org/abs/2110.11858), specifically the effective coding of labelled finite grids and computation histories. A proof of undecidability alone would not suffice.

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
(cd research/frontier/decision/lean && lake build FixedQuery.Jump FixedQuery.TarskiUpper FixedQuery.SentenceExpress FixedQuery.Second Mathlib.Algebra.BigOperators.Fin Mathlib.Tactic.Linarith Mathlib.Tactic.Ring)
python3 -I -S -B research/recurrent-degrees/lean/replay.py --packages research/frontier/decision/lean/.lake/packages
```

The [replay](lean/replay.py) checks package revisions and Lean version, rebuilds the project closure in a temporary directory, audits the extension declarations against standard axioms, compares hashes and public statements with [the inventory](lean/theorems.json) and runs `leanchecker --fresh`. The maintainer option `--record` updates the inventory only after a successful replay. The project reuses trusted compiled third-party libraries. It does not run the separate repeated-quadratic or publication builds.

Willy Nilsson posed and directed the research. Codex developed the proofs, code and tests in this extension. The parent note credits Claude Fable for the one-jump conjecture and near-dilation idea, GPT-6.3 Astra for two-scale transport, and Codex for the original proof and local reduction. Priority and independent expert assessment remain open. No existing publication or mathematical status is changed by this handoff.
