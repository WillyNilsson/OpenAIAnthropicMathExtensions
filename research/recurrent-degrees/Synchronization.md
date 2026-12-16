# Synchronized powers and split recurrences of order two

**Written proof for review, 16 December 2026.** Willy Nilsson asked for the classification. Codex developed this argument following the [earlier synchronization proposal](../two-power-degree/Synchrony.md). It uses the two-scale method credited in the [research handoff](README.md). The new logical argument uses a least witness and finite colors, with no algorithm for estimating the gaps between good cuts. This note claims ordinary computability of fixed queries. It leaves complexity, nonadaptive bounds, priority and independent review open.

## 1. Statement and verification boundary

Use the additive naturals with order, constants and one predicate for the **nonnegative range** of an integer sequence. Ignore multiplicity and enumeration order. We compare sentence truth and compilation of a formula into an ordinary decider on all assignments. The expense of choosing the decider can exceed the expense of using it.

**Theorem proposed here.** Let $2\le p<q$ be integers. For $s_n=p^n+q^n$, both problems are decidable if $p,q$ have a common positive power and both have degree $0'$ otherwise. Every fixed query has an ordinary decider. In particular this gives the one-jump answer for $2^n+3^n$. Section 7 gives the resulting classification of **every signed order-two presentation with integral characteristic roots**, including negative roots and repeated roots.

Here is precisely what the Lean replay establishes.

* [TwoRoots.classify](unified/Extensions/TwoRoots.lean) reduces every signed solution of $u_{n+2}=(p+q)u_{n+1}-pq\,u_n$ to either the computable case or equivalence with this synchronized sum. The latter case is exactly
  $p u_0 < u_1 \text{ and }u_1 \ne q u_0$.
  This test needs neither monotonicity nor a minimality promise on the input. [TwoRoots.decidability](unified/Extensions/TwoRoots.lean) gives an **unconditional iff** for ordinary decidability when one root is a positive power of two and the other a positive power of three, in either order. The halting lower bound for $2^n+3^n$ is unconditional.
* [SignedRoots.all_split](unified/Extensions/SignedRoots.lean) gives an **unconditional reduction for all signed roots**, including zero, opposite and repeated roots. It proves the exact test in Section 7 for passing to a reference predicate. [SignedRoots.decidability](unified/Extensions/SignedRoots.lean) gives the ordinary decidability iff also when the binary and ternary roots have arbitrary signs. [TwoRoots.repeated_codes](unified/Extensions/TwoRoots.lean) connects the positive repeated case to the actual weighted satisfaction codes.
* [Synchronized.upper](unified/Extensions/Synchronized.lean) proves the one-jump upper bound from `Geometry`. [Synchronized.sum_degree and degree](unified/Extensions/Synchronized.lean) give the matching degree statements for $2,3$ and the positive binary/ternary roots with that hypothesis. [Synchronized.signed](unified/Extensions/Synchronized.lean) covers both signs using the corresponding normalized bases. [Synchronized.fixed](unified/Extensions/Synchronized.lean) gives fixed-query deciders under the same arithmetic hypothesis.
* Sections 2–5 below give the **written proof of `Geometry`** for independent $p,q$. The raw return count and filter construction have Lean proofs as explained in Section 3. The bound on lost returns and the sparse covers still need formal proofs even for $2,3$. Section 6 explains the verified logical implication and gives the written arguments for other bases. The general split-root conclusion in Section 7 combines these arguments with earlier results. The entire table has not been checked by Lean.

The separate power predicates and their union already have [unconditional Lean proofs](unified/Extensions/Exact.lean) at bases two and three. An upper bound for them alone does not permit matching exponents.

## 2. Two quantitative estimates

Assume multiplicative independence. Write $\alpha=\log_p q>1$. It is irrational. A power $p^i$ has position $i$, and $q^i$ has position $\alpha i$. A row is a sum of signed powers of either base, with repetitions allowed. Its cost counts the units, so a coefficient $a$ costs $|a|$. We will always fix an upper bound $K$. Write $A,B$ for the two subtotals and $D=|A+B|$.

**Loss estimate.** There is a threshold $T$ such that if all positions are at least $T$, then

$$
 |A|+|B| \le D L(D), \qquad
 L(d)=\exp\!\left(C_K(1+\log\log(3+d))^{K+1}\right).
 \tag{1}
$$

In particular a late zero has both subtotals zero. At bases two and three the [rational logarithm bound](unified/Extensions/Logarithms.lean), [one-unit deletion](lean/Extensions/Peel.lean) and [loss estimate](lean/Extensions/BitBudget.lean) prove the needed integer inequalities. Restricting the exponents handles positive powers of those bases as well. Here are details for general independent integers, including those with a common prime factor.

For positive integers $a,b$ and nonnegative $i,j$, use the rational form of [Matveev's inequality](https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Consequences.lean) on $p,q,a/b$ with exponents $i,-j,1$. Whenever the ratio is different from one,

$$
 |a p^i/(b q^j)-1| \ge
 \exp[-C(1+\log\max(a,b))(1+\log(1+i+j))].
 \tag{2}
$$

The rational height of $a/b$ is bounded by the log of the larger integer. In the equality case, independence gives two primes for which the valuation vectors of $p,q$ form a nonsingular two by two matrix. Solving the two valuation equations gives $i+j=O(1+\log\max(a,b))$. This replaces any coprimality assumption.

For clarity, let $V=\max(|A|,|B|)$ and $W(V)=1+\log\log(3+V)$. First show $\log((V+1)/(D+1))\le C_k W(V)^{k+1}$ for rows of cost at most $k$, without any lower threshold. The empty row is immediate. Suppose it holds for $k-1$. Cases $V\le 4$ or $D\ge V/2$ are absorbed by the constant. Otherwise the subtotals have opposite signs and both magnitudes are at least $V/2$. Let $E=C_{k-1}W(2V)^k$, increasing the constant to at least one.

If some unit has size $w<V e^{-E}/8$, delete it. The new maximum lies between $V-w$ and $2V$, the new absolute total is at most $D+w$, and the inductive bound gives $V-w\le(D+w+1)e^E$. Absorb both occurrences of $w$ to get the claim. Otherwise divide each subtotal by the power at its smallest occurring exponent. The resulting positive magnitudes $a,b$ are at most $8e^E$. Each divisor is at most $V$, so its exponent is $O(\log V)$. For different magnitudes (2) bounds the log loss by $O((1+E)W(V))$. At equality the valuation argument bounds $\log V$ by $O(1+E)$. This proves the induction. Inverting the inequality is elementary. Beyond a constant the log loss is at most $\tfrac12\log(V+1)$, hence $V+1\le(D+1)^2$ there. Substitute this in $W(V)$. For $D=0$ the uniform bound on $V$ forces both subtotals zero once the smallest permitted power exceeds it, by divisibility. For $D\ge1$ absorb fixed factors into $C_K$. This proves (1).

**Counting estimate.** Among rows with $|A|,|B|\le C 2^m$ the number of different subtotal pairs is polynomial in $1+m$ for fixed $C,K$. For one base, discard zero sums and, for a nonzero sum of magnitude at most $U$, remove a unit of smallest power. By divisibility that power is at most $U$, and the remaining magnitude is at most $2U$. Stop when the remainder is zero. At most $K$ selected units of magnitude $\le 2^K U$ represent the value, giving only polynomially many choices. Compare [FiniteCut.represent](lean/Extensions/FiniteCut.lean). This counts **values**, even if a presentation contains canceling terms arbitrarily far out.

## 3. Simultaneous returns that preserve good cuts

For each integer budget $K\ge1$ put $M=10K+10$ and choose one integer $t_0\ge1$ beyond the threshold in (1). Choose an integer buffer $R\ge1$ and call a cut $t\ge t_0$ **good** if every row of cost at most $K$ with all positions at least $t+R$ has zero total or absolute total greater than

$$
 d_t=(M+1/(p+1))p^t .
$$

This number is never integral. We can make $t_0$ good by fixing $R$ large enough that $p^{t_0+R}>d_{t_0} L(d_{t_0})$. A nonzero subtotal is divisible by a power at least that large. Fix such a buffer once per budget. Declare smaller cuts bad.

We need one filter $L_*$ of vectors $h:\mathbb Z\to\mathbb N$. Parameterize them by a positive integer $H$, with $h_j$ the nearest integer to $\alpha^j H$ (fix any rule for ties). In particular $h_0=H$. Impose the following requirements in the filter.

1. $H$ goes to infinity. For every fixed $j$, $h_j-\alpha^j H\to0$, and $h_j$ is eventually divisible by any prescribed positive integer.
2. For every fixed budget, $t\ge t_0$ and $j$, the good bit at $t+h_j$ eventually equals the bit at $t$.

We prove the stronger return assertion that **every finite intersection of these requirements** (with fixed lower bounds, tolerances and periods) meets every interval $aN<H<bN$ for all sufficiently large $N$, for any fixed $0<a<b$. This makes the upward closure of these finite intersections a proper filter. Its every member has the same return property. The quantifiers matter. The lower bound on $N$ can depend on the finite requirements and on $a,b$.

Take the finite list of required speeds, including $0$ and the companions $j-1$ of all cut speeds. Let its size be $r$ and use a common multiple $P$ of all periods. For a large integer $Q$ first demand that every $\alpha^j H$ be within $1/Q$ of $P\mathbb Z$.

**Supply of raw returns.** There are at least $c N Q^{-r}$ choices for all large $N$ at each fixed $Q$, with $c>0$ independent of $Q$. To see this, reduce the vector of multiples of $(\alpha^j)_j$ modulo $P$. The closure of the nonnegative orbit is compact. Cover it by finitely many balls of radius $1/(3Q)$ in the maximum circle distance, centered at orbit points. Subtract the time of one such point from a time at the middle of the target interval. This gives a return there up to a bounded time error depending on $Q$. In the first $\lfloor(b-a)N/8\rfloor$ times, partition the torus into $O_P(Q^r)$ boxes of side at most $1/(3Q)$. Subtract the first visit to a most occupied box from each visit to that box. Adding these distinct nonnegative differences to the middle return proves the count. No independence of the various powers of $\alpha$ is needed.

**Shallow cancellations.** Fix one required cut $t$ and speed $j$ and write $d=d_t$. Translating the two exponent tails by $h_j,h_{j-1}$ respectively gives exactly the exponent tails for $t+h_j$. Indeed $(t+R)/\alpha$ is nonintegral and $h_j/\alpha-h_{j-1}=O(1/Q)$. Thus the translated normalized total has the form

$$
 A+\lambda B,\qquad
 \lambda=q^{h_{j-1}}/p^{h_j}=1+O(1/Q).
$$

A fixed witness of badness at $t$ persists by the nonintegral margin. Suppose $t$ is good and $0<|A+\lambda B|\le d$. For any fixed $J>0$ and $|B|\le Q^J$ we have $D\le d+O(|B|/Q)$, so $L(D)=Q^{o(1)}$ by (1). By $|B|\le DL(D)$, absorption first gives $D\le2d$ for large $Q$. Now $|B|\le 2dL(2d)$, hence $D\le d+o(1)$. Also $D\ne0$ by (1). Integrality contradicts goodness. The exponent $J$ will be fixed before $Q$.

**Deep cancellations.** For $2^m\le |B|<2^{m+1}$ above the cutoff we have $|A|=O(2^m)$ and only $O((1+m)^e)$ pairs by the counting estimate. For a fixed pair any two offending shifts have $|\lambda_1-\lambda_2|\le 2d\,2^{-m}$. Their $\lambda$ values lie in $[1/2,2]$. If $H_2>H_1$, put $i=\Delta h_j$, $k=\Delta h_{j-1}$. These are nonnegative and $O(1+\Delta H)$. Unless both differences vanish, independence and (2) with unit cofactors give

$$
 c_1(1+\Delta H)^{-C_1}
 \le |p^i/q^k-1|=|\lambda_1/\lambda_2-1|\le 4d\,2^{-m}.
$$

Repeated pairs of shift indices have bounded multiplicity since even one coordinate is rounded at a fixed positive speed. Thinning to one representative per pair therefore bounds the number of offending $H$ by $O(N2^{-m/C_1}+1)$ for each fixed subtotal pair, increasing constants if needed.

The additive one in this estimate cannot be summed over infinitely many depths. Apply (1) **at the translated cut** to see
$$
 q^{h_{j-1}} |B| \le d p^{h_j} L(d p^{h_j}).
$$
Hence $m=O((1+\log N)^{K+1})$. Summing the polynomial weights and dividing by $N$ bounds the discarded fraction, for $m\ge \lfloor J\log_2 Q\rfloor$, by
$$
 O(Q^{-J/(2C_1)}) + O((1+\log N)^{(e+1)(K+1)}/N).
$$
Take the maximum constants for the finite list, choose $J>2C_1 r$, then choose $Q$ large enough and finally $N$ large enough. Fewer returns are discarded than supplied. This proves the filter assertion. In particular every late proportional interval contains a good cut, by translating the one good cut $t_0$ at speed zero.

### What the rotation argument proves in Lean

[Rotation.supply](unified/Extensions/Rotation.lean) gives a simpler proof of the raw count for **any** finite list of positive real speeds. For every $P,Q\ge1$ and $r$ speeds $v_j$, every integer interval $[x,x+y]$ of sufficiently large length $y$ contains **more than** $y/(2(PQ)^r)$ distinct integers $H$ such that

$$
 \forall j\quad \exists k\in\mathbb N,\quad |v_j H-Pk|<1/Q.
$$

Color each time $n$ by the tuple of $\lfloor Q v_j n\rfloor\bmod PQ$. Let $B$ be the largest first visit to any color that occurs. For $y\ge2B$ choose a most frequent color in $[x+B,x+y]$. Subtract its first visit from each selected time. The differences are distinct, lie in the target interval, and satisfy every approximation by equality of the colors. This proves the claim without estimating $B$.

[Rotation.Rare](unified/Extensions/Rotation.lean) specifies a sufficient bound on the number of rejected shifts. Given finite additional tests and an interval $[ax,ax+x]$ with fixed positive integer $a$, one may include further speeds and increase precision before applying this bound. With the resulting parameters, at most $x/(2(PQ)^r)$ shifts need be excluded for every sufficiently large $x$. The condition holds unconditionally for the empty family of tests. For any family satisfying it, Lean proves proportional hits, growth, period divisibility, arbitrarily precise simultaneous shifts, preservation of every selected test and a path law for floors away from integer endpoints. See `Rotation.proportional`, `returns`, `periods`, `precise`, `decorate` and `floorPath`. [Synchronized.geometry_of_rotation](unified/Extensions/Synchronized.lean) reduces the remaining obligation to proving `Rare` for the required tests and constructing `SparseRows.Sparse` for that filter. In this application use $v_j=\alpha^j$ and tests of equality of good bits before and after each requested shift. The shallow and deep estimates above and the cover construction below are written arguments.

**Why a Sturmian word alone does not finish this step.** For $\alpha=\log_2 3$, the differences of $\lfloor n\alpha\rfloor$ give a Sturmian coding after subtracting one. Its finite factors recur with bounded gaps. Even fixed-coefficient comparisons can use additional thresholds. Set $x=\lfloor y\alpha\rfloor$. The test $4\cdot3^y<5\cdot2^x$ asks whether $\{y\alpha\}<\log_2(5/4)$. Every fixed local block of the difference word has boundary points among the finitely many relevant $\{-j\alpha\}$. The new threshold is none of these, by unique factorization at 5. Irrational rotation visits both sides arbitrarily close to it with identical blocks. Hence no fixed local block alone decides this comparison. This observation concerns local coding and leaves other logical reductions open. Moreover the good bits quantify over rows of bounded cost with **unbounded** offsets.

For related work see [Hieronymi, Ma, Oei, Schaeffer, Schulz and Shallit, *Decidability for Sturmian words*](https://doi.org/10.46298/lmcs-20%283%3A12%292024). Their uniform presentations and decidability result for the theory of the class of Presburger expansions by a single Sturmian word motivate the comparison. Applying it here would require a transfer to the synchronized range language. Claude Fable suggested checking this distinction in feedback relayed by Willy Nilsson.

## 4. The actual windows

We check the objects of [Paths.lean](unified/Extensions/Paths.lean) and [SparseRows.lean](unified/Extensions/SparseRows.lean). Write $L=L_*$. The dyadic hit condition in `Paths.Returns` follows by taking $1<a<b<2$. The growth and linear conditions on $h_j$ and `Synchronized.Periods` follow directly. No computability of $L$ is required.

A path of speed $s\in\mathbb Z$ is a nondecreasing $f:\mathbb N\to\mathbb N$ satisfying, for all sufficiently large fixed $x$ and each $j$,
$$
 f(x+h_j)=f(x)+h_{j+s} \quad\text{eventually in } L.
 \tag{3}
$$

Every such path satisfies $f(n)/n\to\alpha^s$. Fix one sufficiently large $x$ and apply (3) at $j=0$. For any small $\epsilon>0$ there are valid shifts with $x+H$ just below and just above $n$, within $\epsilon n$, for every sufficiently large $n$. Monotonicity squeezes $f(n)/n$ between $(1\pm\epsilon)\alpha^s+o(1)$. In particular the paths go to infinity.

A cell with speed $s$ consists of
$$
 y\le U(x),\qquad x\le V(y)
$$
with path speeds $s,-s$. A neighborhood is a finite union of cells. Its individual cell fibers are intervals, possibly empty. The lower endpoint $\min\{y:x\le V(y)\}$ satisfies (3) by applying the law for $V$ there and at its predecessor. Thus **the whole fiber** over $x+h_j$ is the translate by $h_{j+s}$ of the fiber over $x$. Reflection exchanges $U,V$. For composition use the two composed upper bounds in opposite orders. These constructions, finite unions and the linear bounds are Lean theorems.

For a finite coloring stable under (3) with the output unchanged, each color seen at a sufficiently late point occurs arbitrarily far out. The strictly next occurrence of that color is a speed-zero path. Apply stability on the finite interval up to and including the next occurrence. For a large $x$ take its previous occurrence $y$ of the same color. Every $z\in[y,x]$ satisfies $z\le x\le\operatorname{next}(z)$ for that color. The finite union over colors is a neighborhood. This is [Paths.repeatPoint](unified/Extensions/Paths.lean).

Here are additional path operations used below. Same-speed finite minima and maxima, compositions, fixed translations with truncation, and floors and ceilings of multiplication by $\alpha$ or its inverse all obey (3), with speeds adding under composition. For rounding, a fixed positive integer argument avoids the irrational boundary and the displacement error tends to zero. Use iterated steps for general speeds. Both the preceding and the following good cut, inclusively, are speed-zero paths. For the preceding one use zero if none exists. Once the previous good cut lies beyond $t_0$, the finite interval between it and the given argument copies exactly. The same argument applies forwards. Finally the greatest $y$ with $f(y)\le x$ has inverse speed, using that point and its successor. At an empty initial fiber use zero.

## 5. Verification of the sparse-row condition

Fix the data of `SparseRows.Sparse`. They are a finite set of slots $i$, a shift speed $s_i$ for each, finite lists of cells $w_i$, a row of fixed signed coefficients on slots, and a bound on the weight of an unrelated row. Use a single budget $K\ge1$ covering **both expanded rows**, doubling each weight because $u_n=p^n+q^n$. Use the cuts and buffer for this budget.

At center $x$ and slot values $v_i$, `Fits` means that for filter-eventually all $h$, the pair $(x+h_0,v_i+h_{s_i})$ lies in one of the cells of $w_i$ for each $i$. For all sufficiently large $x$ this forces $(x,v_i)$ into a cell of speed exactly $s_i$. Indeed a cell of speed $a$ satisfies $y/z\to\alpha^a$ as its first coordinate $z\to\infty$, by the two path asymptotics. On the shifted pair the ratio tends to $\alpha^{s_i}$. Eliminate the finitely many unequal speeds, then apply the exact fiber identity in reverse for every remaining cell at the fixed $x$. Properness of the filter gives a cell at $x$. This argument works uniformly above the maximum of the finite copying cutoffs. The exclusion of wrong speeds only needs convergence for each fixed tuple.

Split each mobile entry into its two powers. Put the $p$ part of slot $i$ at **level** $s_i$ and its $q$ part at level $s_i+1$. There are finitely many levels. For each level $g$ we construct two nondecreasing integer paths $\ell_g,U_g$ of speed $g$ such that at every large center $x$ the following hold.

1. Both endpoints are good cuts.
2. All positions at level $g$ in any fitting tuple lie in $[\ell_g(x)+R,U_g(x)]$.
3. $\ell_g(x+1)\le U_g(x)$.

For each allowed cell of the correct speed use its two endpoint paths. For a $q$ part apply floor and ceiling after multiplying the respective endpoints by $\alpha$. Add a nominal path of speed $g$ (iterate the scaling steps from the identity) at $x$ and $x+1$ to the list of bounds. Use the previous good cut at the minimum minus $R$ with truncation, and the next good cut at the maximum. These choices prove all three assertions, even when some cell lists are empty. They also show that all level intervals, including fixed extra buffers, are strictly ordered by $g$ at large centers, since their slopes are $\alpha^g$.

Color a tuple by the **highest level with nonzero subtotal and the sign of that subtotal**. Give the all-zero case one extra color. This defines a finite color on every tuple. For a fixed late fitting tuple, moving the center by $h_j$ and slots by $h_{j+s_i}$ multiplies the $p$ subtotal at level $g$ by $p^{h_{j+g}}$ and the $q$ subtotal there by $q^{h_{j+g-1}}$. The ratio of these multipliers tends to one. A fixed nonzero subtotal thus retains its sign eventually. At zero, (1) shows both parts vanish separately. This proves `Cover.stable`.

If $g$ is the selected level, its magnitude exceeds $M p^{\ell_g(x)}$ by goodness. All lower levels together have magnitude at most $Kp^{\ell_g(x)}$. Thus the whole row has the selected sign and fits the band
$$
 [(K+2)p^{\ell_g(x)},\ (K+3)p^{U_g(x)}].
$$
The upper bound follows by summing absolute values through level $g$ and ignoring higher zero subtotals. Consecutive bands overlap by property 3 and monotonicity. Freeze each band at its first valid value below a common starting cutoff. For the zero color take the constant interval $[0,0]$. This proves `Cover.sign`, `Cover.fit` and the global overlap requirement.

For each level and center $t$ exclude all static indices $i$ having either position $i$ or $\alpha i$ in
$$
 [\ell_g(t),U_g(t)+R].
$$
These exclusions are covered by finitely many cells. Use upper endpoint $U_g+R$ and lower endpoint $\ell_g$ for the first position, and round the endpoints outwards after dividing by $\alpha$ for the second. Convert a lower endpoint $f(t)\le i$ to $t\le\max\{z:f(z)\le i\}$, using the inverse path above. Extra exclusions cause no problem.

Fix a color of level $g$. Consider any signed static row outside these cells, at **any** sufficiently large center $t$, and allow an extra signed integer with absolute value at most $t$. The low part including this integer has magnitude at most $Kp^{\ell_g(t)}+t<(K+2)p^{\ell_g(t)}$, since $\ell_g(t)\sim\alpha^g t$. The high part is zero or has magnitude greater than $M p^{U_g(t)}$ by goodness at the upper cut. In the latter case the whole magnitude exceeds $(K+3)p^{U_g(t)}$. This is precisely `Cover.exclude`, including the scalar allowance. Take one cutoff for all the finitely many estimates. This proves `SparseRows.Sparse` and hence `Geometry` in the written argument.

## 6. From arithmetic to the degree

### Upper bound

Here is how the Lean implication uses Section 5.

* [SparseRows.bands](unified/Extensions/SparseRows.lean) specializes the arithmetic row to any finite tuple of moving indices. [Bands.signs](unified/Extensions/Bands.lean) splits an arbitrary linear term into its moving and static sums. If the static absolute value is outside the chosen band at every intermediate center, consecutive overlap prevents it from changing sides. The color then fixes the sign test. [Synchronized.residues](unified/Extensions/Synchronized.lean) uses eventual periodicity of powers and divisibility of shifts for congruences.
* [Windows.least](unified/Extensions/Windows.lean) applies a finite description to one moving variable, with everything else fixed. A least witness must be small relative to the numerical parameters or near another index. Otherwise the earlier occurrence of its color works, including the full interval test on the way back.
* For [projection](unified/Extensions/Projection.lean), apply that witness fact to the child formula. A witness close to the moving center can be included as an extra moving coordinate in a cell. Color the original tuple by the **set of realized child colors** in the fiber. Its exact copying law proves stability in both directions. A small witness or one close to a frozen index stays frozen after enlarging the exclusion neighborhood by reflection and composition. Boolean operations use the same description or a product. This yields the induction over arbitrary index quantifiers.
* [WindowBound.witness](unified/Extensions/WindowBound.lean) uses ordinary-variable elimination and the linear index bound to obtain a finite tower height for each fixed coded formula. [SearchHeight.compiler](unified/Extensions/SearchHeight.lean) tries heights in turn. Failure is witnessed by a finite computation at one depth and assignment where an unbounded trial succeeds but all bounded trials fail. One halting question decides each such search. The proof of correctness is by induction on evaluation depth, as in [BoundedWitnesses `1](BoundedWitnesses.md). The selected decider has no oracle.

### Independent bases give the lower bound

The synchronized predicate gives both power predicates. Its successor pairs $x,y$ give $q x-y=(q-p)p^n$ and $y-p x=(q-p)q^n$. All coefficients are fixed.

For completeness the word argument of [Hieronymi and Schulz](https://arxiv.org/abs/2110.11858) and [the binary/ternary formalization](README.md#how-the-computation-fits-in-a-word) extends as follows. Fix powers $b=p^k,c=p^{k+R}$. Mark a $q$-power $y$ with a $p$-power $x\in[b,c)$ if some $p$-power $z\ge c$ satisfies $z+x\le y<z+px$. The choices of $z$ and of $x$ are unique, since $px\le c\le z$ and distinct successive $p$-powers differ by a factor at least two.

Every finite sequence of letters $p^{k+r}$ with $0\le r<R$ is realized on consecutive marks for a suitable common $k$. Here is the isolation proof. Put $D=p^R$, choose $q^M>12D$, and start with $p^n>Dq^M$. Work in normalized coordinates $y/p^k$. For a desired letter choose the interval $(a,b')=(p^n+p^r,p^n+p^{r+1})$, of length at least one. With $w_t=D/q^t$ choose the **least** $t>M$ admitting a $p$-power $p^s$ with
$$
 a+1/3-2w_t < p^s/q^t < b'-1/3+w_t .
$$
Existence follows from irrational rotation of $t\log_p q$ modulo one. The interval $(p^s/q^t,p^s/q^t+w_t)$ lies inside the desired interval and $s>n$. No intermediate $0<v<t$ can put a point of this smaller interval into $[p^u,p^u+D)$ after multiplication by $q^v$. For $v\le M$, $u\ge n$ and the two integers $q^v,p^{u-n}$ would differ by less than one by $Dq^M<p^n$, contradicting independence. For $v>M$, intersection would force $p^u/q^v$ to satisfy the same two strict inequalities at $v$ since $w_v\ge3w_t$ (here $q\ge3$). This contradicts minimality. Iterate using $s$ for the next target. Choose a terminal $q^m/p^k$ in the final target with $m$ larger than the sum of all intervening gaps, again by irrational rotation. Pull it back through all gaps. Each point gives the desired mark with $z\ge c$, and the exclusions preclude intervening marks.

Use $b$ as a row marker, and $b p^{v+1}$ for register value or state number $v$. A fixed counter machine has a fixed row length. Reading successive marked positions, require a first row with the specified input, a last accepting row, and at every earlier row marker a valid transition to a row marker exactly one row later, no later than the last. Increment is multiplication by the fixed constant $p$, decrement its reverse and zero is $pb$. Strict increase of positions bounded by the terminal position makes every certificate a real finite run. Conversely choose $R$ large enough for a given run and realize its word. The input multiplier is computably written by repeated addition in each sentence. This is a halting reduction, hence also a compiler lower bound by running output code. The checked $2,3$ version is [OneJump.halting_reduction](lean/Extensions/OneJump.lean).

### Dependent bases

Write $p=d^a,q=d^b$ with $d\ge2$ by integer prime factorization. For sentences apply the same ordinary-variable elimination. Fixed numerical constants can be treated as coefficients at exponent zero. Every sign test on powers of $d$ with affine exponents is Presburger on the indices. Sort the exponents and split wherever a gap exceeds a fixed $G$ with $d^G$ greater than the total coefficient weight. The highest nonzero group controls the sign by divisibility at its smallest exponent. Within a group all offsets are bounded by the number of terms times $G$, so finitely many Presburger cases give each sign and zero test. Congruences use eventual periodicity. The remaining quantified formula is Presburger. A decision procedure for sentences supplies a compiler by inserting the assignment as numerals.

## 7. Classification for a split equation of order two

Consider any $u_0,u_1,c_0,c_1\in\mathbb Z$ and $u_{n+2}=c_0 u_n+c_1 u_{n+1}$ with $X^2-c_1X-c_0$ split over $\mathbb Q$. Its roots are integers. The following **written corollary** gives both the truth and compiler degree. In every case every fixed formula has an ordinary decision procedure. Use the rows in order. An active term has nonzero coefficient in the solution.

| First applicable condition | Degree |
| --- | --- |
| A zero root, all root magnitudes at most one, or a solution equal to a single unweighted exponential | Computable |
| Repeated root $r$, $\lvert r\rvert\ge2$, and $u_n=(A+Bn)r^n$ with $B\ne0$ | $0''$ if $r<0$ or $B>0$, otherwise computable |
| Two distinct roots of the same magnitude, or the smaller magnitude at most one | Computable |
| Remaining cases, write $u_n=A r^n+B s^n$ with $2\le \lvert r\rvert<\lvert s\rvert$ and $AB\ne0$ | $0'$ if $(s<0\text{ or }B>0)$ and $\lvert r\rvert,\lvert s\rvert$ are multiplicatively independent, otherwise computable |

Zero roots are discarded after the finite transient. At magnitudes at most one, parity splitting yields affine or constant branches. For a pure exponential or two opposite roots, each parity yields at most one geometric progression. When there is also a root of magnitude one, its contribution is constant on each parity. Each positive unbounded branch is thus a fixed rational affine image of powers of the same base. Clear denominators in the predicate definition. Negative tails contribute only finitely many observations. Decidability follows by the unary power theorem. Finite changes of any predicate are harmless, since fixed numerals permit translations in both directions.

For $r=s\ne0$, $A=u_0$ and $B=u_1/r-u_0$. With $B=0$ we have a pure power. For $r>1$ and $B<0$ the range is finite after clipping. For $r<-1$ and $B\ne0$ exactly one parity survives eventually. On that parity we obtain a positive-leading affine weight times $(r^2)^k$. Thus in every hard repeated case the range agrees up to finitely many entries with that of a strictly increasing tail $v_k=(a+bk)d^k$, with $a,b$ rational, $b>0$, and $d\ge2$ an integer. It is interdefinable with the range of $k d^k$. For adjacent $v_k,v_{k+1}$ the difference $v_{k+1}-d v_k=bd\,d^k$ recovers $d^k$ and then $k d^k$. Conversely consecutive weighted powers recover $d^k$ by the same subtraction, hence $v_k$. Clear rational coefficients and handle the prefix separately. Apply [the two-jump theorem for weighted powers](../frontier/decision/lean/FixedQuery/SentenceDegree.lean). Its lower proof belongs to the decision project, outside the combined replay.

For distinct roots with unequal magnitudes put
$$
 A=(s u_0-u_1)/(s-r),\qquad B=(u_1-r u_0)/(s-r).
$$
If the dominant root $s$ is positive with $B<0$, the observed range is finite. If $s<0$, take the unique parity $\epsilon$ with $B s^\epsilon>0$. Its tail has positive bases $r^2,s^2$ with both coefficients nonzero and positive dominant coefficient. No other unbounded positive branch remains. Independence is unchanged by squaring. For either surviving case of positive bases the result follows from Section 1. In fact for a positive dominant coefficient the solution eventually strictly increases. The consecutive pair has invertible coefficient matrix with determinant $AB(s-r)$ and therefore recovers the aligned powers.

There remains $s>0$, $B>0$, $r<0$ with $|r|\ge2$. The full tail still strictly increases, since the ratio of successive terms tends to $s>1$. Two consecutive observations recover the signed smaller power and the positive larger one by the same matrix. Absolute value of a signed difference is additively definable. Conversely the synchronized sum of the **positive** magnitudes gives their aligned powers. The residue of $|r|^n$ modulo $|r|+1$ distinguishes even from odd $n$, hence recovers the sign. This gives both translations even with the smaller negative root. All uses of successors can be restricted beyond a fixed initial maximum and missing finitely many pairs inserted explicitly. This proves the table.

### Exact reduction checked by Lean

Order the roots so that $|r|\le |s|$. Put $\Delta_t=u_1-t u_0$. The finite condition in [SignedRoots.Test](unified/Extensions/SignedRoots.lean) is

$$
 |r|\ge2,\quad r+s\ne0,\quad \Delta_r\Delta_s\ne0,\quad
 (s<0\ \lor\ \Delta_r>0).
$$

If it fails, [SignedRoots.all_split](unified/Extensions/SignedRoots.lean) gives ordinary decidability and compilation. If it holds, the predicate is equivalent by primitive recursive formula translations to a canonical predicate. Set $(p,q)=(r,s)$ when both roots are positive, and $(p,q)=(r^2,s^2)$ otherwise. For $p=q$ use $np^n$. For $p<q$ use $p^n+q^n$. In particular **passing the test does not imply undecidability** for dependent distinct bases. The dependent-case decision argument is in Section 6.

The formal proof splits the recurrence into $u_{2i}$ and $u_{2i+1}$. On these branches the two initial differences for $r^2$ are $(r+s)\Delta_r$ and $s(r+s)\Delta_r$. If the larger root is negative and the test succeeds, exactly one branch disappears eventually. The proof corrects the finitely many exceptional observations even if a value occurs on both branches. If only the smaller root is negative, the first differences of the two consecutive parities are eventually positive. The proof reads $r^n$ at the same hidden index as $u_n$, retaining this reading only when it is nonnegative. This isolates the even branch. Both branches solve the same equation at squared roots, so that one branch recovers the other. This supplies a second proof of the negative smaller case above.

On the weighted side [TwoRoots.repeated_codes](unified/Extensions/TwoRoots.lean) reaches the actual satisfaction predicate of the decision project. On the synchronized side [SignedRoots.lower](unified/Extensions/SignedRoots.lean) recovers both power predicates when the original magnitudes are positive powers of two and three. Squaring preserves that condition. The signed one-jump upper still requires `Geometry`.

### Executable decisions and limitations

[split_order_two.py](split_order_two.py) evaluates the table on initial values and equation coefficients, including nonminimal presentations. It uses exact integer and rational operations. It reports the Lean reduction and its coverage separately. The dependence test divides the larger base by the smaller until equality or failed exact division. For two powers of one integer this is subtraction on their exponents. Conversely each successful division preserves multiplicative dependence in both directions. The program itself is a diagnostic implementation. For example $c_0=-6,c_1=5$ gives the same equation in each row below.

| $(u_0,u_1)$ | Solution | Written degree | Lean here |
| --- | --- | --- | --- |
| $(2,5)$ | $2^n+3^n$ | $0'$ | Unconditional halting lower bound, conditional upper |
| $(1,3)$ | $3^n$ | Computable | Unconditional |
| $(0,-1)$ | $2^n-3^n$ | Computable | Unconditional |
| $(-1,0)$ | $2\cdot3^n-3\cdot2^n$ | $0'$ | Unconditional halting lower bound, conditional upper |

The table does not classify an arbitrary equation with nonsplit roots or a general higher-order recurrence. In particular the proof of (1) for two bases does not bound simultaneous cancellation among three unrelated bases. Also, for larger order, several positive subsequences may remain visible together with no definable labels. [The obstruction](unified/Extensions/Obstruction.lean) explains why the minimal equation alone cannot solve the full problem.
