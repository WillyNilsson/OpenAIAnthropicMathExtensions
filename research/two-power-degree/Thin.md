# A clipped repeated root with very sparse observations

**Proposed reduction · 15 December 2026**

GPT-6.3 Astra supplied this counterexample to unrestricted state recovery in its [first reading, Section 6](astra-state-recovery.txt). Codex gives a different gap argument below which also reduces its complete theory to a question about a colored order. This does not assign that order an exact Turing degree.

**Follow-up.** [Curves.md](Curves.md) shows that the hits below include many multiples of convergent denominators and considers a different two-phase example with a curved zero set. The order-theory question in Section 4 remains open.

## 1. A phase window that shrinks

Let $z=3+4i$, $w=z/5=e^{2\pi i\alpha}$, and

$$
 u_n=5^n+n(z^n+\bar z^n-2\cdot5^n)
     =5^n\bigl(1-2n(1-\cos(2\pi n\alpha))\bigr).
$$

This is an integer linear recurrence annihilated by $(X-5)^2(X^2-6X+25)^2$. The phase $w$ is not a root of unity since the only roots of unity in $\mathbb Q(i)$ are the Gaussian units. Its normalized highest-degree part is nonpositive everywhere. Nevertheless along all sufficiently large convergent denominators $q$ we have $\|q\alpha\|<1/q$ and $2q(1-\cos(2\pi q\alpha))=O(1/q)$. Infinitely many terms are positive.

Put $S=\{n:u_n\ge0\}$ and $U=\{u_n:n\in S\}$. Every $n\in S$ with $n>0$ has $\|n\alpha\|\le C/\sqrt n$ by the elementary lower bound for $1-\cos$ on the half-period. If $n,n+h\in S$ with $h>0$, then $\|h\alpha\|\le2C/\sqrt n$. The effective two-logarithm bound for the fixed algebraic $w$ and $-1$ gives $\|h\alpha\|\ge c h^{-A}$. Thus $h\ge c_1 n^\delta$ for a fixed effective $\delta>0$.

## 2. A lower bound at the edge

Let $\xi_\pm$ be the two roots of $n X^2+(1-2n)X+n$. They are on the unit circle, have degree at most two and logarithmic height $O(\log(2+n))$. For $v=w^n$ we have

$$
 u_n/5^n=n v^{-1}(v-\xi_+)(v-\xi_-).
$$

For sufficiently large $n$, $v$ cannot equal either root because its height is $n h(w)$ with $h(w)>0$. The complex linear-forms-in-logarithms estimate gives, for both signs,

$$
 |w^n-\xi_\pm|\ge \exp(-C_2\log^2(2+n)).
$$

Indeed the field degree is at most four, the only varying height is $O(\log(2+n))$, and the exponent bound is $O(n)$ after adjusting the arguments by a multiple of the logarithm of $-1$. Use the bounded-degree, height-dependent form of [Baker and Wüstholz](https://doi.org/10.1515/crll.1993.442.19), also discussed in [Karimov, Nieuwveld and Ouaknine, Section 2.3](https://arxiv.org/pdf/2609.20415). Therefore on the positive tail

$$
 5^n \exp(-C_3\log^2(2+n)) \le u_n \le 5^n .
$$

Together with the gap estimate this proves $u_{n+h}/u_n\to\infty$ uniformly over successive sufficiently late observations. For $h\le n$ use $c_1n^\delta\log5-C_3\log^2(2+2n)\to\infty$ in the logarithm. For $h>n$ use $h\log5-C_3\log^2(2+2h)$. The thresholds are effective. Thus after finite changes the observed order agrees with time order and the increasing list has successive ratios tending effectively to infinity.

## 3. Why the full state cannot be recovered

This argument works for any increasing infinite range $v_i$ with $v_{i+1}/v_i\to\infty$. Suppose it defines the powers of five over addition. Eliminate ordinary bound variables as in [Section 2 of the two-base note](README.md), keeping one free value $x$ and quantifiers over ordered list indices. Take a common positive multiple $M$ of the remaining congruence moduli. For all sufficiently large $x=5^n$, truth differs at $x+M$. Thus some comparison must change for some finite tuple of values. This forces an equality

$$
 a x=c+\sum_{j=1}^k b_j v_{i_j}
$$

with $a\ne0$, from a fixed finite set of coefficient patterns. The bounded integer discrepancy from the step $M$ is absorbed in $c$.

Combine repeated indices and remove zero coefficients. For large $x$ the largest surviving list value must be within fixed positive constant factors of $x$ because all earlier terms together are negligible compared to it. The intervals $[c_4v_i,C_4v_i]$ cannot cover every large power of five since the ratios between successive intervals tend to infinity. Contradiction.

For the displayed recurrence, a full consecutive state would isolate the $5$-primary component $(1-2n)5^n$ by a rational shift polynomial. One further difference recovers $5^n$. The clipped range therefore cannot define the full state. The characteristic polynomial alone would give a misleading answer if one assumed access to the full ordered sequence.

## 4. A smaller problem with exactly the same truth degree

For a fixed effectively given increasing infinite range $v_i$ with successive ratios tending effectively to infinity, form its ordered word with predicates $C_{m,r}(i)$ meaning $v_i\equiv r\bmod m$, for every positive modulus $m$ and residue $r$. Each input formula uses only finitely many of the effectively indexed colors.

The first-order theory of this colored order and the first-order additive theory with the range predicate effectively translate to one another on sentences.

* The order and residue colors are interpretable on the ordered range using additive congruences.
* In the other direction eliminate ordinary quantifiers first. Replace each congruence by the finite residue cases. In each comparison, split into order and equality patterns on indices, collecting coefficients. Compute a cutoff beyond which the highest surviving term dominates the constant and all smaller terms together. The sign is then the sign of that coefficient. If all surviving indices are below the cutoff, tabulate the finite initial values. Each fixed initial index can be named by its number of predecessors.

Thus for the example the outstanding question is exactly the order theory of the hits of the shrinking window, colored by the eventually periodic residues of $u_n$ at the retained times. The chronological residue sequence before filtering is effectively ultimately periodic modulo each $m$. That observation alone tells us nothing about eventual periodicity **after** filtering. The exact Turing degree of this colored order is open. The next sections give an upper bound and recover some of the original time colors. Section 3 already rules out ordinary multiplication in this example, since multiplication would define the powers of five.

This work is an unverified written argument. Finitely many computed hits illustrate the mechanism but do not certify its asymptotic or definability conclusions.

## 5. What can be compiled with the truth oracle?

**Extension, 16 December 2026.** Claude Fable suggested the connection to Semënov's sparse predicates and proposed tracking the acceptance times. Codex gives the following direct argument and a partial inverse in Section 6. The distinction between residues of values and residues of times matters. Compare [Semënov, On certain extensions of the arithmetic of addition of natural numbers, Theorem 3](https://doi.org/10.1070/IM1980v015n02ABEH001252). That criterion involves an additional order theory. Fast growth alone is not a decision procedure for the residue information.

**Proposed general proposition.** Given a computable strictly increasing infinite list of natural numbers whose successive ratios tend effectively to infinity, every fixed first-order query over addition, order and its range is computable at every arity. The least Turing degree that compiles those queries to ordinary deciders is exactly that of sentence truth, hence exactly that of the value-residue word in Section 4. All three are at most $0''$. Here a compiler need only return some correct program. The equivalence does not specify a canonical program.

First remove ordinary quantified variables by [the least-witness argument](README.md), keeping the ordinary inputs free. For a fixed formula the remaining tests are linear inequalities or congruences on inputs and list values, with quantifiers over list positions. Let $H$ exceed the sum of absolute coefficients in each test. Given inputs, compute an initial segment such that, beyond it, $v_i>2H v_{i-1}$ and $v_i$ is greater than twice the absolute ordinary contribution to every inequality. If the largest surviving position is in this suffix, its integer coefficient has absolute value at least one, so its sign decides the comparison. Coincident positions and cancellations are handled by first grouping equal positions and deleting zero coefficients. If only prefix indices survive, evaluate the test directly. Congruences need only the finitely many indicated value colors.

Split each index quantifier between the finite prefix and the infinite suffix. Evaluate prefix quantifiers by finite enumeration. For each assignment to the prefix variables, relative order with suffix variables is fixed and only order, equality and colors occur within the suffix. This leaves a Boolean combination of suffix sentences of **bounded quantifier rank independent of the input**, since enumerating a finite quantifier introduces only Boolean operations. For fixed vocabulary and rank there are finitely many effective types. For instance, build representatives of Boolean combinations of the atomic formulas with a bounded list of variable names, then recursively add one-variable quantifications using the preceding rank, allowing redundant representatives. Thus it suffices to decide the rank-$r$ type of the suffix at the computed cut.

Here is why a compiler can choose all the needed finite information using only the truth of the colored order.

* For cuts $i,j$ write $i\sim j$ if there exists $k\ge\max(i,j)$ for which the finite intervals $[i,k)$ and $[j,k)$ have the same rank-$r$ type. This is first-order expressible by relativizing the finite type tests to the two intervals. Equivalence persists when the common end advances, by concatenation of ordered structures. This also proves transitivity. For a fixed pair the relation can be semidecided by computing the words and trying endpoints.
* The number of classes is bounded by the number of finite interval types. Otherwise choose more inequivalent cuts and compare them at one common finite end. Two of their intervals must then agree. Equivalent cuts have identical suffix types, by appending the same infinite suffix. The concatenation rule follows directly from playing the two rank-$r$ comparison games separately on the two summands.
* A truth oracle finds a finite list of representatives by testing whether every cut is equivalent to one of the first $b$ cuts for successive $b$. It also computes the suffix type at each representative by relativization. These are first-order questions about the original word, since each initial position has a fixed finite number of predecessors. Store this finite information in the emitted program. At run time search until the desired cut merges with one representative and return the stored type. The search terminates without an oracle.

Sentence truth is conversely computable from any such compiler by running its output. For the upper bound translate a sentence on a computable finite-alphabet projection of the word to a deterministic Muller automaton. Each state recurs infinitely often according to a $\Pi^0_2$ test. This even gives a nonadaptive reduction for the truth upper bound. An explicit reference for the automata background is [Diekert and Gastin, First-order definable languages](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DG-WT08.pdf). As a consequence, unrestricted multiplication cannot be definable. This last assertion also follows directly from Section 3 in the example.

**An exact recurrence test.** Instead of the raw continued fraction one can specify a precise oracle on the observed word. Given a modulus and a finite-word first-order sentence, ask whether arbitrarily long prefixes of the value-residue word satisfy it. This oracle reduces back to word truth by quantifying the endpoint and relativizing. Conversely use the deterministic counter-free automaton characterization of first-order infinite-word languages with an acceptance condition depending only on the states visited infinitely often (Thomas, discussed in [Diekert and Gastin, p. 264](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DG-WT08.pdf#page=4)). Each state-preimage language on finite words is counter-free, hence first-order by the finite-word theorem. These translations are effective, even by enumeration and automata equivalence. Asking the prefix question once per state decides the sentence. Multiple colors can be combined using a common modulus. This identifies the needed recurrence information for the **observed** word, without asserting a decision method for that information.

## 6. A partial inverse from observed values to actual times

Put $T_0=2,T_1=6,T_{n+2}=6T_{n+1}-25T_n$ and allow the more general integer sequence
$$
 u_n(c)=(c-2n)5^n+nT_n
$$
for any fixed integer $c$. The above example has $c=1$. The [Lean proof](lean/Extensions/Sparse.lean) checks that $T_n=(3+4i)^n+(3-4i)^n$ and proves the following equivalence independently of any sign or approximation assumption. For all $k\ge0$ and $n,m\ge k$,
$$
 u_n(c)\equiv u_m(c)\pmod{5^k}
 \quad\Longleftrightarrow\quad n\equiv m\pmod{5^k}.                \tag{1}
$$
In particular, at time $n\ge k$ a query for $n\equiv r\bmod 5^k$ is exactly the additive congruence with **one** constant $u_{k5^k+r}(c)$ modulo $5^k$. That constant need not itself be observed. Its standard nonnegative residue is enough.

Here is the arithmetic. For $n\ge1$, $T_n\equiv1\bmod5$. Put $\Delta_k(n)=T_{n+5^k}-T_n$. We claim $5^{k+1}\mid\Delta_k(n)$ for $n\ge k+1$. The first case follows from $T_n\equiv1\bmod5$. The same recurrence gives
$$
 \Delta_k(i+1)-\Delta_k(i)=5\Delta_k(i)-25\Delta_k(i-1).
$$
Hence on $i\ge k+2$ the differences $\Delta_k$ are constant modulo $5^{k+2}$. Summing the five consecutive jumps of size $5^k$ proves the induction step. Thus for $n,m\ge k+1$ agreeing modulo $5^k$, their traces agree modulo $5^{k+1}$. The term containing $5^n$ vanishes at this precision, and
$$
 u_n(c)-u_m(c)\equiv n-m\pmod{5^{k+1}}.
$$
This lifts the equivalence one digit at a time, starting with modulus one.

Write $W_{\rm time}$ for the increasing word of retained indices with all residue colors, $W_5$ for its restriction to powers of five, and $W_{\rm val}$ for the residue word of the observed values. In the $c=1$ example the eventual agreement between value order and time order justifies working past a computable finite prefix. In particular early duplicate values are not identified with distinct positions in the range. On the tail we have
$$
 \operatorname{Th}(W_5)\ \le_T\ \operatorname{Th}(W_{\rm val})
 \ \le_T\ \operatorname{Th}(W_{\rm time}).
$$
The first reduction uses (1). For the second, compute the preperiod and period of the integer recurrence modulo each required modulus by finite-state iteration. The corresponding retained time residues suffice after the prefix. This direction alone does not give equality.

## 7. A denominator test for the Ostrowski digits

Take $0<\alpha<1/2$ from Section 1. Write $p_i/q_i$ for its convergents, starting at $0/1$, and $\delta_i=|q_i\alpha-p_i|$, $\delta_{-1}=1$. Use the [best approximation and Ostrowski facts](https://www.math.uh.edu/~haynes/files/AperiodicNotes.pdf#page=12). Write $n=\sum_i b_i q_i$ in canonical Ostrowski digits with $0\le b_0<a_1$, $0\le b_i\le a_{i+1}$ and $b_i=a_{i+1}$ for $i>0$ forcing $b_{i-1}=0$. Let $j$ be the first nonzero digit. Then
$$
 \delta_{j+1}\le\|n\alpha\|\le\delta_{j-1}.
$$
Indeed the signed errors alternate and $\delta_{i-1}=a_{i+1}\delta_i+\delta_{i+1}$. The maximum possible opposing tail telescopes to $\delta_j$ before enforcing the digit rule. The first opposing digit must be at least one below its maximum, saving $\delta_{j+1}$. The same-sign terms are at most $\delta_{j-1}$ by the same telescoping calculation. For $j\ge1$ this upper bound is at most $\alpha<1/2$. For $j=0$ the strict bound at digit zero improves the upper bound to $1-\alpha$, so wrapping around the circle still leaves distance at least $\delta_1$.

For $c=1$ the exact test is $4n\sin^2(\pi\|n\alpha\|)\le1$. Using $2x\le\sin(\pi x)\le\pi x$ on $[0,1/2]$ and $1/(q_{i+1}+q_i)<\delta_i<1/q_{i+1}$ gives the following bracket.
$$
 q_j\ge2\pi\sqrt n\quad\Longrightarrow\quad u_n\ge0
 \quad\Longrightarrow\quad q_{j+2}>2\sqrt n .
$$
Thus the relevant quantity is the **denominator at the first nonzero digit**, with a two-step uncertainty and absolute constants. If $\log q_i=\lambda i+o(i)$ with $0<\lambda<\infty$, the cutoff in digit length is asymptotically halfway up to $o(i)$ digits. No such regularity is assumed here. The bracket does not determine the intervening cases, and occurrence of finite continued-fraction blocks does not supply an algorithm for all the prefix tests of Section 5.

The [exact checks](check_classification.py) verified the permutation and a second period for 488,280 residue classes through $5^8$, with both $c=1$ and $c=-3$. On $1\le n\le8192$ the stricter sufficient condition $q_j\ge7\sqrt n$ certified 16 hits, the necessary condition excluded 7,672 times and the bracket left 504 undecided. There were 59 actual hits, tested by integer recurrence. The initial continued-fraction digits were certified using rational alternating-series bounds for $\arctan(1/2)/\pi$.


## 8. Even parity is lost by a decoder looking at one value

For the specific $c=1$ sequence, **no finite set of value residues eventually determines the parity of the retained time**. This follows from the corrected local construction in [Astra's report](astra-sparse.txt). Its opening stronger claim about *all* primes other than five was retracted within the report. We use only the corrected argument. Below is a finite construction that needs no infinite compatible choice. It also works simultaneously for the time residues modulo $3,7,13,17$.

Let $M$ be any proposed joint value modulus. Choose $B$ at least 17 and at least every prime dividing $M$. Give every prime $\ell\le B$ a common exponent precision $K$ larger than every valuation of $M$ and with $2^K>B+1$. We will prescribe $n,m$ modulo each $\ell^K$ in increasing prime order, asking for equal eventual value residues modulo $\ell^K$. At all primes the two exponent residues must not both be zero modulo that prime. Put $z=3+4i$, $w=z/5$.

* At two prescribe $1,0$. The numbers $5,w,w^{-1}$ are one modulo two in the Gaussian ring localized away from five, and their powers modulo $2^K$ depend only on the exponent modulo $2^K$ by repeated squaring. The values agree since $u_1=u_0=1$.
* At five prescribe $1,1$. Section 6 gives equal residues on the tail.
* At every other prime $\ell$ the orders of $5,w,w^{-1}$ modulo $\ell$ divide $L=\operatorname{lcm}(\ell-1,\ell+1)$. Indeed the Gaussian ring modulo an odd prime is either the split product of two fields or a quadratic field, and in the latter case $w$ has norm one. The prime factors of $L$ are strictly smaller than $\ell$. Modulo $\ell^r$ the orders divide $L\ell^{r-1}$ by the binomial theorem. Thus earlier choices and the local exponent modulo $\ell^{r-1}$ already determine all three powers at precision $r$.
* At $\ell=3,7,13,17$ we may prescribe $1,0$ just as at two. In each case all prime factors of $L$ are among the earlier primes with prescription $1,0$. Therefore the original exponents are $1,0$ modulo $L\ell^{K-1}$, and the same exact equality $u_1=u_0$ applies.
* At any remaining $\ell$, write $a=5^n,b=5^m$ and $A=a(w^n+w^{-n}-2), B'=b(w^m+w^{-m}-2)$ modulo $\ell$. These are scalar elements. At least one of $A,B'$ is nonzero. Otherwise the reduced Gaussian ring and $w^n+w^{-n}-2=(w^n-1)^2/w^n$ imply $w^n=w^m=1$. The order of $w$ must divide both exponents, contradicting the earlier no-common-prime condition unless $w=1$. But the norm of $z-5$ is 20. Solve $Ax-B'y=b-a$ in the local exponent digits, choosing any solution other than $(0,0)$. There are $\ell$ solutions. At the next digit adding $s\ell^r$ to the first exponent changes its value by $s\ell^r A\bmod\ell^{r+1}$ because the powers are already fixed. The same holds for the second using $B'$. Lift successively using a nonzero coefficient.

The Chinese remainder theorem now gives two progressions with the required equal value residues and opposite parity. To see that each contains infinitely many accepted times, write the progression as $r+d j$ with $r>0$. At each convergent denominator $Q$ of $d\alpha$ the first $Q$ multiples of $d\alpha$ are within $1/Q$ of a permuted $Q$-grid. Thus some $j<Q$ gives $\|(r+dj)\alpha\|\le 2/Q$. These times are unbounded by irrationality. Since $r+dj=O(Q)$, they eventually satisfy the exact acceptance inequality.

As a finite check, the script builds both progressions through the first 15 primes, with $K=7$. Their values agree modulo a 125-digit product of prime powers, and the time difference is one modulo $2\cdot3\cdot7\cdot13\cdot17$. The argument for infinitely many retained members of each progression is separate from this calculation.

This disproves recovery by any function of one observed value modulo a fixed modulus, even when one can choose that modulus freely. It does **not** preclude a definition using neighboring positions, much less a reduction between the two complete theories.

## 9. A first-order test for large continued-fraction digits

Here is a version of [Astra's proposed run test](astra-sparse.txt) that uses a substantial gap between two digit thresholds and recovers the *exact* power of five dividing a denominator. The argument below does not depend on the sharper cutoffs conjectured or proposed in that reading.

Allow any irrational rotation angle $\theta$ in turns. Retain the positive times satisfying
$$
 \|n\theta\|\le R(n),\qquad R(s)=\pi^{-1}\arcsin(1/(2\sqrt s)).
$$
The window decreases, is convex for $s\ge1$ by differentiation, and $R(s)\sim1/(2\pi\sqrt s)$, with $|R'(s)|=O(s^{-3/2})$. For $k\ge1$ consider a run of $L\ge21$ consecutive retained times in which every adjacent pair has equal residues modulo $5^k$ and unequal residues modulo $5^{k+1}$. Equivalently, every gap has five-adic valuation exactly $k$. For each fixed $k,L$, infinitely many such runs is one first-order sentence on the time-colored order. Relativize to successors and quantify runs beyond every starting position. By (1) it is a sentence on the actual value-colored order for the original $\alpha$.

Write $q=q_j$, $b=q_{j-1}$, $Q=q_{j+1}$ for successive convergent denominators, $e=\|q\theta\|$, $f=\|b\theta\|$, $A=a_{j+1}$. We use $qf+be=1$, $f=Ae+\|Q\theta\|$, and the best approximation property.

**Upper implication.** In an arbitrarily late run let $n$ be a middle time, with at least $\lfloor(L-1)/2\rfloor$ gaps on either side. Choose $j$ minimally with $e\le R(n)<f$. Then $q<1/R(n)$. Write $R=R(n)$. At distances $O(1/R)$ the window varies by $o(R)$. Any time interval of length less than $q$ near $n$ contains at most three hits. Their phases lie in an interval of length $2R+o(R)$ but have pairwise separations at least $f>R$. Hence the run extends for at least $q$ time units on either side.

Whenever $d=O(1/R)$ and $\|d\theta\|\le R$, at least one of $n-d,n+d$ is a hit. For the two possible moves the intervals of allowed starting phases cover $[-R,R]$. Their overlap follows from $R(n-d)+R(n+d)\ge2R$ by convexity. If the forward window is too small to reach the outer endpoint on its side, the backward one covers the entire original interval by the same inequality. Apply this at $d=q$. The neighboring hit is inside the run, so $5^k\mid q$.

Take the first gap $h\le q$ on that side. Orient errors so $q\theta-p_j$ has signed size $+e$, and let $D$ be the corresponding signed error of the forward difference $h$ of the two times. Then $|D|\le2R+o(R)$. The number $he-qD$ is integral and divisible by $5^k$ because both $h$ and $q$ are multiples of $5^k$. Its absolute value is at most $3+o(1)<5$. Hence it vanishes. Coprimality of $p_j,q$ implies $q\mid h$, so $h=q$ and the exact valuation of $q$ is $k$.

Suppose along a subsequence these $A$ are bounded by $A_0$. Then $Q\le(A_0+1)q$ and $e>R/(A_0+1)$. Since $Q$ is coprime to $q$, applying the neighboring-hit argument at $Q$ shows one side must have duration strictly less than $Q$. On this side the phases are separated by at least $e$ and lie in a window of width $2R+o(R)$. Thus the number of gaps on that side is at most $2(A_0+1)+o(1)$. In particular **digits at most two cannot account for arbitrarily late runs of length 21**.

**A sufficient large digit.** Suppose $A=100$ and the valuation of $q$ is $k$. Set $N$ by $R(N)=f/4$. Here $f$ is comparable to $1/q$, $N$ to $q^2$, and $e<f/100$. Among the next $Q+q$ integers starting at $\lceil N\rceil$ some $n$ has $\|n\theta\|\le e$. Indeed in any block of $Q+q$ indices one can step from each index either by $+q$ or by $-Q$ within the block, moving on the circle in the same direction by a distance at most $e$. Hence the maximum circular gap is at most $e$. Now $n,n+q,\ldots,n+20q$ all hit since their errors are at most $21e$ and the window is $f/4+o(f)$ throughout. No intermediate time hits since any positive displacement below $q$ has error at least $f$. Therefore for digits restricted to $\{1,2,100\}$ we have the exact equivalence
$$
 \text{infinitely many such runs of length }21
 \ \Longleftrightarrow\
 \exists^\infty j\,[\,v_5(q_j)=k,\ a_{j+1}=100\,].                 \tag{2}
$$

There is also a qualitative statement for **unrestricted digits**. For fixed $k$, arbitrarily long runs occurring infinitely often are equivalent to unbounded next digits among denominators of valuation $k$. Necessity was proved above. For sufficiency take $A\to\infty$ on those denominators. Then $qe\to0$, $qf\to1$. Put $N_0=q^2/\pi^2$. For any real $t$, either $\|t\|\le0.45$ or $\|3t/2\|\le0.325$ by considering its fractional part and the parity of its integer part. Apply this to $t=N_0 e$. In $q$ consecutive indices starting at $N_0$ or $3N_0/2$ rounded up, the rational phase traverses the full $q$-grid and the error in the drift measured in grid units is $O(qe)=o(1)$. Thus some initial phase has scaled absolute error at most $0.45+o(1)$ or $0.325+o(1)$ respectively. The scaled radii tend to $1/2$ and $1/\sqrt6$. Any fixed number of $q$-steps remain inside with room to spare, and intermediate steps are excluded by $qf\to1$. This gives the runs. Each fixed run length gives a sentence. The assertion over *all* lengths is a family of tests, not asserted to be one sentence.

## 10. A bounded-digit example at the two-jump ceiling

This is a construction with a chosen computable angle, **not** a degree claim for the algebraic phase in Section 1. It sharpens the general obstruction in the Astra reading to a single tower of time moduli.

Construct a computable irrational $\theta=[0;a_1,a_2,\ldots]$ using the digits $1,2,100$. Enumerate the sets $W_i$ in parallel without repetitions within a set. Each new element of $W_i$ triggers one marker. Before placing digit 100, steer the current denominator pair $(q_j,q_{j-1})$ to $(5^{i+1},1)$ modulo $5^{i+2}$ using only digits 1 and 2. Thus the valuation at the marker is exactly $i+1$, and markers for other sets have different valuations.

For the steering step let $D_a$ have rows $(a,1),(1,0)$. On the finite module modulo $5^r$, inverses of $D_1,D_2$ are positive powers. The products $D_2D_1^{-1}$ and $D_1^{-1}D_2$ implement the upper and lower elementary shears by one. Their powers allow any shear. At least one coordinate of every denominator pair is a unit. If necessary add the second coordinate to a nonunit first coordinate. With unit first coordinate, adjust the second to one, then adjust the first to its target. The procedure is finite and effective. No digit other than 100 can trigger the large-digit side of (2).

To guarantee the window test is computable, enumerate the computable boundary angles $\theta$ in $[0,1]$ satisfying $\|n\theta\|=R(n)$ for a positive integer $n$. At every stage, before processing its finite list of events, extend the current prefix using digits 1 and 2 to avoid the next boundary value. Two disjoint closed subcylinders can be chosen, for example by appending $(1,1)$ or $(2,2)$. Their possible tails are separated by a positive distance. By successive rational approximations we can reject at least one cylinder as a location for this boundary value and use that cylinder. This also guarantees indefinitely increasing prefix lengths even if no events occur. The resulting irrational has a decidable hit set by strict comparison.

Take the ordinary additive structure expanded by the single list
$$
 V_\theta=\{5^n+n:n\ge1,\ \|n\theta\|\le R(n)\}.
$$
The list is infinite by convergents. Its gaps in time tend effectively to infinity. For a requested bound $B$, compute a positive lower bound for $\min_{1\le h\le B}\|h\theta\|$ and wait until twice the radius is smaller. Therefore value ratios tend effectively to infinity. Section 5 gives the two-jump upper bound and ordinary solvers for every fixed query. On the tail, value residues modulo $5^k$ equal the corresponding time residues. By (2) the sentence for recurrent runs of length 21 with valuation $i+1$ holds exactly when $W_i$ is infinite. This proves the matching $0''$ lower bound and hence the same degree for the compiler.

The finite marker test in [the script](check_classification.py) uses 19 successive digits equal to one, then the marker 100 and 40 ones. For every irrational in that final continued-fraction cylinder it certifies 21 successive retained times starting at 15,750,373 with step 6,765, excluding all 135,280 intervening indices by rational inequalities. It tests the local effect of a marker. It does not simulate the infinite coding.

This shows why bounded partial quotients alone cannot force an easier degree. The selected list is computably filtered. No claim is made that it is the entire range of a linear recurrence, that a rotation with algebraic phases has this coding property, or that recurrence of every finite digit pattern implies decidability for the original example. The signed integer example and the coded angle serve different purposes.


## 11. What follows for curves with clustered hits?

Fable's fixed-range cluster prediction has a short proof. Suppose the rotation is dense on its compact phase group $G$ and the phases of all late hits approach a closed nowhere dense zero set $Z\subset G$. For every fixed $D\ge1$ there is a uniform finite bound on the number of hits in a chain with consecutive time gaps at most $D$. Indeed the union of the $D$ inverse translates of $Z$ by steps $0,\ldots,D-1$ is a proper closed set. Take an open patch with closure disjoint from it. Its return times have bounded gaps by compactness and minimality. At each sufficiently late such return the next $D$ consecutive times all miss, since their phases stay a fixed positive distance from $Z$. Such a run breaks every chain. For the algebraic arc example in [Curves.md](Curves.md) the zero set is nowhere dense, as required.

This proves only a bound for **fixed** $D$. It does not control cancellations inside clusters when the interaction range grows with the inputs. In particular it does not license a Baker estimate for a moving point on a higher-dimensional curve. There is a separate reason for the two-jump ceiling in that particular example. All the roots in the expansion of $4225^n-nv_n^2$ have modulus 4225, since those of $v_n$ have modulus 65. Hence [Fixed Query v8, Theorem 1.2](../frontier/decision/v8/fixed-query-v8.tex) applies even after nonnegative clipping, subject to that general written result. The same applies to the simple one-angle example, which also has the direct sparse proof here. This does not classify the exact degree in either case.
