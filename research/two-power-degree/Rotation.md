# Recovering a rotating state from a single clipped range

**Research draft, 16 December 2026.** Willy Nilsson directs this project. Claude Fable suggested testing the complex pair and separating the compiler question from the geometric one. Codex gives the five-value recovery below and a version with variable choice of a fixed stride. The computational reduction uses the [two-table construction by GPT-6.3 Astra](astra-gaussian.txt), independently of the rank-one real logarithm certificate. A [later finite-color argument](Recovery.md) gives a separate route to the state, even in a pool of exponential ranges. The [Astra reading](astra-rotation.txt) concerns the early recovery sections and the earlier two-table argument. The results here are written proofs for scrutiny, with finite diagnostics. They have not been formalized in Lean or independently reviewed by a human.

## 1. The specific example

Let $z=2+i$, $A_n+iB_n=z^n$, $R=|z|=\sqrt5$, and
$$
 u_n=n(z^n+\bar z^n)=2n A_n,\qquad P=\{u_n:n\ge0,\ u_n\ge0\}.
$$
Clipping to zero gives the same predicate. No index, position in the enumeration, or sign of a discarded term is supplied.

**Proposed theorem.** Over addition, order and numerals, $P$ and the signed four-coordinate state
$$
 S=\{(A_n,B_n,nA_n,nB_n): n\ge0\}
$$
are interdefinable. The recovery uses just five positive observed values, fixed linear equations and finitely many fixed shifts. Thus the proposed degree of first-order truth is exactly $0''$ by Section 5. This is a separate argument from the one for the repeated real quadratic. In particular no extension of the real offset compiler to a rotating phase is assumed.

**Recognition rule.** Beyond a fixed cutoff, require five members $y_0,\ldots,y_4$ of $P$ with
$$
 0<y_0<y_1<y_2<y_3<y_4<40 y_0,\qquad
 25y_0-40y_1+26y_2-8y_3+y_4=0.                          \tag{1}
$$
Then the five values come from consecutive original indices in that order. This does not claim that they are successive members of the *sorted* clipped set. Conversely such recognized blocks occur with bounded gaps in the original indices.

### Why observed sizes suffice

We use [Evertse, On sums of S-units and linear recurrences, Theorem 2](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5), in the normalization discussed in [the fixed-query note, Section 3](../frontier/decision/v8/fixed-query-v8.tex). In this imaginary quadratic there is just one archimedean place with standard modulus. The ratio $z/\bar z=(3+4i)/5$ is not a root of unity since it is not an algebraic integer. In particular the sum of the two powers never vanishes. Both are units outside the places over five. For every fixed $\epsilon>0$ the theorem gives
$$
 |z^n+\bar z^n|\gg_\epsilon R^{(1-\epsilon)n}.
$$
This use permits an ineffective cutoff. The general mechanism can also be obtained from the Subspace Theorem as explained in Section 3 below.

Suppose (1) has counterexamples with $y_0$ arbitrarily large, and choose representing indices $n_j$ for each. Let $N=\max n_j$, $m=\min n_j$. Since every term is within a factor 40 of every other, the lower estimate at $N$ and the upper bound $2mR^m$ at $m$ imply $m/N\to1$. The indices are distinct.

Write $c=(25,-40,26,-8,1)$. The Gaussian integer $Y=\sum_j c_j n_j z^{n_j}$ is purely imaginary by (1). It is divisible by $z^m$ and, by conjugation, also by $\bar z^m$. The two Gaussian primes are not associates, so $5^m\mid Y$. But $|Y|\le100 N R^N<5^m$ eventually. Thus
$$
 \sum_j c_j n_j z^{n_j}=0.                                      \tag{2}
$$

### The finite obstruction to a false ordering

On taking a subsequence each $N-n_j$ is fixed or tends to infinity. Divide (2) by $N z^N$ and pass to the limit. The bounded gaps supply a nonempty sublist with a relation $\sum c_j z^{h_j}=0$ at distinct nonnegative exponents, after translating the smallest exponent to zero.

Here is an exhaustive proof of uniqueness of that sublist and ordering. Starting with carry $u+iv=0$, process exponents from zero upwards. At one place choose an unused coefficient $c$, or zero for a gap (the first coefficient must be nonzero). The next carry is $(u+c+iv)/(2+i)$, so both $2(u+c)+v$ and $2v-(u+c)$ must be divisible by 5. A zero carry after using any terms gives a vanishing sublist. If necessary continue after that to consider extensions. The complete transition tree is below. Coefficients already consumed on a path cannot be reused.

| History of coefficients | Carry | All possible next coefficients |
|---|---|---|
| empty | $(0,0)$ | $25,-40$ |
| $-40$ | $(-16,8)$ | $-8$ |
| $-40,-8$ | $(-8,8)$ | none |
| $25$ | $(10,-5)$ | $0,-40$ |
| $25,0$ | $(3,-4)$ | none |
| $25,-40$ | $(-13,4)$ | $1,26$ |
| $25,-40,1$ | $(-4,4)$ | $-8$ |
| $25,-40,1,-8$ | $(-4,4)$ | none |
| $25,-40,26$ | $(6,-1)$ | $-8$ |
| $25,-40,26,-8$ | $(-1,0)$ | $1$ |
| $25,-40,26,-8,1$ | $(0,0)$ | stop |

A nonzero carry cannot be killed by appending only zeros. Hence the only relation uses the full consecutive list. In particular every index is in the bounded-gap group and $n_j=n_0+j$ on the subsequence, contradicting the counterexample. This proves eventual soundness. A direct finite check of the table uses only integer arithmetic.

### Recovering the state

The annihilator $(X^2-4X+5)^2$ gives the equality in (1). If the phase at $n$ is near $-2\arg z$, the limits of $u_{n+j}/(2nR^n)$ for $j=0,\ldots,4$ are close to
$$
 (3/5,2,5,10,15).
$$
All the inequalities in (1) have room to spare. Irrational rotation of the circle visits that open patch with bounded gaps (finitely many inverse translates cover the circle). Thus the recognized starts include a syndetic tail subset.

More explicitly, $u_{n+j}/2=\operatorname{Re}(z^j((nA_n+i nB_n)+j(A_n+iB_n)))$. For the first four values the matrix on $(A_n,B_n,nA_n,nB_n)$ is
$$
 \begin{pmatrix}
 0&0&1&0\\
 2&-1&2&-1\\
 6&-8&3&-4\\
 6&-33&2&-11
 \end{pmatrix}.                                               \tag{3}
$$
Its determinant is 20. Clear the fixed denominators of the inverse. Signed values can be represented by fixed sign cases over the naturals. Moving a tuple one step sends $(X,Y)=(z^n,nz^n)$ to $(zX,z(Y+X))$, a fixed integer-linear map on real and imaginary parts. Take the union of the recovered states and their first $G$ forward shifts for a bound $G$ on gaps. Only finitely many initial tuples may be missing, and can be included by numerals. Conversely $P$ is the nonnegative range of twice the third coordinate. All constants here depend on one fixed recurrence. This proof gives existence of definitions, not an algorithm to print the least valid cutoff.

## 2. A stride lemma for any nondegenerate quadratic pair

This section replaces the particular division tree in Section 1. Let $z$ be a nonreal quadratic algebraic integer with $z/\bar z$ not a root of unity. Its modulus $R$ exceeds one, by the integral norm and the root-of-unity criterion. The two numbers $z,\bar z$ are multiplicatively independent: take absolute values of a relation and then use the quotient condition. For a fixed integer stride $h$ write $Z=z^h$, $\bar Z=\bar z^h$ and let $c_j(h)$ be the coefficients in ascending order of
$$
 (X-Z)^2(X-\bar Z)^2.
$$

**Claim.** For every sufficiently large $h$, if any nonempty sublist satisfies $\sum c_j(h) z^{m_j}=0$ at distinct nonnegative exponents, the sublist is the whole list and $m_j=m_0+jh$.

Suppose there were exceptional strides tending to infinity. Pass to a subsequence with a fixed set of indices. Expand into monomials with fixed nonzero integer multipliers and divide into minimal vanishing sums, passing to a fixed partition. In each part all ratios of monomials are fixed along a further subsequence. This is the [finite-rank unit equation theorem of Evertse, Schlickewei and Schmidt](https://arxiv.org/abs/math/0409604), applied after division by one term. Its nondegeneracy condition holds by minimality. Two monomials in the same part therefore have identical exponents of $\bar Z$ as formal powers in the expansion, since different such exponents contribute different unbounded multiples of $h$ in the $\bar z$ coordinate. The arbitrary $m_j$ affect only the $z$ coordinate. Hence terms of each $\bar Z$-degree sum to zero separately.

Set $v_j=z^{m_j-jh}$ for present indices, zero for absent ones. The three resulting equations are exactly
$$
 v_0-2v_1+v_2=v_1-2v_2+v_3=v_2-2v_3+v_4=0 ,
$$
as follows by expanding the two squares. Thus the five numbers form an arithmetic progression in the field. A nonconstant such progression can have at most one zero. An interior zero would put two nonzero powers opposite each other, impossible by absolute values. Thus at least four consecutive entries would be nonzero and distinct. In an equation $z^a+z^b=2z^c$ with distinct integer exponents, the strict minimum exponent must be $c$. If it were $a$ or $b$, division by the smallest power and reduction modulo a prime dividing the nonunit $z$ would give $1=0$. Two overlapping triples of four consecutive powers cannot both have strict minima in the middle. This excludes every nonconstant progression. The nonempty constant case gives the claim.

### Applying the lemma to a single range

Write an integer sequence of minimal order four with these double roots as
$$
 u_n=(a n+b)z^n+(\bar a n+\bar b)\bar z^n,\qquad
 a,b\in\mathbb Q(z),\quad a\ne0 .
$$
Clear fixed denominators. Choose a sufficiently large $h$ from the claim with $h\arg z$ close enough to zero modulo $2\pi$ that all five projections on an open patch are positive, strictly increasing and mutually comparable by a fixed constant. This is possible by density of irrational rotation, taking $h$ large enough for $R^h$ to dominate the fixed variation. Along visits of the phase of $a z^n$ to a smaller such patch, the harmless $b/n$ term preserves all strict inequalities. The starts have bounded gaps.

As in Section 1, check those inequalities and the five-term relation for the selected stride. The individual terms satisfy the same exponential growth estimate, since the nonzero polynomial factors contribute only $O(\log n)$ to the logarithm of the product of local absolute values. Exact zeros can occur only finitely often. Indeed at a finite place where $z/\bar z$ has nonzero valuation, the valuation of its $n$th power grows in absolute value linearly, whereas the fixed linear polynomial factors have valuations $O(\log n)$ by the integral norm. Such a place exists because otherwise $z/\bar z$ would be a unit of absolute value one in an imaginary quadratic field and hence a root of unity.

The representing indices therefore satisfy $m/N\to1$ as before. Let $Y=\sum c_j(h)(a n_j+b)z^{n_j}$. If nonzero, after fixed clearing of denominators, $L=Y/z^m$ is integral and $L=-(\bar z/z)^m\bar L$. Choose the prime with positive valuation on $\bar z/z$. The norm of $L$ is then at least $2^m$. But $|L|^2\ll N^2 R^{2(N-m)}=\exp(o(N))$. This is impossible. The same highest-cluster argument as in Section 1 (divide by $aNz^N$) and the stride lemma force the correct order.

For completeness, write $T=Z+\bar Z$ and $D_h=Z\bar Z$. The coefficient list is $(D_h^2,-2TD_h,T^2+2D_h,-2T,1)$, with $T\ne0$ by non-torsion. None vanish.

The four consecutive stride values determine all four state coordinates rationally. For instance use the two integral basis coordinates of each of $z^n$ and $nz^n$. The readings are rational linear combinations of those coordinates. Invertibility follows from independence of $Z^j,jZ^j,\bar Z^j,j\bar Z^j$ for $j=0,1,2,3$ (the confluent Vandermonde determinant is nonzero) and $a h\ne0$. Cover the remaining indices by the bounded shifts as before. This avoids the earlier general Jordan-state recovery proposal for this family.

## 3. Separating different summands without presupposing index access

Here is a useful height argument for the remaining mixed case. It also checks the applicability of the ordinary fixed-query upper theorem to the complex examples.

Take a finite list of nonzero algebraic integers $X_i$ varying on a sequence of instances of size $N\to\infty$ in a fixed number field. Use [the number-field Subspace Theorem, equation (1.1) in Evertse–Ferretti](https://arxiv.org/pdf/1008.2340#page=2). Suppose the conjugate sizes are at most $\exp(O(N))$ and
$$
 \prod_{v\in S}|X_i|_v=\exp(o(N))
$$
for a fixed finite set $S$ containing the infinite places. This holds for fixed algebraic-integer coefficients times powers of fixed bases that are units outside $S$, with additional fixed polynomial factors at indices at most $N$. After taking a subsequence the vectors of normalized logarithms $(N^{-1}\log|X_i|_v)_{v\in S}$ converge by the product formula and the size bounds.

**Separation assertion.** On a further subsequence, any fixed linear relation among the displayed coordinates splits as a relation within each class of identical limiting vectors.

Take a subspace of smallest dimension over the field containing infinitely many instance vectors. Restrict to those instances and take a basis of coordinate projections on this subspace. Express every other coordinate as a fixed linear form in this basis. If the coefficient on a basis coordinate is nonzero, replace just that basis coordinate by the new form at one place, using the original coordinate forms at all other places. If the new coordinate were exponentially smaller there, the product over $S$ of the form magnitudes would be exponentially small. Outside $S$ the coordinates are integral, so the product of vector norms over $S$ is at least the projective height. Since the latter is at most exponential, the resulting normalized inequality satisfies the Subspace Theorem with a fixed positive exponent. This contradicts minimality. If projective heights stay bounded, finiteness of projective points of bounded height over the fixed field puts infinitely many instances on a single line. In dimension one the ratio is constant. Thus the new coordinate has limiting logarithms at least those of each basis coordinate it uses. Their sums over $S$ all equal zero in the limit, forcing equality. A relation holding on infinitely many of the selected instances holds on the chosen subspace, again by minimality. Expanding in the basis now gives the assertion.

For clarity, the same proof checks the exponential noncancellation used for upper bounds. Take any surviving list after deleting zero subsums, with rational total $Y\ne0$, and choose an archimedean place where one term has size $\exp(cN)$ for some fixed $c>0$. This is possible for a term at the largest surviving index $N$ since its nontorsion algebraic integer base has a conjugate outside the unit disk. Assume by contradiction that $\log |Y|=o(N)$ on an infinite sequence, working after fixed clearing of denominators. In the coordinate basis argument the group of the chosen term makes a nonzero contribution to the linear form $Y$, since that group cannot sum to zero. Replace a basis coordinate in the group that has nonzero coefficient in $Y$ by that form at the chosen place. The same product estimate contradicts minimality. In dimension one it follows directly by proportionality. Rationality makes the ordinary size of $Y$ valid at the chosen embedding. For a single nonreal quadratic pair of common modulus $R$, the identical proof excludes even $|Y|\le R^{(1-\epsilon)N}$ for each fixed $\epsilon>0$. There is just one complex place. In this last argument the nonempty list at $N$ has no vanishing sublist, as required. Fixed denominators and polynomial factors change logarithms by $o(N)$.

## 4. A repeated integer root together with a faster complex pair

Consider the other mixed order-four case,
$$
 u_n=(a n+b)\lambda^n + c z^n+\bar c\bar z^n ,
 \quad a\ne0,\ c\ne0,\quad \lambda\in\mathbb Z\setminus\{0\},\quad
 R=|z|>|\lambda| ,
$$
where $z$ is as in Section 2, $a,b$ rational and $c\in\mathbb Q(z)$. Assume the terms are integers. The leading complex part has size $R^{n-o(n)}$ by Section 3, since its possible exact zeros are finite by non-torsion. More formally its logarithm divided by $n$ tends to $\log R$ in absolute-size notation. It dominates the real summand. As above choose a sufficiently large **even** stride $h$ with $Z=z^h$ having phase near zero. True blocks of four or five terms with this stride satisfy strict increase and a fixed comparability bound on an open set of phases. Their starts have bounded gaps. Every competing large tuple satisfying those bounds has all representing indices $n_i=(1+o(1))N$ along any sequence of counterexamples tending to infinity.

### 4.1. When $|\lambda|\ge2$

Use the five-term relation given by the coefficients of
$$
 (X-A)^2(X-Z)(X-\bar Z),\qquad A=|\lambda|^h .
$$
Each true block satisfies it. With $T,D_h$ as in Section 2 the coefficient list is $(A^2D_h,-A^2T-2AD_h,A^2+2AT+D_h,-2A-T,1)$. Choose the phase patch with $T>0$, so no coefficient vanishes. In any putative infinite family of spurious blocks the $z$-parts alone satisfy the corresponding equation along a subsequence. Indeed apply Section 3 to the expanded summands with this fixed stride. The real part has smaller normalized archimedean logarithm. The two conjugates have different limiting valuations at a finite place.

We now show that, for every sufficiently large even stride, the $z$-only equation already forces the full progression of indices. If this fails on unbounded strides, expand the coefficients and partition into minimal vanishing sums as in Section 2. Normalize by $Z^4$ and put
$$
 v_j=z^{n_j-jh},\qquad w=A/Z,\quad s=\bar Z/Z .
$$
The normalized equation is the coefficient pairing of $(X-w)^2(X-1)(X-s)$ with the five values $v_j$. A term with monomial $w^i s^j$ contains the **rational** base $(|\lambda|^i D^j)^h$, where $D=z\bar z=R^2$, times a power of $z$. Here $0\le i\le2$, $0\le j\le1$. The six rational bases are distinct because $D>|\lambda|^2$. No ratio of terms from two such groups can remain fixed on a subsequence. Comparing two members of that subsequence would make a nonzero power of $z$ rational, or force distinct positive rational bases to agree. Thus the finite-rank unit theorem requires cancellation separately in every group. The coefficient of $w^i s^j$ in the pairing is a nonzero fixed multiple of
$$
 v_{4-i-j}-v_{3-i-j}.
$$
Therefore all $v_i$ coincide, as required.

The four consecutive stride values again recover the synchronized state by the distinct simple pair and the double real factor. In particular we recover $(\lambda^n,n\lambda^n)$, take simultaneous absolute values, and get the predicate for $n|\lambda|^n$. Finite shifts restore any missing tail and initial exceptions. The lower bound follows from the integer-base theorem. The general upper bound applies by Section 3 and the block argument.

### 4.2. When $\lambda=\pm1$

Use four positions and the coefficients of $F(X)=(X-1)(X-Z)(X-\bar Z)$. Instead of requiring zero, allow the two fixed constants
$$
 \pm a h(1-Z)(1-\bar Z)
$$
in the equation. Clear denominators. The coefficient list $(-D_h,D_h+T,-1-T,1)$ has no zero on the same patch. A true block with this even stride gives one of these constants, as applying the first difference to the ordinary linear term gives $a h\lambda^n$. Section 3 separates the $z$-terms again, treating the constant as an additional scalar coordinate. For unbounded exceptional strides the unit argument groups by the two different rational bases $1,D$. Put $B_j=z^{n_j}$. The resulting identities are
$$
 B_2-B_1=Z(B_1-B_0),\qquad B_3-B_2=Z(B_2-B_1).
$$
All $B_j$ are distinct. Their successive difference magnitudes grow by $R^h$. For two distinct powers the absolute difference is between $(1-R^{-1})$ and $2$ times the larger magnitude. Hence $|B_2|$ dominates both $|B_0|$ and $|B_1|$ as $h\to\infty$, and $|B_3|$ similarly dominates $|B_2|$. The second identity gives $B_3/(ZB_2)\to1$. Since this ratio is a power of $z$, it is eventually exactly one. Back substitution gives $B_2=Z B_1$ and $B_1=Z B_0$. This excludes the exceptional strides.

Four values again determine the state since the sampled ordinary part is an affine function with nonzero slope. The signed slope distinguishes the two signs by comparing with the fixed signed values $a h,-a h$. Thus the intercept recovers $n$ itself by a fixed rational affine formula. With $n$ coupled to $z^n$ the finite-table argument in Section 5 gives full arithmetic.

## 5. From a rotating state to computation

Here is the reduction, spelling out the changes to [Astra's original construction](astra-gaussian.txt) needed for small moduli and non-Gaussian coordinates. See also the [critical reading, A5–A6](astra-rotation.txt).

### A gauge and a finite code

Use the integral basis of the imaginary quadratic field as real coordinates. For rational $0<l<1$ so close to one that $l^2 R>1$, choose a maximum $M$ of absolute rational linear forms with
$$
 l|w|\le M(w)\le |w|.
$$
Indeed, slightly contract the supporting linear forms of the Euclidean unit circle and approximate them by rational forms in this basis. Strict inequalities on neighborhoods and compactness give a finite family. This is a fixed additive definition after denominator clearing. Put $M_n=M(z^n)$. It is strictly increasing, so the states are ordered by their true positions. Also $\operatorname{Re}(z^n)$ is a rational linear reading (half the trace) and never zero. Write $\alpha=\arg z/\pi$, an irrational computable real.

Given a target interval of positions $[u,u+L)$ and a later finite source interval, recognize a source $s$ when
$$
 M_u<|\operatorname{Re}(z^s)|<M_{u+L}.
$$
Require each such reading to be strictly between two consecutive target thresholds $M_{u+i},M_{u+i+1}$, giving address $u+i$ and the sign as its bit. The endpoint $u+L$ is available as a successor. Every specified finite nonempty word of addresses and signs occurs within every sufficiently long interval. Here are details of the avoidance needed for that assertion.

Choose $1<C_1<C_2<lR$. With initial phase $x$ modulo 2 and relative offset $t$, demand the desired sign and
$$
 C_1R^{i-t}<|\cos\pi(x+t\alpha)|<C_2R^{i-t}
$$
at a selected source. At other offsets in the source interval demand absolute cosine greater than $R^{L-t}$. These strict inequalities suffice independently of the precise gauge values. Work in a small lifted interval $J$ of phases where previous choices hold. Start the remaining offsets at $s$ so large that $\sum_{j\ge s}4 R^{L-j}<|J|/8$. Initially the gap after the targets is free.

For a large reduced approximation $|\alpha-p/q|<1/q^2$, the centers $z_t=1/2-t\alpha\bmod 1$, $0\le t<q$, are within $1/q$ of a permuted regular grid. Their counting error on any interval is bounded. Pick $\sqrt q<t<q$ with center in the middle half of $J$, avoiding the closed intervals of radii $2R^{L-j}$ around centers for $s\le j\le\sqrt q$. These forbidden intervals have total length less than $|J|/8$ and counting error $O(\sqrt q)$. This leaves a choice for large $q$. For $\sqrt q<j<t$ we have $\|(t-j)\alpha\|\ge1/q-|t-j|/q^2\ge q^{-2}$, far larger than the needed radii. The same applies to the next fixed number $D$ of positions after $t$. Choose a subinterval $J'$ on the desired side of the selected zero, of length at least $c R^{i-t}$ and within $O(R^{i-t})$ of the zero. This uses the nonzero derivative there, with $c>0$ independent of $i,t$. Earlier forbidden centers up to $\sqrt q$ also retain their margin because $i\le L-1$ and one can choose $C_2<\min(lR,2)$. The inequality $|\sin\pi y|\ge2\|y\|$ proves all required avoidances. Choose $D$ in advance so $\sum_{j>t+D}4R^{L-j}< c R^{-t}/8$. This restarts the construction with $J'$ and $s=t+D+1$. Stop at the last chosen source. The resulting open phase interval is visited with bounded gaps by the actual rotation. All offsets are fixed once the word is fixed.

Code the $j$th binary relation at $(i,i')$ by consecutive recognized sources of signs $+,-,\ldots,-,+$ with $j\ge1$ minus signs and endpoints addressed to $i,i'$. Concatenation creates adjacent pluses at joins, so no extra entries appear. One plus suffices for an empty list. Hence arbitrary fixed finite lists of relations on a finite order are realized, with each particular table recurring in every sufficiently long interval. Only endpoints and positions are quantified. There is no set quantifier.

When the **numerical** index is recovered as in Section 4.2, this already gives full arithmetic. One column of a relation codes an arbitrary finite subset, translating its position addresses to offsets by addition of the first numerical index. All codes give finite sets by restriction to the target. For $x>0$, demand a set with endpoints $0,y$ and successive differences $x$ to define $x\mid y$. The least positive common multiple of $x,x+1$ gives $x^2+x$. Include zero separately, then use the square of a sum to obtain multiplication. The reverse interpretation holds since the original sequence is computable and membership in its range is arithmetical.

### With a weighted coordinate only

For the repeated pair of Section 2 one reads $V_n=M(nz^n)=nM_n$ from the weighted coordinates. Fix a rational $l^{-1}<b<lR$. Match $t$ to $u$ if $b^{-1} V_t<M_u<bV_t$. A frame $[a,a+k]$ has a unique match for every position in it, matching the first position to the last and preserving successor. Thus the match is $t\mapsto t+k$ throughout. This is expressed in the order of states. For all sufficiently large $k$, $a=\lceil R^k\rceil$ works since $t/R^k\to1$ uniformly there, the intended ratio lies between $l(1-o(1))$ and $l^{-1}(1+o(1))$, and neighboring ratios are bounded above by $(lR)^{-1}(1+o(1))$ or below by $lR(1-o(1))$, respectively. In any frame $a\asymp R^k$, so unbounded starts and unbounded widths are equivalent.

Mark a position if the real part changes sign at its match. With $\delta=k\alpha\bmod 2$ represented in $[-1,1]$, the marks occur when $t\alpha\bmod 1$ is in an interval of length $|\delta|$ adjacent to $1/2$. Put $\mu_j=\min_{1\le d\le j}\|d\alpha\|>0$. Choose a rational $\eta_j$ with $0<2\eta_j<\min(1/2,\mu_j)$. Arbitrarily large $k$ have $\eta_j<\delta<2\eta_j$. In these frames no two marks are within $j$ steps and every $L_j$ consecutive positions contain two marks, for a computable strictly increasing sequence $L_j$. Indeed, use two successive finite orbit segments covering the circle by translates of a smaller fixed open interval inside the mark interval. Search using strict margins, then enlarge lengths as needed. Conversely two marks within $p$ steps force $|\delta|\ge\mu_p$, so some uniform length $P(p)$ guarantees two marks in every subinterval of that length in every such frame. Use both possible sides of $1/2$ here.

For a program $e$, run a machine emitting a pulse on each *new* element of its enumerable set. Represent its first $L$ configurations by binary relations on the square of the target order, with time and one-sided tape both using this order. Check the initial row, symbol and head uniqueness and every transition. Reject boundary exits. The run from blank tape fits this square. Require the last row itself to emit, with no padding, and two marks on the target. This is the positive test. Both intervals of each code must lie inside the frame.

For $L\ge L_1$ put $j(L)=\max\{j:L_j\le L\}$. By ordinary search find a frame coding the first $L$ configurations **regardless of the last pulse**, with no marks within $j(L)$ of one another and two marks per length $L$. Let $K_e(L)$ be its width. This terminates by the preceding two paragraphs, with all finite tests decidable from the actual states. A second machine on unary input $P\ge1$ computes
$$
 H_e(P)=2+\max_{L_1\le L\le L_P}K_e(L),
$$
waits at least that many further steps and stays in a completed state. Forbid a table for this machine finished by its last row, with the input given by a nonempty initial segment of the target containing two marks. Its length must be at least $H_e(P)$.

Ask for arbitrarily late frames passing the positive test and containing no forbidden table. If pulses are infinite, use the frames defining $K_e(L)$ at pulse lengths. Any forbidden prefix there has $P>j(L)$, hence $L<L_P$, so the forbidden computation requires at least $K_e(L)+2$ positions. Only $K_e(L)+1$ exist. Conversely if all pulse lengths are bounded by $p$, every positive frame has two marks within $p$ steps. Take the fixed input $P(p)$ above and a fixed completed table long enough for that input. Its recurrent code fits in every sufficiently long such frame, with two marks in its prefix. This contradicts the negative test.

This is a uniform reduction from infinitude of enumerable sets to **first-order truth** for the fixed state. Only the chosen recurrence and definitions enter the fixed constants. The general upper bound in [Fixed Query v8, Theorem 1.2](../frontier/decision/v8/fixed-query-v8.tex) applies to the original range since the repeated roots are nontorsion. In particular the proposed degree for the clipped repeated pair is $0''$. No positive existential completeness result is asserted by this reduction.

## 6. Conditional coverage through order four

The following is a case reduction for **a single monic integral recurrence of minimal order at most four**, supplied as a nonnegative range on the naturals. It depends on several earlier proposed theorems. In particular it would be premature to call this an independently verified classification.

* With only simple roots, use the [simple-range criterion and machine reductions](../frontier/time/v2/recovering-time-v2.tex) together with the [revised one-jump argument](Synchrony.md). This step requires the halting reductions on the undecidable side. Undecidability alone would not give the degree.
* If every active root has a positive power in the rational integers, use the [integer-power table](Classification.md), including branch clipping and masks. Zero roots give only a finite transient.
* Otherwise a repeated irrational root must have degree two, occur twice and exhaust the order with its conjugate. For a nonreal pair, Section 2 gives the state and Section 5 the proposed two-jump result. For a real pair, the larger modulus is unique since the opposite-root case has integral squares. A positive dominant root with negative leading coefficient leaves only a finite clipped range. Otherwise one has an eventually positive tail or one eventually positive parity. On a single surviving parity take the squared dominant generator. Its field is unchanged since the square is irrational, and the sampled polynomial still has degree one. The new positive generator strictly dominates and has no conjugate of modulus one. [Period, Section 7](Period.md) now gives the proposed two-jump result.
* The remaining possibility is a double nonzero integer root $\lambda$ and a simple irreducible quadratic pair. A higher multiplicity would not leave space. When the ratio within the pair is torsion both roots have powers in the rational integers, already covered. Otherwise the three distinct roots have no torsion quotient. For a nonreal pair of larger modulus use Section 4. In all other cases there is a single leading term after comparing modulus and then polynomial degree. The repeated integer wins a tie. Hence the clipped tail is finite, eventually all indices, or eventually one parity. In the infinite cases the [state theorem](Recovery.md) applies directly to the **original** sequence since the leading term has an open positive patch. For $|\lambda|\ge2$ fixed linear projections of the state supply $n|\lambda|^n$ after taking absolute values. Indeed the shifted readings form a rational basis of the recurrence solution space by minimality. Use the integer-base lower bound and general upper bound of [Fixed Query v8](../frontier/decision/v8/fixed-query-v8.tex) for two jumps.
* If the double integer root is $\pm1$ and the remaining pair is real with unequal moduli, the answer in this last case is decidable. Split by parity. If $z$ is the dominant real root of the pair, $z^2$ is a positive strictly dominant irrational quadratic algebraic integer with the same field. Each quadratic contribution along either parity is a rational linear combination of two successive terms of the one trace sequence for $z^2$, by the trace pairing in the power basis. Its indexed graph is on the decidable side of the irreducible positive-dominant criterion discussed by [Karimov, Nieuwveld and Ouaknine](https://arxiv.org/pdf/2609.20415#page=8). Add the affine contribution in the actual index on each parity, clear fixed denominators, and quantify over the index. This differs from the rotating case of Section 4.2, where the finite codes give full arithmetic.

Finite changes of each fixed predicate are definable using numerals in either direction. The case analysis concerns degrees and fixed-structure definitions. It does not give a procedure finding every exceptional initial value. Cases invoking Period, Synchrony or earlier research inherit their outstanding proof obligations. The mixed neutral case with more than one expanding conjugate is outside this order-four repeated-root analysis.

## 7. Exact finite diagnostics

Run `python3 -I -S -B research/two-power-degree/check_rotation.py` from the repository root. The [script](check_rotation.py) enumerates the 11 carry histories including the initial and terminal ones and computes determinant 20. On original indices $0\le n<10000$ there are 4,997 strictly positive readings. For every strictly increasing first four readings within factor 40 the equation determines the only possible fifth value. The script tests all 9,882 such quadruples against the full sorted sample, retaining all representations. Exactly 783 recognized blocks occurred, all consecutive in the original order. Successive recognized starts in that sample were 1, 13 or 14 positions apart. This finite prefix cannot establish an asymptotic cutoff or the logical degree. In particular this is separate from the [Lean proof](Upper.md) for the real trace.
