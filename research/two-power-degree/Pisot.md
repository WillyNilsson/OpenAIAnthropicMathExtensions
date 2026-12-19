# Repeated Pisot roots and an infinitude test

**Written proposal for scrutiny · 15 December 2026**

Willy Nilsson directed this investigation. Codex and GPT-6.3 Astra independently proposed using trace approximations at a repeated Pisot root. This version uses two fractional tests, a congruence test for squaring and padding fixed by the largest arithmetic wire. It builds on the moving-offset idea in [Recovering time](../frontier/time/v2/recovering-time-v2.tex). The proof and novelty have not been independently established.

## 1. Statement

Let $\beta>1$ be an irrational real algebraic integer whose other conjugates have modulus less than one, a [Pisot number](https://mathworld.wolfram.com/PisotNumber.html). Put $T_n=\operatorname{Tr}(\beta^n)$, $A_n=nT_n$. We work over the additive naturals with order and numerals. Signed values can be represented by ordinary differences.

**Claim.** Suppose a predicate structure defines the synchronized, unindexed set of pairs $(T_m,A_m)$ on a tail for a fixed sufficiently large power $C=\beta^j$ in place of $\beta$ (the trace and the weight are now taken at $m$ for $C$). Then first-order truth computes the second jump, using the single-fold Diophantine input specified in Section 6. With the ordinary index coupled as a third coordinate it defines multiplication. In particular the range of $n\operatorname{Tr}(\beta^n)$ itself has proposed degree exactly two jumps, using the [fixed-query upper bound](../frontier/decision/v8/fixed-query-v8.tex). Its associated fixed-query compiler has the same degree.

**Making the large stride available.** The range of $A_n$ is eventually strictly increasing and exceeds the initial exceptions. Thus successive tail values are accessible by the first-order range successor. For an irreducible polynomial $p$ of $\beta$, the signed rational readings of a packet of length $2\deg p$ recover all coordinates of $\beta^n,n\beta^n$ in a fixed power basis. Indeed the observations at shifts $h$ are

$$
 \sum_\sigma (n(\sigma\beta)^n+h(\sigma\beta)^n)(\sigma\beta)^h.
$$

The confluent Vandermonde system on the distinct conjugates is invertible. Transforming back to the power basis gives rational maps by Galois invariance. This is a fixed-dimensional linear procedure with denominators cleared.

Take a large stride $j$ coprime to the nonzero norm of $\beta$, with $C=\beta^j>16$. Reduction in $\mathbb Z[\beta]/j\mathbb Z[\beta]$ makes $\beta$ a unit. The coordinate test $n\beta^n\equiv0\bmod j$ therefore selects exactly $j\mid n$. On this subsequence take traces and divide the weighted reading by $j$. The only conjugate of $\beta$ whose $j$th power equals $C$ is $\beta$, so there is no degree loss. $C$ is again irrational Pisot. The same argument applies when a recovered state has a repeated Pisot factor. Isolate the primary factor by a polynomial in the shift and reduce its multiplicity to two; the nonzero algebraic leading coefficient can be inverted by a fixed rational-linear operation in field coordinates.

Write $T_m=\operatorname{Tr}(C^m)$ and $A_m=mT_m$ from now on. Both are positive on a sufficiently late tail, $T_m$ strictly increases there, and for some $0<\theta<1$ and fixed $L$,

$$
 |T_m-C^m|\le L\theta^m,\qquad |A_m-mC^m|\le Lm\theta^m. \tag{1}
$$

The powers of $C$ are used in the proof. Only traces and rational linear tests are used by the formulas.

## 2. A fractional test for divisibility

For $b\ge a>0$ put

$$
 Y(a,b)=\frac{C^b-C^a}{C^a-1}.
$$

Use $\|x\|$ for distance to the nearest integer. As $a$ tends to infinity,

* if $a\mid b$, both $\|Y\|$ and $\|CY\|$ tend to zero uniformly in $b$;
* if $a\nmid b$, the larger of the two distances is bounded below by a fixed positive number for all sufficiently large $a$.

Indeed if $b=qa$, then $Y=\sum_{j=1}^{q-1} C^{ja}$. The sum of errors on rounding the terms of $C^iY$ to their traces is bounded by $L\theta^a/(1-\theta^a)$ for $i=0,1$.

Otherwise write $b=qa+s$ with $0<s<a$. Then

$$
 Y=\sum_{j=0}^{q-1} C^{ja+s} -1+\frac{C^s-1}{C^a-1}. \tag{2}
$$

Suppose along a sequence $a\to\infty$ both distances tend to zero. If $s$ stays bounded on a subsequence take it constant. The terms with $j\ge1$ are close to integers in aggregate, and the final fraction tends to zero. This forces $C^s-1$ to be an integer. It is not, since $C^s$ has a conjugate of modulus below one. Otherwise $s\to\infty$, and the entire sum in (2), and also that sum times $C$, are close to integers by (1). The final fraction is in $[0,1/C)$, hence must tend to zero by the first test. The second test now forces $C$ to be integral, again impossible. This proves a uniform gap by contradiction.

Choose a rational $0<\delta<1/100$ small enough that the nonmultiple lower bound exceeds $10\delta$. Fix a threshold $a_0$ so that for all $a\ge a_0$ the multiple-case errors and $a/(C^a-1)$ are below $\delta/20$. Increase $a_0$ whenever needed below. The constants are fixed for the particular structure. These choices do not require a separate noncomputable advice string for each sentence.

## 3. Storing and moving a finite set of offsets

For a fixed circuit let $k$ be a fixed number of distinct nonnegative offsets including zero. We identify positions $m$ by $T_m$ only on a late tail. Their order, successor, fixed shifts and the reading $A_m$ are definable. For a position $m$ let a packet be $k$ strictly increasing positions with readings $V_0,\dots,V_{k-1}$. Require $V_0\ge T_{m+D_0}$ for a fixed large $D_0$ and

$$
 \left|A_m-\sum_i V_i\right|<V_0/10. \tag{3}
$$

In mathematical notation $V_i=T_{m+d_i}$ for some $D_0\le d_0<\cdots<d_{k-1}$. Put $S=\sum_i C^{d_i}$. Dividing by $C^m$ and using (1) shows $|m-S|<0.12 C^{d_0}$ for every such packet, after increasing the tail cutoff. The error in the divided sum is bounded by $L(m+k)(\theta/C)^m$ independently of the offsets.

Two different increasing digit vectors of this fixed length have sums differing by at least $(1-1/(C-1))C^j$ at their largest differing digit $j$. This $j$ is at least both smallest digits since each set has an unmatched digit. Thus their allowed intervals are disjoint and separated by more than one, for large $D_0$. Every position has at most one packet. Across consecutive positions that have packets, the entire digit vector stays fixed.

Choose an anchor $N$ satisfying (3) and

$$
 \left|A_N-\sum_i V_i\right|<(\delta/20)T_N .
$$

Write $D=d_0$, $w_i=d_i-D$ and $e=N-S$. Then $|e|<\delta/10$. For prescribed offsets and sufficiently large $D$, take $N=\sum_i T_{D+w_i}$. This works by (1), with $D_0$ chosen large enough uniformly for the fixed $k$. The working interval starts at $N$ and continues through all consecutive positions admitting a packet. It is definable by requiring (3) at every position between the anchor and a proposed point. It contains at least the first $\lfloor C^D/20\rfloor$ displacements by the error estimate. It is finite by (3).

Throughout it define $R(m)=A_m-\sum_i V_i(m)$ by linear readings. We have

$$
 R(m)=(m-N+e)C^m+O((m+k)\theta^m).
 \tag{4}
$$

The test $V_i(m)=V_0(m')$ implements exactly $m'=m+w_i$ within that interval by injectivity of $T$. A fixed positive move uses ordinary position successors. Every path used must exist. Thus one can test addition and any fixed nonnegative linear combination of the selected offsets by equality of endpoints, with inequalities by order. Index notation involving a variable displacement below is always implemented by these paths.

## 4. A definable divisibility gate

Take two recorded offsets $a,b$ with $a\ge a_0$ and $b\ge 2a$. For each of $i=0,1$ separately ask for a working position $m$ such that

$$
 \left|R(m+a)-R(m)-T_{m+b+i}+T_{m+a+i}\right|
 <\delta T_{m+a}. \tag{5}
$$

All terms are linear readings. Divide by the positive real $C^m(C^a-1)$ **in the verification only**. Writing $r=m-N$, the expression inside the absolute value becomes

$$
 r+e+a+\frac{a}{C^a-1}-C^iY(a,b)+\varepsilon_m .
$$

The normalized error satisfies $|\varepsilon_m|<\delta/20$ after increasing the tail cutoff. This follows from (1) and (4), since $\sup_{u\ge m}(u+k)\theta^u$ tends to zero and the divisor is at least $C^m$. The normalized right side lies between $\delta/2$ and $2\delta$. Passing both tests therefore implies that both distances to integers are less than $3\delta$, forcing $a\mid b$ by Section 2.

Conversely for a multiple $b\ge 2a$ take the integer trace of $C^i Y$ and subtract $a$ to obtain $r$. This is nonnegative for sufficiently large $a$. The trace error bound of Section 2 gives (5) with room to spare. The required displacements including their subsequent moves are bounded by $C_1 C^{b+1}$ for a fixed $C_1$ after increasing $a_0$. Thus the gate is complete whenever the working interval is sufficiently long. The case $b=a$ uses equality, and $b<a$ or $a<b<2a$ is rejected. We use divisibility only with large divisor and positive dividend.

## 5. Squaring via two congruences

For $a$ large and $b>0$, require

$$
 a\mid b,\qquad a+1\mid b-1,\qquad b<2a^2.
$$

The first two constraints give $b\equiv a^2\bmod a(a+1)$, so only $b=a^2$ can pass. Enforce $b\ge2$ and store $a+1,b-1$ as extra offsets by addition. A direct test of the final quadratic bound would be circular. We use instead a sufficient test that accepts every square.

Choose a fixed finite set $G$ of positive rational numbers such that for every $v\in[1,C]$ some $g\in G$ satisfies $0.90v\le g\le0.95v$. A sufficiently fine rational mesh works. Use one extra recorded offset $s$ and one choice $g\in G$. Require

$$
 gT_{N+a+s}<R(N+a),\qquad
 R(N+b)<(3/2)g^2 T_{N+b+2s}. \tag{6}
$$

Dividing by $C^{N+a}$ and $C^{N+b}$ respectively shows, with absolute errors smaller than one, that $gC^s<a+1$ and $b<(3/2)g^2 C^{2s}+1$. The errors are uniform in $s$ and $g$ by (1), (4) and finiteness of $G$. For all sufficiently large $a$ this forces $b<2a^2$. If $b=a^2$, take $s=\lfloor\log_C a\rfloor$ and $g$ for $v=a/C^s$. The two strict margins grow since $1.5(0.90)^2>1$. Thus every sufficiently large square passes, and only finitely many $s$ can pass for fixed $a$. Handle all smaller arguments by a finite disjunction of numeral tests, setting auxiliary offsets to zero in those cases.

Addition and squaring now express products by polarization. All auxiliary displacements for a successful square are bounded by a fixed exponential in the largest recorded wire, with constants depending on the circuit. As usual in this packet convention take a finite disjunction over the weak orderings of the wires, identify equal offsets and retain zero as the first digit.

## 6. Removing spurious unbounded padding

Here is the distinction between ordinary undecidability and a second-jump lower bound. If the choice of padding were completely free then even one genuine solution could have arbitrarily large records.

Let $X$ be the largest recorded offset, including all auxiliary arithmetic wires and $s$ choices, excluding the moving test positions $m$. Let $J$ be a sufficiently large fixed integer. Require

$$
 T_{N+J(X+1)}=V_0(N). \tag{7}
$$

Take $J$ repetitions of the largest-offset move and $J$ unit moves. Injectivity gives $D=J(X+1)$. Choose $J\ge D_0$ so large that $C^{J(X+1)}/20$ exceeds all needed displacements for every $X\ge0$. This is possible since the ordinary paths are bounded by a fixed multiple of $X+1$, plus $J(X+1)$, and (5) needs at most a fixed multiple of $C^{X+1}$. The packet width $k$ does not grow with $J$ because the repetitions are formula paths, not new digits.

Use the [OpenAI single-fold Diophantine representation, family 242](https://github.com/openai/math/blob/main/lean/docs/242.md), as an external input. For the c.e. relation $t\in W_e$ it supplies a fixed polynomial with exactly one nonnegative solution tuple on a member and none otherwise. Only the finite-fold consequence is needed. Use $e$ as a numeral in the formula, store $t$ as a wire, split the polynomial into nonnegative arithmetic circuits, and require (3)–(7) and the circuit constraints. Circuit evaluation and the bounded choices in (6) give only finitely many recorded wire tuples per $t$. For each such tuple, (7) fixes every digit exponent $d_i$ and $|N-S|<\delta/10$ permits at most one integer anchor. The extra working witnesses cannot create unbounded anchors.

If $W_e$ is finite, all successful anchors are bounded. If it is infinite, the completeness constructions provide anchors for unbounded $t$, and hence unbounded $D,N,T_N$. The sentence asking for a successful anchor $T_N$ above every ordinary bound is therefore equivalent to infinitude. This is a uniform reduction for the fixed base. All constants that select the tail, the tolerance and the number of digits can be fixed independently of $e$ by storing the input as a wire and using its numeral only to test it. If necessary for a particular input the numeral test itself takes $e$ unit moves, which fit because $X\ge e$.

For the range of $n\operatorname{Tr}(\beta^n)$, every characteristic root is nontorsion. The upper bound and the compiler upper bound follow from the proposed fixed-query Theorem 1.2. The compiler lower bound follows by running the supplied program on an empty assignment. The lower bound construction uses full first-order formulas. It does not assert positive existential hardness or a literal changing matrix entry for every Pisot base.

## 7. Coupling to the ordinary index

If the state is supplied with its ordinary index, the same divisibility test can be applied directly to ordinary $a,b$. Use $m$ as a freely chosen large natural index and replace $R(m)$ by $A_m$ in (5), using the index graph to evaluate all shifts. The divided expression now has $r=m$, $e=0$, so the soundness argument is identical. In the complete case the chosen $m$ tends to infinity uniformly with $a$ for $b\ge2a$. Increase the fixed lower cutoff on $a$ to absorb finitely many small values. Enforce the two congruences and the upper guard by (6) with $N=0$ and $A$ in place of $R$. Large accepted $a$ forces $b\ge a$ by the divisibility test. Small cases are explicit. This defines the ordinary square graph and hence multiplication.

## 8. Scope and review priorities

The trace estimate in Section 2 needs every other conjugate to contract. It cannot be imported unchanged for a rotating pair of equal modulus or for two expanding real conjugates. The two independent approximation tests, the bounded padding equation and the fact that the packet digits are constant throughout their connected working interval are the central review targets. The time and proof claims of the cited papers have separate scopes. No effective classification for all algebraic roots follows solely from this construction.
