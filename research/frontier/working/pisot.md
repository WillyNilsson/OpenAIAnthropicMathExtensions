# A repeated irrational Pisot root suffices for undecidability

Proposed extension, 15 December 2026. ChatGPT performed the mathematical work under Willy Nilsson's direction. This is a candidate proof, pending independent review. The integer-base argument in the companion note motivated the encoding. The divisibility and overlapping intervals below handle the irrational case.

## Statement

Let $\beta>1$ be an irrational real algebraic integer whose other conjugates have modulus less than one. If an expansion of Presburger arithmetic defines the set of entire consecutive states of an integer linear recurrence whose minimal characteristic polynomial has $\beta$ as an active root with multiplicity at least two, its first-order theory is undecidable. In particular this holds for the single predicate of nonnegative values of
\[
 n\operatorname{Tr}_{\mathbf Q(\beta)/\mathbf Q}(\beta^n).
\]
Indeed that sequence is eventually positive and strictly increasing, so finitely many successor operations on its tail give full states. Finite changes are harmless. We use signed integers as usual via pairs of natural numbers.

## The available readings

Write $K=\mathbf Q(\beta)$, $d=[K:\mathbf Q]$. From a sufficiently long state of the recurrence, fixed algebraic linear combinations recover the coefficients of $j^e\lambda^j$ in the future sequence at shifts $j\ge0$. This is the invertible confluent Vandermonde system for the distinct nonzero active roots, after discarding a finite transient. At $\lambda=\beta$ the two highest coefficients are $c\beta^n$ and $(c'+e c n)\beta^n$ with $c\ne0$ and $e\ge1$. Thus the pairs $(\beta^n,n\beta^n)$ are available in rational coordinates in a fixed number field. These tests are definable because all maps have fixed rational matrices in a field basis and denominators may be cleared.

Choose a sufficiently large fixed $h$ and put $Q=\beta^h$. Retain pairs with $h\mid n$ by congruences on $\beta^n$. Here is an elementary justification. Take $h$ sufficiently large that $|\mathrm{Norm}(\beta^h-1)|>1$. If $\beta^h-1$ divides $\beta^n-1$ in the ring of integers, it divides $\beta^{\gcd(n,h)}-1$ by the Euclidean algorithm for the exponents. For a proper divisor $r$ of $h$ the absolute norm of $\beta^r-1$ is at most $2^{d-1}\beta^{h/2}$, less than $|\mathrm{Norm}(\beta^h-1)|\sim\beta^h$. Conversely $h\mid n$ suffices for divisibility. This is a fixed finite quotient test.

Take $h$ so that
\[
 Q>1000,\qquad
 0<\theta=\max_{\sigma\ne1}|\sigma Q|<10^{-6}/d^2,\qquad
 \delta=\sum_{\sigma\ne1}\sigma Q\ge\theta/2 .
\]
This is possible by simultaneous return of the conjugate phases to a neighborhood of the identity in a compact torus, with each real part greater than $1/2$. Such returns occur arbitrarily late, by the pigeonhole principle. In particular $0<\delta<10^{-5}$. We now have the paired integer readings
\[
 T_m=\operatorname{Tr}_{K/\mathbf Q}(Q^m),\qquad A_m=mT_m
\]
from $n=hm$. Use only $m\ge m_0$ where $m_0$ is a sufficiently large fixed integer. The $T_m$ are strictly increasing on this tail and represent positions. Their order, successor and paired reading $A_m$ are definable. For $m\ge1$,
\[
 |T_m-Q^m|\le d\theta^m.
\]
We do not use variable addition of positions as a primitive.

## Encoding shifts on an interval

Fix a positive integer $k$ for the current formula. At a position $m$ start with $A_m$ and repeat $k$ times the operation of taking the largest available $T$ at most twice the current remainder and subtracting it. Require the selected powers to exist and strictly decrease. In increasing order denote them $V_0(m),\ldots,V_{k-1}(m)$ and the final remainder by $R(m)$. We allow signed remainders. These are fixed-length definable operations.

Choose a sufficiently large fixed $D_0\ge3$ with $d\theta^{D_0}/(1-\theta)<\delta/1000$. An anchor is a position $N$ where the selections exist, $V_0(N)\ge T_{N+D_0}$ and $|R(N)|<T_N/10$. Then there are integers
\[
 D\ge D_0,\qquad 0=a_0<a_1<\cdots<a_{k-1}
\]
such that
\[
 V_i(N)=T_{N+D+a_i},\qquad N=\sum_i T_{D+a_i}.
 \tag{1}
\]
Indeed the first display of selected values merely names their indices. Put $C=\sum_i Q^{D+a_i}$. Dividing the remainder estimate by $Q^N$ gives $|N-C|<1/5$ for large $m_0$, since the error in $A_N$ is at most $Nd\theta^N$ and the selected errors sum to at most $d\theta^{N+D}/(1-\theta)$. The integer $\sum_iT_{D+a_i}$ is within $\delta/1000$ of $C$, so equals $N$. Conversely, for any such list and sufficiently large $D$, the integer in (1) is an anchor, as follows also from the greedy estimate below.

Starting at $N$, take the longest initial interval of positions $I_N$ where the selections are defined, $|R(m)|<V_0(m)/10$, and on each adjacent pair all $V_i$ move to their immediate successors. This is definable by checking every position and adjacent pair up to the proposed endpoint. Thus throughout this interval
\[
 V_i(m)=T_{m+D+a_i},\qquad
 R(m)=(m-C)Q^m+O\big(d(m+1)\theta^m\big).
 \tag{2}
\]
The implied constant is absolute by summing the geometric series of selected errors. The interval contains every $N\le m\le N+Q^D/100$ and is bounded. Indeed in this range, before selecting index $m+D+a_i$, the normalized remainder divided by $Q^m$ is
\[
 Q^{D+a_i}+\sum_{j<i} Q^{D+a_j}+(m-C)+O(d(m+1)\theta^m/Q^m).
\]
The second term is at most $Q^{D+a_i}/(Q-1)$ and $|m-C|\le Q^D/100+\delta/1000$. Hence the next greedy selection is exactly the indicated $T$, since twice the remainder lies strictly between that reading and its successor. At the end $|R(m)|<V_0(m)/10$. This proves the claimed inclusion and the converse to (1). Boundedness follows from (2) and the remainder test.

On $I_N$ translation by an offset $a_i$ means $V_i(m)=V_0(m')$, equivalently $m'=m+a_i$. Require all endpoints inside the interval. This tests addition and fixed numerals by composition and comparison at $N$. For the main anchor only, require every offset to translate $N$ inside $I_N$. To arrange sufficient space also require for the main anchor
\[
 V_0(N)>T_{N+5a_i+20}
 \tag{3}
\]
for each slot by five translations and twenty successors, all within the interval. This forces $D>5a_i+20$ and is achievable for any fixed assignment by increasing $D$.

## A test for divisibility

Choose fixed positive rationals $u,v$ with $|u-\delta|<\delta/100$ and $\delta/5<v<\delta/4$. For a sufficiently large fixed integer $a_*$, use the test below for $a\ge a_*$ and $b>a$. Both shifts must be available on the interval, possibly using the intersection of two intervals. Use the remainder of one designated anchor. Seek a position $m$ in the interval with the required translates there and
\[
 \left|T_{m+b+1}-R(m+a)+R(m)+u(T_{m+a}-T_m)\right|
       < v(T_{m+a}-T_m).
 \tag{4}
\]
This is a fixed rational linear test. We prove that it implies $a\mid b$. Conversely for $a\mid b$ it succeeds whenever the interval contains the designated start $N$ and its first $\lceil 10 Q^{b+1}\rceil+b+2$ successors with all the indicated translations available.

Put $q=Q^a$ and $r=m-N$. Dividing the signed expression on the left by $Q^m(q-1)$ gives, by (2),
\[
 \frac{Q^{b+1}}{q-1}-a-r+u+(C-N)-\frac{a}{q-1}
      +O\big(d(m+1)\theta^m\big).
 \tag{5}
\]
The normalized right side is $v(1+O(d\theta^m))$. All the trace errors in these formulas are uniform in the nonnegative shifts since $(m+j+1)\theta^{m+j}\le 2(m+1)\theta^m$. Take $m_0,a_*$ large enough that the combined absolute errors, including $|C-N|$ and $a/(q-1)$, are less than $\delta/50$.

To analyze the first term write $b+1=la+s$ with $0\le s<a$ and $l\ge1$. Then
\[
 \frac{Q^{b+1}}{q-1}=\sum_{j=0}^{l-1} Q^{s+ja}+\frac{Q^s}{q-1}.
\]
Modulo integers replace each positive power by the negative sum of its other conjugate powers. If $s=0$, the initial term is already the integer one. For $s=1$ the result is $-\delta$ with error at most $d\theta^{a+1}/(1-\theta^a)+Q/(q-1)<\delta/50$ for large $a_*$. For $s=0$ or $s\ge2$ it lies modulo integers in
\[
 [-d\theta^2/(1-\theta^a),\ 2/Q+d\theta^2/(1-\theta^a)] .
\]
This uses $a_*\ge3$ and the nonnegativity of the final fraction. The negative endpoint has magnitude less than $\delta/100$. Adding $u$ therefore separates the two cases in (5), even with all the stated errors. Only $s=1$ can pass, precisely $a\mid b$.

In the case $s=1$ take $r=\sum_{j=0}^{l-1}T_{1+ja}-a$. This gives the required small absolute value in (5), not just small distance to an integer. It is nonnegative because $b>a$ now implies $b\ge2a$, so the sum contains $T_{1+a}>a$. Also $r<10Q^{b+1}$. This proves the assertion. For $b=a$ allow equality directly and for $0<b<a$ return false. Only positive dividends are needed.

## A least common multiple using a second interval

For selected offsets $a,b$ test $b=a(a+1)$. Handle $a<a_*$ by a fixed finite table. Otherwise require $b>0$ and that both $a$ and $a+1$ divide $b$ by the preceding tests on the main interval. Translation by $a+1$ uses translation by $a$ and one successor.

Forbid the following additional witness. Choose any second anchor with $k+2$ slots and start $N'\in I_N$. Only the basic anchor conditions apply to it. Its unused offsets need no translations and condition (3) is imposed only on the main anchor. Use its first positive offset $c$. On the intersection $I_{N'}\cap I_N$ compare the translates by $c$ and $b$ at $N'$ to require $0<c<b$. Test that both $a$ and $a+1$ divide $c$, using the shifts by $a$ from the main interval and by $c$ from the second, and the remainders of the second anchor in (4). All tested translates must lie in the intersection. No matching of any other slots between the two anchors is required.

Every forbidden witness gives a genuine smaller positive common multiple. Conversely if $0<c<b$ is such a multiple, choose
\[
 D'=b+10,\qquad N'=N+T_{D'}+T_{D'+c}.
\]
By (3), $D'+c<D$, so (1) holds for a new list with $k+2$ slots and first positive offset $c$. Increase $a_*$ if needed so $D'\ge D_0$ in this use. The greedy proof above then makes $N'$ an anchor. The intersection contains the required initial segment of the second interval. In fact
\[
 N'-N\le 4Q^{2b+10},\qquad
 \lceil 10 Q^{c+1}\rceil+c+2+b < Q^{D'}/100,\qquad
 4Q^{2b+10}+Q^{D'}/100 < Q^D/100.
\]
Here $a+1\le c$ and $Q>1000$. Both divisibility tests and the comparisons therefore succeed. This proves that a passing $b$ must equal the least positive common multiple of $a$ and $a+1$, namely $a(a+1)$. Conversely for the true value both divisibility tests work for sufficiently large $D$, and no smaller witness can exist.

## Conclusion

The square relation follows from $a^2+a=a(a+1)$, and multiplication from $(x+y)^2=x^2+y^2+2xy$. Reduce finite Diophantine systems over the natural numbers by introducing intermediate variables and enumerating the finitely many weak total orders of all slots together with zero, identifying equal values. Assign the distinct ranks to the offsets of one main anchor, require the numeral and addition tests explicitly, and use the square test above. The construction is first-order for every fixed system. Every successful formula yields an actual solution, and a solution gives a successful formula by choosing $D$ sufficiently large. Undecidability follows by the Davis–Putnam–Robinson–Matiyasevich theorem.

The conclusion concerns definable states. It leaves open recovery from arbitrary unions of clipped ranges with repeated roots, and repeated roots with other expanding conjugates.
