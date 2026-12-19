# Positive existential undecidability from a repeated Pisot root

Research note, 15 December 2026. ChatGPT performed the mathematical work under Willy Nilsson's direction. Proposed proof, pending independent human review.

This note combines the Pisot translation and divisibility argument of the companion note with the shorter interval used for a repeated integer root in Section 7 of *Recovering time from a set of recurrence values*. The extra step is an exact square test using one nearby multiple of a trace. It avoids testing all smaller common multiples.

## 1. Statement

Let $P=(\mathbb N,0,1,+,<)$ with $0\in\mathbb N$. An irrational Pisot number is a real algebraic integer $\beta>1$ of degree at least two with all its other conjugates of absolute value strictly less than one.

**Theorem.** Suppose an expansion of $P$ has a positive existential definition of the full consecutive states of an integer linear recurrence whose minimal characteristic polynomial has an irrational Pisot root of multiplicity at least two. Then its positive existential theory is undecidable. In particular, for every irrational Pisot number $\beta$, this holds for $P$ with the single unary predicate
\[
 \{n\operatorname{Tr}_{\mathbb Q(\beta)/\mathbb Q}(\beta^n):n\ge0\}\cap\mathbb N .
\]
The same proof gives undecidability of the full theory if only a first-order definition of the states is available. The conclusion about positive existential sentences requires the stronger definability hypothesis.

Here a full state is a consecutive tuple long enough to determine the future by the recurrence. Signed integers may be coded by differences of naturals. All fixed rational linear conditions in the proof are positive existential, using sign changes, clearing denominators and adding slack variables as needed. We use only conjunction, disjunction and existential quantification beyond atomic comparisons and positive predicate tests.

## 2. Passing to trace readings

Write $K=\mathbb Q(\beta)$ and $g=[K:\mathbb Q]$. From a state starting at time $n$ we can recover $(\beta^n,n\beta^n)$ in field coordinates by fixed rational linear maps. To see this, discard any zero-root transient by a fixed forward shift, then use the shifted sequence as the sequence indexed from zero. Expand its future at offsets $j\ge0$ in the basis $j^e\lambda^j$ for the active roots and their multiplicities. The confluent Vandermonde system on a full state is invertible. For the selected root, if its polynomial coefficient has degree $e\ge1$ with leading coefficients $c\ne0,c'$, the two highest coefficients in the future expansion are $c\beta^n$ and $(c'+ec n)\beta^n$. Division by fixed nonzero elements and taking coordinates in a fixed number-field basis are rational linear operations. A larger splitting field can be used throughout. The recovered elements are integral in $K$.

Choose a fixed large $h$, set $Q=\beta^h$, and put
\[
 \theta=\max_{\sigma\ne1}|\sigma Q|,\qquad
 \delta=\sum_{\sigma\ne1}\sigma Q ,
\]
where $\sigma$ runs over embeddings of $K$. Arrange that
\[
 Q>1000g,\quad 0<\theta<10^{-6}/g^2,\quad
 \delta\ge\theta/2 .
\tag{1}
\]
Indeed the phases of all the other conjugates raised to a common power return simultaneously arbitrarily close to one, by compactness of the product of circles. Taking arbitrarily late returns with real parts at least $1/2$ suffices. In particular $0<\delta<10^{-5}$.

Restrict to $h\mid n$ by the condition $\beta^n\equiv1\bmod (\beta^h-1)\mathcal O_K$. This is a fixed lattice congruence, expressible by existential signed integer coefficients in an integral basis. Its converse holds for sufficiently large $h$. If the congruence holds, $\beta^h-1$ divides $\beta^{\gcd(n,h)}-1$ by the Euclidean algorithm on exponents. For a proper positive divisor $j$ of $h$, the absolute norm of $\beta^j-1$ is at most $2^{g-1}\beta^{h/2}$, whereas $|\operatorname{Norm}(\beta^h-1)|\sim\beta^h$. This excludes a proper divisor.

We now have positive existential access to the paired readings
\[
 T_m=\operatorname{Tr}_{K/\mathbb Q}(Q^m),\qquad A_m=mT_m
\]
from $n=hm$, and to $T_{m+1}$ from the same state by multiplication by fixed $Q$ before taking the trace. For $m\ge1$,
\[
 |T_m-Q^m|\le g\theta^m .
\tag{2}
\]
By (1), $T_0=g$ and the $T_m$ are positive strictly increasing throughout. Restrict to $m\ge m_0$ for a sufficiently large fixed $m_0$, via $T_m\ge T_{m_0}$. Position $m$ is represented by $T_m$. Immediate successor of positions and every fixed finite iterate are available without universal quantifiers. Arbitrary addition of positions is not presumed.

For the unary predicate in the theorem the sequence $u_n=n\operatorname{Tr}(\beta^n)$ is eventually positive and strictly increasing, with $u_{n+1}/u_n\to\beta$. Choose rationals $1<l<\beta<r<\beta^2$. Far enough along the increasing tail, $l u_n<u_{n+1}<r u_n<u_{n+2}$. Choose a fixed cutoff beyond all exceptions and above all earlier retained values. For two predicate elements $x,y$ above the cutoff, the positive test $lx<y<rx$ selects exactly consecutive terms. Iteration gives all full states on that tail. Reindexing the tail merely changes the polynomial coefficients, retaining degree one at $\beta$. Thus the positive existential hypothesis holds for this example.

## 3. Anchors with a positive existential domain

For the current finite arithmetic problem fix $k$ slots. Choose $D_0\ge3$ so that $g\theta^{D_0}/(1-\theta)<\delta/1000$. At an anchor position $N$ guess $k$ increasing readings $P_0<\cdots<P_{k-1}$ from the trace sequence, requiring
\[
 P_0\ge T_{N+D_0},\qquad |A_N-\textstyle\sum_iP_i|<T_N/10 .
\tag{3}
\]
These guesses determine integer offsets by
\[
 P_i=T_{N+D+a_i},\quad D\ge D_0,\quad 0=a_0<a_1<\cdots<a_{k-1}.
\]
This notation interprets the actual indices of the guesses externally. Define $C=\sum_i Q^{D+a_i}$. Dividing (3) by $Q^N$ gives $|N-C|<1/5$ for large $m_0$, by (2). The error from the selected trace terms is bounded by $g\theta^{N+D}/(1-\theta)$ before division. Since $\sum_i T_{D+a_i}$ is an integer within $\delta/1000$ of $C$, it must equal $N$. Thus
\[
 N=\sum_i T_{D+a_i},\qquad |N-C|<\delta/1000.
\tag{4}
\]
Conversely every fixed list of distinct offsets including zero admits anchors for arbitrarily large $D$ by taking this sum as $N$ and the indicated readings as $P_i$.

Use the restricted interval of positions
\[
 J_N=[N,N+D],\qquad T_N\le T_m\le P_0 .
\tag{5}
\]
This is a positive test. For each position used in it, begin with $A_m$ and greedily choose $k$ readings in descending order. Given the current remainder $z$, guess $T_j$ and its successor with $T_j\le 2z<T_{j+1}$ and replace $z$ by $z-T_j$. Use signed final remainders. In increasing order the choices are exactly
\[
 V_i(m)=T_{m+D+a_i},\qquad
 R(m)=A_m-\sum_i V_i(m)=(m-C)Q^m+O(g(m+1)\theta^m).
\tag{6}
\]
Indeed at the step for slot $i$ the normalized remainder before subtraction is
\[
 Q^{D+a_i}+\sum_{j<i} Q^{D+a_j}+m-C+O(g(m+1)\theta^m/Q^m).
\]
The sum of smaller powers is at most $Q^{D+a_i}/(Q-1)$ and $|m-C|\le D+\delta/1000$. As $D\ge3$ and $Q>1000$, twice this remainder, restoring the factor $Q^m$, lies strictly between the intended reading and its successor. This proves the claim inductively. The error in (6) is uniform by the geometric series bound for the selected errors.

For $m,m'\in J_N$, $V_i(m)=V_0(m')$ now expresses $m'=m+a_i$. All translations are required to stay in (5), including intermediate steps. Thus one can test $a+b=c$ for slots by translating $N$ twice and comparing with the direct translation by $c$. One can likewise test equality to a fixed numeral, and order by comparing translates. Require every slot to translate $N$ within the interval. Each construction uses a fixed finite number of positive existential operations. In the completeness direction, the bare parameter $D$ itself can exceed any fixed finite list of required displacements.

## 4. Exact trace and divisibility tests on the offsets

**Trace test.** To enforce $z=T_e$ for offsets $e\ge D_0,z$, require
\[
 |R(N+z)-T_{N+z+e}|<T_{N+z}/10 .
\tag{7}
\]
Here and below the notation for shifted arguments uses the translations just constructed. Dividing by $Q^{N+z}$ gives a comparison of $z+N-C$ with $Q^e$ up to an arbitrarily small uniform error as $m_0$ grows, by (2) and (6). The threshold after division lies between $0.09$ and $0.11$. By (4) and $|T_e-Q^e|\le g\theta^e<\delta/1000$, the signed difference on the left after division differs from the integer $z-T_e$ by less than $0.01$ for large enough $m_0$. Thus the test is exact whenever all needed positions exist.

**Divisibility test.** We need only $s\mid t$ for offsets with $t>s\ge s_*$, where $s_*$ is a sufficiently large fixed integer. Choose fixed positive rationals $u,v$ with $|u-\delta|<\delta/100$ and $\delta/5<v<\delta/4$. Seek $m$ in (5) with all needed translates there such that
\[
 |T_{m+t+1}-R(m+s)+R(m)+u(T_{m+s}-T_m)|
       <v(T_{m+s}-T_m).
\tag{8}
\]
We show that this implies $s\mid t$, and that the converse holds for sufficiently large anchor parameter $D$.

Set $q=Q^s$ and $r=m-N$. Dividing the signed expression inside the absolute value by $Q^m(q-1)$ gives
\[
 \frac{Q^{t+1}}{q-1}-s-r+u+(C-N)-\frac{s}{q-1}
       +O(g(m+1)\theta^m).
\tag{9}
\]
The normalized right side is $v(1+O(g\theta^m))$. Errors are uniform in all nonnegative shifts since $(m+j+1)\theta^{m+j}\le2(m+1)\theta^m$. Take $m_0,s_*$ sufficiently large that the combined errors, including $|C-N|$ and $s/(q-1)$, are below $\delta/50$.

Write $t+1=ls+j$ with $l\ge1$ and $0\le j<s$. Then
\[
 \frac{Q^{t+1}}{q-1}
 =\sum_{i=0}^{l-1}Q^{j+is}+\frac{Q^j}{q-1}.
\]
For $j=1$ the first power differs from its trace by $-\delta$. The other discrepancies and the final fraction have aggregate absolute size at most $g\theta^{s+1}/(1-\theta^s)+Q/(q-1)<\delta/50$. Thus the whole quotient is within $\delta/50$ of $\sum_i T_{1+is}-\delta$. For $j=0$ the first term is the integer one. For $j=0$ or $j\ge2$ the quotient is congruent modulo integers to a number in
\[
 \left[-\frac{g\theta^2}{1-\theta^s},\
             \frac{2}{Q}+\frac{g\theta^2}{1-\theta^s}\right].
\]
The magnitude of the negative endpoint is less than $\delta/100$ by (1). Adding $u$ therefore separates this entire interval from the integers by more than the tolerance in (8), even after the stated errors. Only $j=1$ can pass, precisely $s\mid t$.

For $j=1$ use $r=\sum_{i=0}^{l-1}T_{1+is}-s$. This is nonnegative since $t>s$ implies $t\ge2s$ in this case, and the sum includes $T_{1+s}>s$. Substitution in (9) gives absolute value below the threshold. This witness displacement depends on the selected offsets and the fixed trace sequence, so choosing $D>r+t+1$ makes it available.

## 5. A square from one nearby multiple

For any two offsets $a,b$ we can test $b=a^2$ by additional existentially chosen slots. Choose an offset $e\ge a+e_0$ with $e_0$ a sufficiently large fixed integer, also at least $D_0$. Use addition and (7) to obtain the offsets
\[
 z=T_e,\qquad w=T_{2e}.
\]
Choose $e_0$ so that for all such $e$ we have $z>a^2$, $z\ge s_*$, $z>2a+10$, and
\[
 |w-z^2|<z/4 .
\tag{10}
\]
The growth bound follows from (2) and $e\ge a+e_0$. For (10), the difference is bounded by $g\theta^{2e}+2gQ^e\theta^e+g^2\theta^{2e}$, which is $o(z)$.

Impose $b<z$ and choose a slot $f$ with
\[
 z\mid f,\qquad 4|w-f|<z,\qquad
 (z+a)\mid(f-b).
\tag{11}
\]
Use auxiliary slots for sums and for the nonnegative difference $f-b$. Require each dividend to be strictly larger than its divisor. The absolute-value comparison is a pair of linear inequalities on offsets, implemented with additions and comparisons. The two divisibility tests use (8).

The first two conditions force $f=z^2$. Indeed $f$ and $z^2$ are both multiples of $z$ and both are within $z/4$ of $w$, by (10). The last condition now gives $a^2\equiv b\bmod(z+a)$ because $z\equiv-a\bmod(z+a)$. Both $a^2$ and $b$ lie in $[0,z)$, proving exact equality. Conversely if $b=a^2$, take $e$ sufficiently large and $f=z^2$. All bounds hold and $f-b=(z-a)(z+a)$ exceeds its divisor. Taking $D$ sufficiently large accommodates every translation and the finitely many witnesses to (8). No minimization or test over all smaller multiples is needed.

## 6. Reduction

By the [Davis–Putnam–Robinson–Matiyasevich theorem](https://doi.org/10.1070/IM1971v005n01ABEH001004), solvability of finite arithmetic systems over $\mathbb N$ is undecidable. Replace products by equations using addition and squares via $(x+y)^2=x^2+y^2+2xy$. Introduce all auxiliary slots from (7)–(11) before fixing $k$. The position witnesses $m$ in (8) are ordinary existentially chosen positions and need no slots. Enumerate the finitely many weak total orders of all the slots with zero least, identify equal values, and assign the distinct ranks to the offsets of one anchor. In each ordering impose all requirements explicitly, including the numeral tests for named constants. Inequalities on offsets use comparisons of their translates at $N$. This gives a finite disjunction of positive existential formulas.

Every successful anchor yields genuine offset values by (4) and thus a solution. In the opposite direction first choose the finitely many auxiliary numerical values and witnesses from a solution, then take the anchor parameter $D$ larger than every displacement required in the construction. The errors in all the tests were uniform. The resulting anchor succeeds. This proves the theorem.
