# The exact eventual maximum of powers in an arithmetic progression

Research note, 15 December 2026. Willy Nilsson directed the research. ChatGPT performed the mathematical work and wrote this note. This is a proposed written solution to two published problems using a December input. Independent expert review and priority are open. There is no claim to know the least threshold.

## The finite-window question

Fix an integer $k\ge2$. Let $P_N(a,b)$ count the indices $0\le i<N$ for which $ai+b$ is the $k$th power of an integer. Count zero and include negative values of odd powers. Throughout $a$ is a positive integer and $b$ is an integer.

[Hajdu and Tengely, Theorem 1 and Problems 1–2, pp. 967–969](https://doi.org/10.1007/s11139-020-00331-5) classify the best limiting density for each fixed progression. They ask whether one can take the maximum separately at each length, letting both coefficients grow without bound. We use their classification. In their notation the set of optimal reduced steps is

$$
\mathcal A_2=\{24\},\qquad \mathcal A_4=\{5,80\},\qquad
\mathcal A_k=\left\{\prod_{\substack{p\ \mathrm{prime},\ p-1\mid k\\
(p-1)^k>p^{k-1}}}p\right\}\quad(k\ne 2,4).
$$

Write $b_A=0$ if $A=1$ and $b_A=1$ otherwise. In particular all odd exponents have $\mathcal A_k=\{1\}$.

**Theorem.** Assume the rational, empty-boundary Vojta inequality V stated and linked in [the height argument](UNIFORM_HILBERT.md). For each fixed $k$, for every sufficiently large $N$,

$$
\max_{a>0,\ b\ge0}P_N(a,b)=\max_{A\in\mathcal A_k}P_N(A,b_A).
\tag{P1}
$$

For even $k$ the same holds allowing $b\in\mathbb Z$. For odd $k$, set $m=\lfloor((N-1)/2)^{1/k}\rfloor$. Then for every sufficiently large $N$,

$$
\max_{a>0,\ b\in\mathbb Z}P_N(a,b)=P_N(1,-m^k).
\tag{P2}
$$

The shift in (P2) is the largest $k$th power at most $(N-1)/2$, with a minus sign. This follows the verbal definition in Problem 2, distinguishing the power from its root.

These conclusions answer both eventual questions under V. For squares they imply the strong Rudin equality with $24i+1$ for all sufficiently large $N$. At sufficiently large lengths at which this count jumps, equality determines that progression up to square scaling and reversal. The conjecture starting at $N=6$ and the super-strong conjecture at **all** the specified jump lengths remain outside this argument.

## Six hits control the step

Write $a=dA$, $b=dB$ with $d=\gcd(a,b)>0$ and $(A,B)=1$. If there are six hits, choose any six distinct indices $t_i$. The corresponding integer roots give a projective point $[X_1:\dots:X_6]$ on

$$
X_i^k=t_i u+v\qquad (1\le i\le6),
$$

where $u,v$ are determined by the first two equations as degree-$k$ forms. The point is defined because distinct progression values cannot all be zero. The slope ratio is $[u:v]=[A:B]$.

Over the open base of distinct $t_i$, every geometric fiber is a smooth complete-intersection curve of four degree-$k$ equations in $\mathbb P^5$. Indeed the coordinate power map is finite onto projective space and we pull back the line of linear evaluations. At most one coordinate can vanish. In the Jacobian before eliminating $u,v$, a dependence would be supported there and would annihilate the column of ones. Connectedness of positive-dimensional projective complete intersections and smoothness imply geometric integrality. The canonical bundle is $(4k-6)H$, ample even for $k=2$. This works over every algebraically closed extension of characteristic zero.

Apply [§2, equation (3)](UNIFORM_HILBERT.md) to this **one family**, with projective coefficient ratio as a height coordinate. It gives

$$
\max(A,|B|)\le (2N)^{C_k}.
\tag{1}
$$

Only the fixed-family Vojta argument is used here. The other Hilbert irreducibility deductions, uniform Mordell and the singular cubic surface play no role. Six hits need not be adjacent. Their locations have logarithmic height at most $O(\log(2N))$. This is where the uniformity in both coefficients enters.

## Removing the common factor without losing the leading constant

For each prime take the least nonnegative exponent congruent to $-v_p(d)$ modulo $k$, and let $s$ be the product of those prime powers. Thus $ds$ is a $k$th power. Comparing valuations shows that a hit is equivalent to

$$
s\mid Ai+B,\qquad (Ai+B)/s\ \text{is an integer }k\text{th power}.
$$

Zero and the sign condition respect the equivalence. With any hit we have $(s,A)=1$. All possible indices lie in one class $i=r+sj$, $0\le r<s$. The reduced values are $Aj+C$, where $C=(Ar+B)/s$ is coprime to $A$. The span of these $j$ is at most $(N-1)/s$.

Let $\rho$ count solutions of $x^k=C\bmod A$, counting one class for $A=1$. For fixed $k$,

$$
\rho\ll_{k,\epsilon} A^\epsilon\qquad(\epsilon>0).
$$

Indeed unit groups modulo odd prime powers are cyclic, and the 2-part needs at most two cyclic factors. Each prime contributes at most $k$ choices except for a factor at most $2k$ at 2. Split off primes with $p^\epsilon<k$ to obtain the estimate.

For nonnegative progression values, or any progression with even $k$ after restricting to nonnegative values, take nonnegative roots. They fit in an interval of length at most $(AN/s)^{1/k}$. For signed odd powers concavity on the two sides of zero gives the additional factor $c=2^{1-1/k}$, attained asymptotically by centered intervals. In the first case set $c=1$. Count the allowed residue classes in this interval to get

$$
P_N(a,b)\le c\,s^{-1/k}\,\rho A^{1/k-1} N^{1/k}+O(\rho).
\tag{2}
$$

By (1) the error is uniformly $o_k(N^{1/k})$ on choosing a sufficiently small fixed $\epsilon$. Fewer than six hits cannot maximize at large $N$.

The factor $\rho A^{1/k-1}$ is exactly the limiting density of the **fixed** primitive progression $Aj+C$, by the same root count with an endpoint error of at most one per class. It tends to zero uniformly in $C$ as $A\to\infty$. Consequently its maximum $S(k)>0$ is separated from all strictly smaller values by a fixed positive gap, since each bounded modulus has finitely many classes. By Hajdu–Tengely's classification the maximum requires $A\in\mathcal A_k$ and $C\equiv b_A\bmod A$. Their scaling factor must be one here by primitivity. Also $s\ge2$ costs a fixed factor. The proposed progressions attain $cS(k)N^{1/k}+O_k(1)$ by counting roots. Thus every maximizer for sufficiently large $N$ must have $s=1$, $d$ a $k$th power, and the specified step and residue. This conclusion is uniform over translations depending on $N$.

## From density to the exact finite maximum

In (P1) the remaining progressions, after removing a common $k$th power, are shifts of $Ai+b_A$. A negative shift for even $k$ only inserts negative non-hits and removes a final segment. To handle all forward shifts simultaneously, list the nonnegative roots $z_1<z_2<\cdots$ in the allowed residue classes. Their indices are $(z_j^k-b_A)/A$, beginning at zero. Periodicity of allowed roots gives $z_j=\alpha j+O(1)$, with $\alpha>0$ depending only on the fixed progression.

For every sufficiently large $M$, uniformly for every $h\ge1$,

$$
z_{M+h}^k-z_{1+h}^k > z_M^k-z_1^k.
\tag{3}
$$

Indeed fix an integer $D\ge0$ such that $z_{M+h}\ge z_M+z_{1+h}-D$. For $z=z_{1+h}\ge D+1$ the lower bound $(z_M+z-D)^k-z^k$ is increasing in $z$ once $z_M>D$. Its minimum here is $(z_M+1)^k-(D+1)^k$, larger than the right side for large $M$. For $z<D+1$ use $z_{M+h}\ge z_M+1$ directly. Thus the shortest span of $M$ hits starts at the very first hit, uniquely for large $M$. No window of length $N$ can improve on the initial one. If its last index is exactly a new hit, even a tie by another shift is impossible. This proves (P1) and the jump-length assertion for squares. At other lengths the conclusion does not exclude ties.

For (P2) the remaining step is one. Among $L$ consecutive integer roots the shortest power span is attained by balancing the two ends around zero. Indeed $x\mapsto(x+L-1)^k-x^k$ decreases up to $-(L-1)/2$ and increases thereafter for $L>1$. The minimum spans for $2m+1$, $2m+2$ and $2m+3$ roots are $2m^k$, $m^k+(m+1)^k$ and $2(m+1)^k$. By definition of $m$ the first fits and the third fails. The window starting at $-m^k$ fits the second exactly when possible. This proves (P2).

## What happens if the exponent also varies?

For every fixed integer $r\ge2$, **eventually the maximum over all exponents $k\ge r$ taken one at a time is attained only at $r$**. This additional conclusion uses the [Alpöge–anonymous–Claude rational abc input](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/Statements/AbcInequalityRationals.lean) with exponent two, as well as (P1)–(P2). It holds for both conventions on $b$.

Choose three nonzero hits at indices $i<j<l$. Divide their roots by their common gcd to give $x,y,z$, and put $H=\max(|x|,|y|,|z|)$. Then

$$
(l-j)x^k+(j-i)z^k=(l-i)y^k.
$$

The common divisor of the three terms divides $(l-j)(j-i)(l-i)$ since at least one root is a unit at each prime. The radical after division is at most $N^3H^3$. Rearrange signs, divide out the gcd and apply abc. The largest size before division satisfies $H^k\le C N^9H^6$ with $C$ absolute. For $k>6$ every root ratio in the progression thus has rational height at most $(CN^9)^{1/(k-6)}$ by including a third nonzero hit. Fix one nonzero root. Distinct indices give distinct ratios and there are at most $O((CN^9)^{2/(k-6)})$ of them, plus at most one zero. Fewer than three nonzero hits are harmless. For $k>6+36r$ this is $O_r(N^{1/(2r)})$ uniformly. The remaining finitely many $k>r$ contribute at most $O_r(N^{1/(r+1)})$ each by the fixed-exponent result, below the order $N^{1/r}$ attained by $r$.

One common exponent per progression is essential here. Allowing a different exponent at each index changes the problem. For example, assign distinct prime exponents to $1,\dots,N$ and choose a common multiplier by the Chinese remainder theorem on each prime valuation to make every assigned value a power.

## Comparison

[Kravatskiy](https://arxiv.org/abs/2611.37753) derives the square-root order from abc. [González-Jiménez and Xarles](https://arxiv.org/abs/1301.5122) study equality and uniqueness at selected lengths. [Hajdu and Papp](https://doi.org/10.1007/s13398-022-01313-6) discuss the distinction between asymptotic and finite-window questions. The proposed addition here is the uniform reduction to finitely many extremal residue classes and exact windows for every sufficiently large length. No numerical threshold has been extracted. The [finite controls](check.py) exercise the local reductions independently of the height argument.
