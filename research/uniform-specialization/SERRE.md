# Serre's projective thin-set bound through integral points on slices

Research note, 15 December 2026. ChatGPT performed the mathematical work under Willy Nilsson's direction. This is a proposed written deduction conditional on specific recent preprints. It has no independent expert review or formal verification. Priority remains open.

## Proposed conclusion over the rationals

Use the hypotheses and notation of [the projective note](PROJECTIVE.md). For a fixed dominant quasi-finite morphism $f:X\to\mathbb P^n_{\mathbb Q}$ with integral source, $n\ge2$ and degree $d\ge2$, write $N_f(B)$ for the number of rational points of height at most $B$ in the image of $X(\mathbb Q)$. For $B\ge2$ the proposed estimates depend on the genus $g$ of the smooth general line section.

| Condition | Bound |
| --- | --- |
| $g\ge2$ | $O_f(B^n)$ |
| $g=1$, or $g=0$ and $d\ge3$ | $O_{f,\epsilon}(B^n(\log(2B))^\epsilon)$ for every $\epsilon>0$ |
| $g=0$ and $d=2$ | $O_f(B^n(\log(2B))^{C_f})$ for a fixed $C_f$ |

The first case is proved from the uniform curve count in [the projective note](PROJECTIVE.md). The last follows from [the genus-zero and divisor estimates](LOG_POWER.md). Here we prove the middle estimate. Together these yield the polylogarithmic target for fixed type-II covers in Serre's question as formulated in [Buggenhout, Cluckers, Salberger, Santens and Vermeulen, arXiv:2506.13471v2](https://arxiv.org/pdf/2506.13471). Their paper addresses degrees at least four and gives general improvements for degrees two and three. Our constants can depend on the entire cover.

The additional input is [Dave Goel, *S-unit counts are subexponential; minimal elliptic integral points are uniformly bounded*, Hexagon 2612.01636v1, Theorems 1.1 and 1.2(2)](https://hexagonmath.org/pdf/2612.01636v1), itself conditional on [OpenAI's effective truncated Vojta Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex). We use the following assertions as premises without auditing their proofs. For a fixed number field $K$, every $\eta>0$ and any finite set $S$ of finite places, each of the following counts is $O_{K,\eta}(\exp(\eta |S|))$.

* On any elliptic curve over $K$, count the $K$-points other than the origin which avoid the origin on reduction at every good place outside $S$.
* Count solutions of $u+v=1$ in $S$-units of $K$.

In the elliptic application we include all places of bad reduction in $S$. We require uniformity in the curve and the actual choice of places, including large and varying primes. A result for a single fixed set $S$ would not suffice.

## 1. Fixed poles give a fixed field

Use lines through the single unramified rational point $e$ as in Section 1 of the projective note. We count in a box of integer representatives $(s,t)$ of size $O_f(B)$, with $s\in\mathbb Z^n$. The direction is $[s]$, and the target parameter on the line is $t$ in $[s:t]$. On the good family the fiber over $t=\infty$ consists of the same $d$ distinct geometric points over $e$ for every $s$. Choose one fixed number field $K$ splitting this finite fiber. On restricting the family to a nonempty open in affine $s$-space the points give disjoint sections over $K$.

We may discard the zeros of any fixed nonzero polynomial in $s$, since these contribute $O_f(B^{n-1})$ choices of $s$ and hence $O_f(B^n)$ pairs. The family with the map to $\mathbb P^1_t$ can thus be spread over

$$
\operatorname{Spec}\mathcal O_K[s_1,\ldots,s_n,1/P(s)]
$$

for a nonzero polynomial $P\in\mathbb Z[s_1,\ldots,s_n]$. Indeed choose one affine chart with $s_j\ne0$, include $s_j$ in $P$, and shrink so all the data extend, the family is smooth and proper and the sections remain disjoint and map to infinity. Replace a denominator polynomial with coefficients in $K$ by its product of conjugates, clear denominators and incorporate all fixed excluded primes in the constant factor of $P$. The choices involve only the original family. No preliminary rational lift on each slice is required.

For each remaining integer $s$ let $S_s$ consist of the finite places of $K$ over primes dividing $P(s)$. Then

$$
|S_s|\le [K:\mathbb Q]\omega(|P(s)|).
$$

Every $K$-point over an integer $t$ extends at each finite place outside $S_s$ by properness. Its reduction has finite target and therefore avoids every pole section. This uses the integer coordinate $t$ of the chosen representative. No assertion about a reduced fraction $t/\gcd(s)$ or about integrality on an arbitrary birational model is needed.

## 2. Reducing the middle cases to Goel's inputs

When $g=1$, designate one pole as origin. Our smooth proper curve with this section is an elliptic scheme away from $S_s$, so every lift just described satisfies the required good-place integrality condition. This includes any rational lift of interest. The argument does not require the elliptic curve to be a minimal integral model at places in $S_s$.

When $g=0$ and $d\ge3$, choose three pole sections. The genus-zero curve over the generic parameter field is a line with a distinguished ordered triple. Identify it with $\mathbb P^1$ taking the triple to $0,1,\infty$. Spread that isomorphism and its inverse over the same base after enlarging $P$ by fixed factors. The coordinate $u$ of each lift then avoids $0,1,\infty$ on reduction outside $S_s$. Thus $u$ and $1-u$ are $S_s$-units, and their pair determines the point. In degree two there is no third pole to impose the second unit condition, which is why the separate argument is needed.

For both cases, the number of hits on the slice is at most the number of lifts, hence for every $\delta>0$ it is

$$
O_{f,\delta}\left(2^{\delta\omega(|P(s)|)}\right).
$$

This selects $\eta=\delta\log 2/[K:\mathbb Q]$ in the input estimates.

## 3. Averaging the set of primes

Here is a short argument requiring only the squarefree divisor moment. For any fixed nonzero integral polynomial $P$ and box of side $O_f(B)$,

$$
\sum_{s:P(s)\ne0}2^{\omega(|P(s)|)}
\ll_f B^n (\log(2B))^{A_f}. \tag{1}
$$

To see this take a fixed integer $D$ such that $|P(s)|\le B^D$ in the box. At most $2D$ prime divisors exceed $B^{1/2}$. Group the other distinct prime divisors greedily into products at most $B$, starting a new group when an additional prime would exceed $B$. Each completed group except possibly the last has product greater than $B^{1/2}$. Hence there are at most $k=2D+1$ small-prime groups. One such product $q\le B$ has at least $(\omega(|P(s)|)-2D)/k$ prime factors, taking $q=1$ when necessary. Thus

$$
2^{\omega(|P(s)|)}
\le 2^{2D}\sum_{\substack{q\mid P(s),\ q\le B\\q\ \mathrm{squarefree}}}
 (2^k)^{\omega(q)}.
$$

Apart from finitely many content primes, $P$ has at most $(\deg P)p^{n-1}$ zeros modulo $p$ by the polynomial grid bound. Increase a fixed constant $C$ to include the exceptional primes. The Chinese remainder theorem and $q\le B$ bound the number of $s$ in the box with $q\mid P(s)$ by $O_f(B^n C^{\omega(q)}/q)$ for squarefree $q$. The resulting Euler product $\prod_{p\le B}(1+2^k C/p)$ is bounded by a fixed power of $\log(2B)$ by Mertens' estimate. This proves (1).

Hölder's inequality for $0<\delta<1$ now bounds the sum of $2^{\delta\omega(|P(s)|)}$ by $O_{f,\delta}(B^n(\log(2B))^{\delta A_f})$. Taking $\delta$ small enough proves the middle line of the table. The result does not remove all logarithmic factors or establish a polynomial dependence on the degree. Its dependence on the two recent S-integral estimates is explicit.
