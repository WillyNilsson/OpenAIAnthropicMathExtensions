# Fixed poles and logarithmic losses on projective slices

Research note, 15 December 2026. ChatGPT performed the mathematical work and writing under Willy Nilsson's direction. This is a written argument. It has no formal or independent human verification or claim of priority.

## Proposed bound in genus zero

Use the hypotheses and coordinates of [the projective note, §1](PROJECTIVE.md). Assume the geometrically integral smooth curve above a general line has genus zero. Then

$$
\#\{x\in f(X(\mathbb Q)):H(x)\le B\}
       \ll_f B^n(\log(2B))^{O_f(1)}. \tag{1}
$$

The implied constants may depend on the entire cover. This has the form asked for in Serre's projective type-II question, reviewed in [Buggenhout et al., §1](https://arxiv.org/pdf/2506.13471). In this genus-zero case the argument needs none of the December arithmetic inputs.

The key is to choose coordinates before counting any rational lifts. A choice of origin depending on a hit could put the height of that hit into the divisor estimate, obstructing an average over the slice parameter.

## 1. An elementary divisor average

Let $P\in\mathbb Z[s_1,\ldots,s_n]$ be fixed and nonzero. Let $\tau(m)$ and $\omega(m)$ count the positive divisors and the distinct prime factors of a positive integer $m$, respectively. For any fixed $a\ge0$, $C\ge1$, and $X\ge2$,

$$
\sum_{\substack{s\in\mathbb Z^n,\ \|s\|_\infty\le X\\P(s)\ne0}}
   \tau(|P(s)|)^a C^{\omega(|P(s)|)}
 \ \ll_{P,a,C} X^n(\log(2X))^{O_{P,a,C}(1)}. \tag{2}
$$

Indeed $2^{\omega(m)}\le\tau(m)$, so it suffices to treat a fixed positive integer power $A$ of $\tau$. The constant polynomial case is immediate. Write $D=\deg P\ge1$. There is an integer $K\ge1$ depending only on $P$ with $|P(s)|\le X^K$ in this box.

For $1\le M\le X^K$, list its prime factors with multiplicity. There are at most $2K$ factors larger than $\sqrt X$. Group the remaining factors greedily, closing each group when its product first reaches $\sqrt X$. Every group product is at most $X$, and there are at most $2K+1$ groups, counting the possible final short group. By submultiplicativity of $\tau$ and taking the largest divisor count of any group, including the empty product one,

$$
\tau(M)^A\le 2^{2KA}
       \sum_{\substack{q\mid M\\q\le X}}\tau(q)^{(2K+1)A}.
$$

Write $J=(2K+1)A$ and let $\rho(q)$ count zeros of $P$ in $(\mathbb Z/q\mathbb Z)^n$. For $q\le X$ the number of vectors in the box reducing to any one residue vector is $O_n((X/q)^n)$. Thus the left side for the power $A$ is at most a constant times

$$
 X^n\sum_{q\le X}\frac{\tau(q)^J\rho(q)}{q^n}
 \ \le\ X^n\prod_{p\le X}
 \left(1+\sum_{h\ge1}(h+1)^J \frac{\rho(p^h)}{p^{hn}}\right). \tag{3}
$$

The inequality uses the Chinese remainder theorem and positivity.

Choose a primitive integral vector on which the degree-$D$ homogeneous part of $P$ is nonzero. Complete it to a unimodular basis. In these coordinates the coefficient of the last variable to power $D$ is a fixed integer $b\ne0$, independent of the other variables. The change is invertible modulo every $q$. Fix a prime $p$ and let $v_p(p)=1$, $u=v_p(b)$. Conditional on any fixed residues of the first $n-1$ coordinates modulo $p^h$, lift them to integers. Factor the resulting univariate polynomial in $\overline{\mathbb Q}_p$ as $b\prod_{j=1}^D(T-\xi_j)$. If $h>u$, a hit requires $v_p(T-\xi_j)\ge(h-u)/D$ for at least one $j$. Two integers satisfying this for the same root agree modulo $p^{\lceil(h-u)/D\rceil}$. The normalized local count therefore satisfies

$$
\frac{\rho(p^h)}{p^{hn}}\le
\begin{cases}
1 & h\le u,\\
D\,p^{-\lceil(h-u)/D\rceil} &h>u.
\end{cases}
$$

For $p\nmid b$, grouping the sum in (3) by $l=\lceil h/D\rceil$ gives an upper bound $D^2\sum_{l\ge1}(Dl+1)^J p^{-l}\ll_{D,J} 1/p$ for the part after one. Each of the finitely many remaining local factors also converges by the same estimate with the fixed shift $u$. Mertens' estimate for the reciprocal-prime sum proves (2). All multiplicities of factors of $P$ are allowed.

**Small exponents.** When only the number of distinct primes enters, a refinement is useful. For every $\epsilon>0$ there is $\eta>0$ depending on $P,\epsilon$ with

$$
\sum_{\substack{\|s\|_\infty\le X,\ s\in\mathbb Z^n\\P(s)\ne0}}
    \exp(\eta\,\omega(|P(s)|))
 \ll_{P,\epsilon} X^n(\log(2X))^\epsilon. \tag{4}
$$

For nonconstant $P$, choose the group product $q$ above with the most distinct prime factors, or $q=1$ if necessary. With $\delta=\exp((2K+1)\eta)-1$ this gives

$$
\exp(\eta\,\omega(M))\le
\exp(2K\eta)(1+\delta)^{\omega(q)}
\le\exp(2K\eta)\sum_{\substack{r\mid M,\ r\le X\\r\ {\rm squarefree}}}
                               \delta^{\omega(r)}.
$$

The same residue count now gives the Euler product
$\prod_{p\le X}(1+\delta\rho(p)/p^n)\ll_{P,\eta}(\log(2X))^{D\delta}$,
since $\rho(p)/p^n\le D/p$ outside the fixed primes dividing $b$. Choose $\eta$ with $D\delta\le\epsilon$. For constant $P$ the conclusion holds for all $\eta>0$.

## 2. A coordinate chosen from the fiber at infinity

Use the fixed rational direction $e$ and the lattice slices $[s:t]$ from [the projective note](PROJECTIVE.md). Over a dense open in the vector parameter $s\in\mathbb A^n$, the compact curves $C_s$ form a smooth projective family. The coordinate $t$ is a degree-$d$ function on them. Its poles are the $d$ distinct points of the fixed finite étale fiber $g^{-1}(e)$, since $t=\infty$ maps to $e$ in every slice. Choose a **single** number field $L$ splitting this fiber. After extending the constants to $L$, choose two different pole sections. The genus-zero generic curve over $L(s)$ has a point, hence is a projective line, with coordinate $z$ sending the chosen sections to zero and infinity.

Spread this isomorphism and its inverse over a nonempty open of the parameter space. We may write

$$
t=F_s(z)/G_s(z),\qquad
F_s(Z)=\sum_{j=0}^d F_j(s)Z^j,\qquad
G_s(Z)=\sum_{j=0}^d G_j(s)Z^j
$$

with fixed coefficient polynomials in $\mathcal O_L[s_1,\ldots,s_n]$ by clearing common denominators. The two poles imply

$$
G_0=G_d=0,\qquad F_0F_d\ne0.
$$

As binary forms of degree $d$ the numerator and denominator have nonzero resultant. Remove its vanishing locus and the zeros of $F_0F_d$. All these restrictions, including the open for spreading the isomorphism, discard at most $O_f(B^{n-1})$ integral vectors $s$ in the box. Indeed each discarded locus lies in the zero set of a fixed nonzero polynomial, and a product over field embeddings gives a rational equation if needed. Counting all their $t$ contributes $O_f(B^n)$.

## 3. Counting generators of divisors

On a remaining slice, a rational lift with finite integral $t$ gives $z\in L^*$. Put $h=[L:\mathbb Q]$. From the equation $F_s(z)-tG_s(z)=0$ and its reversal, both

$$
U=F_d(s)z,\qquad V=F_0(s)/z
$$

are algebraic integers. Indeed multiplying a root of a degree-$d$ integral polynomial by its leading coefficient gives an algebraic integer. Here the leading and constant coefficients are independent of $t$. Thus

$$
UV=F_d(s)F_0(s),\qquad
P(s)=\operatorname{Norm}_{L/\mathbb Q}\big(F_d(s)F_0(s)\big)
      \in\mathbb Z[s_1,\ldots,s_n]\setminus\{0\},
$$

where the norm polynomial is formed by applying every embedding to the coefficients. On these slices $P(s)\ne0$.

The ideal $(U)$ divides $(F_d(s)F_0(s))$. For each rational prime $p$, at most $h$ prime ideals lie above it, and each occurs with exponent at most $v_p(|P(s)|)$ in this latter ideal. Thus at most $\tau(|P(s)|)^h$ ideals can occur.

All archimedean absolute values of $U$, and likewise of $V$, are bounded by $(2B)^{O_f(1)}$. For example, the monic equation for $U$ is obtained by substituting $z=U/F_d(s)$ and multiplying by $F_d(s)^{d-1}$. Its coefficients are polynomially bounded at every embedding, since $s$ and $t$ are in the fixed enlarged box. Apply the usual root bound. Since $U$ is a nonzero algebraic integer, its nonzero integral norm gives reciprocal polynomial lower bounds as well. Two such generators of the same ideal differ by a unit with all logarithmic coordinates $O_f(\log(2B))$. Dirichlet's unit theorem in the fixed field $L$ gives $O_f((\log(2B))^h)$ generators per ideal, including its finite roots of unity.

Each $U$ determines $z$ and hence $t$. We obtain at most

$$
O_f\!\left(\tau(|P(s)|)^h(\log(2B))^h\right)
$$

hits per slice. Summing by (2) with $X$ a fixed multiple of $B$ proves (1).

## Scope

The same argument works if the generic punctured curve has a nonconstant regular unit over a fixed extension of the constant field. In that case the unit and its inverse are integral over $L(s)[t]$ because the punctured curve is finite over the affine line. Clearing denominators in their two monic equations by a single polynomial in $s$ gives two integral multiples whose product depends only on $s$. After removing a proper closed locus of parameters, the unit has bounded degree on each compact curve, so each unit value accounts for only boundedly many points. In positive genus such a unit requires a nonzero principal divisor supported on the poles. The general genus-one case needs a separate argument.
