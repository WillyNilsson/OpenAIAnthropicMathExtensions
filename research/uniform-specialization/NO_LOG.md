# Removing the logarithm on elliptic slices

Research note, 15 December 2026. ChatGPT performed the mathematical work under Willy Nilsson's direction. This is a proposed written argument conditional on the arithmetic inputs below. It has no formal or independent human verification or claim of priority.

## Proposed improvement

In the setting of [the projective note](PROJECTIVE.md), suppose the smooth general line section has genus one. Then the proposed estimate is $N_f(B)\ll_f B^n$. We give a separate route from [the S-integral argument](SERRE.md). The inputs are [OpenAI's bounded-degree truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex), the small-model subpolynomial bound of [the projective note, Section 3](PROJECTIVE.md) on exceptional slices, and in one case [the proposed uniform Hilbert bound, Sections 5–6](UNIFORM_HILBERT.md). We use the Hesse fiber-power construction of [Abramovich](https://arxiv.org/abs/alg-geom/9505038) as developed for truncated heights by [Goel, Sections 3–5](https://hexagonmath.org/pdf/2612.01636v1). The argument below uses the geometry and does not require Goel's counting conclusions.

Use the fixed number field $K$, pole as origin and smooth family over $\mathcal O_K[s,1/P(s)]$ of [the S-integral note](SERRE.md). The vector $s$ ranges over a box of size $O_f(B)$ in $\mathbb Z^n$. We may enlarge the fixed nonzero $P\in\mathbb Z[s]$, charging its zeros trivially. All hits lift to $K$-points avoiding the origin over primes away from $P(s)$. Every slice has $O_{f,\epsilon}(B^\epsilon)$ eligible rational lifts by the projective note. Hence it suffices to obtain a bounded number on all but $O_f(B^{n-c})$ slices for some fixed $c>0$, or to bound the sum directly.

## 1. Cost of a whole tuple

Two fixed algebraic changes of model will be used. Each is defined over a finite extension of $K(s)$ independent of the number $m$ of points we later consider. Shrink the parameter open so that the extension spreads to a finite étale cover and the isomorphism of pointed elliptic curves spreads over it, including away from the enlarged fixed $P$. This is possible by normalization, generic étaleness in characteristic zero and spreading the maps and their inverses. For each $s$, choose one point of this finite cover over $s$ with residue field $L_s$. Its degree is bounded independently of $m,B,s$, and the extension is unramified outside primes dividing $P(s)$ and a fixed set. After specialization, properness of the finite cover gives the same model comparison at all other places. Thus

$$
\frac{\log|\operatorname{Disc}(L_s)|}{[L_s:\mathbb Q]}
 +\sum_{p\mid P(s)}\log p \le C_f\log(2B). \tag{1}
$$

Indeed the local discriminant exponent is bounded in bounded degree, and $|P(s)|$ is polynomially bounded. The estimate also controls the normalized discriminant of every subfield.

All coordinates of any tuple of transformed lifts lie in the same $L_s$. In the truncated counting function for the union of the zero sections on a product, a place of contact is counted just once, including at a crossing. Thus (1) bounds the discriminant and contact contribution for the entire tuple by $C_f\log(2B)$ with $C_f$ independent of $m$. In this statement and below there can be an additive $O_{f,m}(1)$ for changes of fixed models. Additional fixed excluded primes depending on $m$ contribute at most such a constant.

## 2. Nonconstant $j$

Suppose $j(s)$ is nonconstant. With $L=\log(2B)$, fix a sufficiently small positive $\gamma$ depending only on $K$. There are $O_f(B^{n-c})$ vectors with $h(j(s))<\gamma L$ for some $c>0$. Indeed the number of possible values in $K$ is $O_K(\exp(C_K\gamma L))$ by the elementary bounded-degree height count, and each fixed value cuts out a nonzero polynomial of bounded degree with $O_f(B^{n-1})$ grid zeros.

Over a fixed finite extension of $K(s)$ put the family into the Hesse form
$x^3+y^3+z^3=3bxyz$ with origin $[1:-1:0]$. The Hesse $j$-map is nonconstant of degree twelve, so $h(b)\ge h(j(s))/12-O(1)$. Use the construction of Section 1 with the parameter $b$ avoiding the singular fibers at all places outside $P(s)$, by extending the map to the open smooth parameter line before specialization.

For clarity, let $X_m$ be the $m$-fold fiber product of the Hesse surface over its parameter line, and take as boundary the reduced union of all zero sections and the four singular fibers. On a log resolution isomorphic off the boundary the log canonical divisor dominates

$$
(m+2)F+\sum_{i=1}^m O_i,
$$

pulled back from $X_m$, where $F$ denotes a base fiber and $O_i$ the respective zero sections. This is [Goel, Lemmas 4.1–4.3, especially equation (4.6)](https://hexagonmath.org/pdf/2612.01636v1). The relative dualizing line of the Hesse surface is a base fiber, so the canonical class before the boundary is $(m-2)F$. At multiple nodes the local equations are $x_i y_i=u$ with common base parameter $u$. The logarithmic residue form uses $du/u$ and the $dx_i/x_i$ along the nodal factors, with ordinary or logarithmic coordinates in the other factors. It has at most logarithmic poles on resolution. This explains why one boundary copy of each singular fiber suffices.

Apply Theorem A with an ample height from the original product pulled back to the resolution, which is big. Use the zero-contact and cusp exclusions and (1). Taking nonnegative coordinate heights in a fixed product embedding, we get off a proper exceptional locus

$$
(m+2)h(b)\le C_f L+\epsilon h_{\rm prod}+O_{f,m,\epsilon}(1). \tag{2}
$$

Here heights of the effective zero divisors are bounded below off their supports. The auxiliary height on these tuples satisfies $h_{\rm prod}\le C_{f,m} L$. All original lifts have height $O_f(L)$ on a fixed projective embedding as in Section 2 of the projective note. Parameters on the finite cover have the same height bound by integrality on finitely many affine charts, and the transformed coordinates satisfy it by the fixed formulas. This argument allows the auxiliary constant to depend on $m$.

Choose $m$ first so $(m+2)\gamma/12>C_f+2$, then rational $\epsilon>0$ so $\epsilon C_{f,m}<1$. For sufficiently large $B$ every tuple from a slice with $h(j(s))\ge\gamma L$ must lie in the proper exceptional locus. Its image has proper intersection with the fiber product of the smooth elliptic curve over all but finitely many base values, by the dimension of the generic fiber. The finitely many exceptional base values have bounded $j$-height, already excluded for large $B$.

A proper closed subset of a product of $m$ smooth curves of fixed degree, cut out by fixed bounded-degree equations, cannot contain $A^m$ for arbitrarily large finite subsets $A$ of the curve. Use one equation not identically zero on the product, specialize all but one coordinate and apply Bézout, repeating for each coordinate. This gives a bound independent of the good parameter. Apply it to the full Cartesian power of the lifted points. Thus these slices contribute $O_f(B^n)$.


## 3. Constant $j$ and geometrically varying twist

Enlarge the fixed field $K$ if needed. With a fixed short model $E_0/K$, an isomorphism to it is obtained by

$$
(x,y)\longmapsto (x',y')=(x/w^2,y/w^3),\qquad w^k=\xi(s),
$$

where $k=2,4,6$ and $\xi\in K(s)^\times$. Indeed for $j=1728$ use the ratio of the linear coefficients and $k=4$, for $j=0$ the ratio of the constant coefficients and $k=6$. Otherwise if the coefficient ratios are $a,b$, then $a^3=b^2$ and $\xi=b/a$ works for $k=2$. Use Section 1 with this isomorphism.

First assume $\xi$ is not a $k$th power over $\overline K(s)$. We show that outside a power-saving set of vectors, every transformed lift except a fixed bounded number has

$$
h_{O}(P')\ge\gamma L \tag{3}
$$

for a sufficiently small fixed $\gamma>0$. Here $h_O$ is a height for the origin on $E_0$, chosen from its plane cubic embedding with the flex at the origin by dividing the projective height by three. Ignore points with $x'y'=0$ and the origin. If (3) fails then $c=(y'/x')^k$ belongs to $K^\times$ and $h(c)\le 3k\gamma L+O_f(1)$. Moreover $c\,\xi(s)=(y/x)^k$ is a $k$th power in $K$. Write $\xi=A/D$ over $K[s]$. For each of the $O_f(\exp(C_f\gamma L))$ possible $c$, the polynomial

$$
D(s)Z^k-c A(s)
$$

has no factor linear in $Z$ over $K(s)$, by the assumption on $\xi$. Factor over $K[s,Z]$, removing common content first. Each factor of positive $Z$-degree has degree at least two and total degree bounded independently of $c$. The root estimate of [the Hilbert note, Sections 5 and 6](UNIFORM_HILBERT.md), with integer progression coordinates inside $K$, gives $O_f(B^{n-1/2})$ vectors per $c$, including any discarded leading zeros. Choosing $\gamma$ small proves the assertion.

On $E_0^m$ the canonical bundle is trivial, and the sum of the coordinate origin divisors is ample with simple normal crossings. Apply Theorem A with this same sum as auxiliary divisor and $\epsilon=1/2$. By (1), off a proper exceptional locus,

$$
\tfrac12\sum_i h_O(P_i')\le C_f L+O_{f,m}(1).
$$

The base field of the theorem may be taken to be the fixed $K$, and all the tuple fields are contained in $L_s$. Choose $m>2(C_f+1)/\gamma$. All tuples from the remaining lifts then lie in the proper exceptional locus for large $B$. The same product grid argument bounds their number on each slice. The power-saving exceptional vectors use the projective note's small-model estimate as before.

## 4. Geometrically constant twist

Finally suppose $\xi$ is a $k$th power over $\overline K(s)$. Enlarging $K$ by finitely many constants gives an isomorphism to a fixed elliptic curve over $K(s)$. Spread as in Section 1. The transformed points now belong to $E_0(K)$, have $h_O(P')\ll_f L$ and can meet the origin only over primes dividing $P(s)$, allowing a fixed finite set which can be included in $P$.

For a fixed $Q\in E_0(K)$ other than the origin let $q(Q)$ be the squarefree product of rational primes below the places of good reduction where $Q$ meets the origin, omitting a fixed finite set. Theorem A on the curve with boundary the origin, auxiliary divisor the origin and $\epsilon=1/2$ gives

$$
\log q(Q)\ge \tfrac12 h_O(Q)-O_f(1).
$$

Indeed the normalized truncated count is at most the logarithm of this product up to a fixed constant. The finitely many exceptional points can be absorbed in that constant. If $Q$ occurs on a slice, then $q(Q)\mid P(s)$.

For squarefree $q\le B$ the grid and Chinese remainder estimates in [the S-integral note](SERRE.md) bound the number of such vectors by $O_f(B^n q^{-1/2})$, using $C^{\omega(q)}\ll_C q^{1/2}$. For $q>B$ a prime divisor $p>\sqrt B$ gives at most $O_f(B^{n-1/2})$ vectors. When $p\le B$ this follows by counting residues and when $p>B$ by applying the grid bound directly modulo $p$ to a bounded partition of the box into intervals of length at most $p$. We may take $B$ large enough to avoid content primes here. If all prime divisors are at most $\sqrt B$, a greedy subproduct in $[\sqrt B,B]$ gives $O_f(B^{n-1/4})$ vectors.

By Mordell–Weil and the height comparison on the fixed elliptic curve, there are $O_f((1+T)^{O_f(1)})$ points of $h_O\le T$. Consequently $\sum_Q q(Q)^{-1/2}<\infty$ by the exponential height bound. Summing over $q(Q)\le B$ therefore costs $O_f(B^n)$, and the terms with $q(Q)>B$ cost $O_f(B^{n-1/4}L^{O_f(1)})$. This completes all cases.

## Scope of the improvement

This is a fixed-cover argument over $\mathbb Q$. In the varying-twist case the coefficient-uniform version of the Hilbert root bound is useful because the coefficient $c$ varies with $B$. In the nonconstant $j$ case the order of quantifiers in (2) is essential. The contact and discriminant coefficient must be independent of the product dimension. The auxiliary-height coefficient and the additive constant need not be. No numerical threshold or uniform dependence on the original cover is claimed.


## Alternative for the varying twist using the large sieve

The use of the uniform Hilbert root estimate can be avoided here. The following alternative costs a logarithm on the exceptional slices, harmless for the power saving. It also applies to the integral-basis boxes of [NUMBER_FIELDS.md](NUMBER_FIELDS.md).

Some irreducible factor of the numerator or denominator of $\xi$ over the algebraic closure has exponent not divisible by $k$, and depends on a coordinate, say $s_1$. Regard $\xi$ as a rational function of $s_1$ over the other variables. After omitting the zeros of finitely many fixed leading coefficients, discriminants and pairwise resultants of its distinct squarefree factors, a zero or pole of that multiplicity survives. One can perform this factorization over a fixed finite extension. Clear denominators there and use norms for all exclusions. If $s_i$ range over boxes in the integers of a number field, vary one ordinary integer coordinate of $s_1$ in a fixed integral basis and freeze the rest. The substitution in $s_1$ is an invertible affine map, and its coefficient is a fixed nonzero algebraic number. The exceptional frozen parameters cost a power saving by the grid bound.

For each remaining specialization and each small $c$, take rational primes $p\le\sqrt B$ splitting completely in a fixed Galois field containing these coefficients and the $k$th roots of unity. Discard primes dividing $k$, the fixed denominators, the specialized nonzero conditions above, or any numerator or denominator of $c$. All varying exclusions involve norms of total logarithmic size $O_f(\log(2B))$ by polynomial growth and the small height of $c$. Chebotarev for a fixed field therefore leaves $\gg_f\sqrt B/\log(2B)$ such primes, even after omitting a fixed initial interval.

Choose one degree-one place above each prime. The specialized rational function $c\xi$ over $\mathbb F_p$ still has a zero or pole of order not divisible by $k$. The Weil bound for a multiplicative character of order $k$ gives a complete sum $O_f(\sqrt p)$ away from the bounded number of zeros and poles. The real part is one at each nonzero $k$th power and at least minus one elsewhere. Thus the original integers giving $k$th powers occupy at most $p/2+O_f(\sqrt p)$ residue classes, allowing all zeros and poles. For sufficiently large primes this is at most $3p/4$. The ordinary one-dimensional large sieve now bounds their number in an interval of length $O_f(B)$ by $O_f(\sqrt B\log(2B))$. Indeed the variance of residue counts for a set of size $M$ missing a quarter of the residues is at least $M^2/(3p)$ by Cauchy–Schwarz. Parseval and the additive large sieve over the distinct fractions of prime denominator at most $\sqrt B$ give $\sum_p M^2/3\ll_f BM$. Summing over the other coordinates and the possible small $c$ leaves the required power saving. This argument uses only the fixed family and permits the factor $c$ to vary with the box.
