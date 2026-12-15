# Can quantitative Hilbert irreducibility forget the coefficients?

Research note, 15 December 2026. ChatGPT performed the mathematical work under Willy Nilsson's direction. The result below is a **candidate written deduction** from the two stated inputs. There is no claim of formal verification, independent expert review or priority. Implicit constants in this note are existential.

## Statement

Let $C/\mathbb Q$ be a smooth projective geometrically integral curve of genus $g$, and $f:C\to\mathbb P^1$ a morphism over $\mathbb Q$ of degree $d\ge 2$. For every $N\ge1$ and $a,b\in\mathbb Q$ with $b\ne0$, the proposed bound is

$$
\#\{0\le j<N : a+bj\in f(C(\mathbb Q))\}
\ \ll_{d,g}\ \sqrt N. \tag{1}
$$

There is no height dependence on the map, the curve, the start or the step. The example $f(x)=x^2$ attains this exponent.

One consequence concerns an irreducible polynomial $F\in\mathbb Q[T_1,\ldots,T_r,Y]$ of total degree at most $D$, of positive degree in $Y$. In any product of $r$ rational arithmetic progressions of length $N$ and nonzero step, the number of specializations that lose $Y$-degree, become inseparable, or become reducible over $\mathbb Q$ is

$$
O_{r,D}(N^{r-1/2}). \tag{2}
$$

The same bound covers failure to preserve the generic arithmetic Galois group. The example $Y^2-T_1$ shows sharpness. Both statements extend to number fields with an additional dependence only on their degree, as explained in Section 6. In particular a finite grid depending only on the number of variables and the degree suffices for finding a good specialization, uniformly over polynomials of arbitrarily large height.

## Inputs and strategy

* **U.** For each $g\ge2$ there is an upper bound depending only on $g$ on the number of rational points on every such curve over $\mathbb Q$. This is the degree-one specialization of [Alpöge, anonymous collaborator and Claude, UniformMordellCount, statement in the unofficial mirror](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-08/src/Statements/UniformMordellCount.lean). See also [the source archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
* **V.** The empty-boundary, rational-point case of [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex). On a smooth projective integral variety over $\mathbb Q$ with ample height $h_L$, one has $h_K\le\epsilon h_L+O(1)$ off a proper closed subset, for each positive rational $\epsilon$. The exceptional set can depend on the variety and $\epsilon$.

We take these as inputs. We need neither the magnitude of U nor the effectivity assertion of V. The two inputs need not be logically independent. The proof uses U for two translated copies of a cover. The only cases left are degree two on a rational curve and cubic polynomials. In these cases V applies to varieties parametrizing the map and **forty** simultaneous lifts, with the forty target values varying as base parameters. The central issue is to exclude curves of genus zero or one in those parameter surfaces away from explicit degeneracies.

## 1. Two translated covers

Postcompose by $t\mapsto(t-a)/b$ and work on $I=\{0,\dots,N-1\}$. Write $S=I\cap f(C(\mathbb Q))$. If $g\ge2$ then U suffices. For each nonzero integer $h$ with $|h|<N$ take the fiber product of $f$ and $f-h$. The finite branch sets are disjoint unless $h$ belongs to a set of size at most $(2g+2d-2)^2$, by Riemann–Hurwitz. For a nonexceptional $h$ the normalization of the product is geometrically integral. Indeed, over $\overline{\mathbb Q}$ the intersection of the Galois closures is ramified at most at infinity. Riemann–Hurwitz forbids any nontrivial such cover in characteristic zero. The closures are thus linearly disjoint. At all finite target values at least one factor is étale, so the fiber product there is smooth. Each pair of hits with difference $h$ supplies a rational point on the normalization.

Let $r_\infty$ be the sum of $e_P-1$ above infinity, so $0\le r_\infty\le d-1$. The product has degree $d^2$, finite ramification sum $2d(2g+2d-2-r_\infty)$ and ramification sum at infinity at least $d r_\infty$ by factoring through one projection. Its genus $G$ satisfies

$$
2G-2\ge d(4g+2d-4-r_\infty).
$$

It is also bounded above in terms of $d,g$ by the same calculation with $d^2-1$ for the last ramification contribution. We have $G\ge2$ except possibly when $g=0$ and either $d=2$ or $(d,r_\infty)=(3,2)$. In the good cases U and counting ordered pairs give

$$
|S|^2\le (1+(2g+2d-2)^2)|S|+O_{g,d}(N).
$$

This proves (1) there. When $g=0$ and $S$ is nonempty, $C$ is isomorphic to $\mathbb P^1$ over $\mathbb Q$. If $(d,r_\infty)=(3,2)$ the unique pole is rational, so a change of source coordinate gives a cubic polynomial.

## 2. A height lemma for the remaining families

Consider a fixed morphism $X\to B$ of quasi-projective varieties over $\mathbb Q$ and an open $U\subset X$. Assume every positive-dimensional geometric subvariety of a fiber meeting $U$ is of general type after smooth projective completion, including subvarieties over algebraically closed extensions. For fixed projective embedding heights, V implies

$$
h_X(x)\ll 1+h_B(b),\qquad x\in U(\mathbb Q),\quad b=f(x). \tag{3}
$$

Heights are chosen nonnegative. Here is the argument, adapted to an open locus from the uniform height approach of [Ascher and Javanpeykar](https://nyjm.albany.edu/j/2017/23-80.html). Induct on closed integral subvarieties $W\subset X$ meeting $U$, using the closure of their image as base. Take a smooth projective resolution $Y$ of a graph compactification with morphism $p$ to the projective base closure. It suffices to work on a dense open where the birational map to $W$ is an isomorphism. The generic fiber is smooth in characteristic zero, and each geometric component is birational to a subvariety as in the hypothesis. For an ample divisor $L$ on $Y$, some $mK_Y-L$ therefore has a nonzero section on the generic fiber, since the canonical bundle restricts to its canonical bundle there. This also holds for zero-dimensional generic fiber. Existence descends by base change for sections. Twisting the direct image by a sufficiently high power of a base hyperplane $H$ gives a nonzero global section of $mK_Y-L+k p^*H$.

Away from its zeros, height functoriality and V with $\epsilon=1/(2m)$ give
$h_L\le m h_K+k h_B+O(1)\le h_L/2+k h_B+O(1)$
off a further proper closed subset. The chosen ambient height is bounded above by a multiple of $1+h_L$ on this open. The omitted locus is contained in finitely many proper closed subvarieties of $W$, so induction finishes the proof. In particular (3) bounds the heights of any fixed regular functions or projective coordinates on the open, using their graph embeddings if needed.

We use (3) for the open base of ordered tuples of $m=40$ distinct finite values $t_i$. If they belong to $I$, the base height is $O(\log(2N))$. We may henceforth assume there are at least forty hits. The geometric arguments below apply over any algebraically closed field of characteristic zero.

## 3. Quadratic maps

The double cover has function field $\mathbb Q(t)(\sqrt{P(t)})$, where $P(t)=at^2+bt+c$ has degree one or two and $b^2-4ac\ne0$. Indeed its two geometric branch points are exactly the odd valuations of a defining square class, and all even factors may be removed. Every finite hit therefore makes $P(t)$ a rational square, allowing zero.

For $m$ distinct targets consider the surface in $\mathbb P^{m-1}$ given by

$$
X_i^2=a t_i^2+b t_i+c,\qquad 1\le i\le m,
$$

where $a,b,c$ are recovered as quadratic forms from the first three equations. Squaring the coordinates is a finite map to the evaluation plane, so this is a complete intersection of $m-3$ quadrics. It is smooth since at most two $X_i$ vanish, and the evaluation vectors at any such indices are independent. More explicitly, a dependency among the Jacobian rows before eliminating the three coefficients is supported only at the zero coordinates and annihilates all three evaluation columns. Smoothness and connectedness of a positive-dimensional projective complete intersection give integrality. Adjunction gives $K=(m-6)H$, with $H$ a hyperplane.

Suppose a curve of geometric genus at most one meets $b^2-4ac\ne0$. Write $D>0$ for its hyperplane degree on its normalization. The coefficient map to the plane of binary quadratics has degree $2D$ against a hyperplane. Order the two roots after a cover of degree $e\le2$ of the normalization, choosing one component if already split. The resulting smooth curve has $2g'-2\le4D$ by Riemann–Hurwitz, since any branching lies over the discriminant conic of pullback degree $4D$. The two root maps $\lambda,\mu$ to $\mathbb P^1$ have degrees summing to $2eD$ by the symmetric product map. Choose the larger, say $\lambda$ of degree $q\ge eD$.

Over each $t_i$, the multiplicity in $\lambda^*(t_i)$ is even unless $\mu$ also equals $t_i$. This follows by pulling back the evaluation hyperplane, whose divisor is twice the zero divisor of $X_i$. If $X_i$ vanishes identically then the other root $\mu$ is identically $t_i$, since $\lambda$ varies. In that case all preimages of $t_i$ are already collisions. There are at most $2eD$ distinct collisions by the degree of the diagonal. Thus the ramification of $\lambda$ is at least $(mq-2eD)/2$, whereas Riemann–Hurwitz gives at most $2q+4D$. This is impossible for $m=40$.

By (3) the projective coefficient height is $O(\log(2N))$. Write $P$ up to scalar as a primitive integral polynomial $P_0$ with coefficients of size $(2N)^{O(1)}$. Choose a nonzero hit and let $s$ be the signed squarefree representative of the value of $P_0$ there. At every hit, $s P_0(t)$ is an integer square. This follows by comparing square classes and using the integrality of a rational square root of an integer. Also $|s|\le(2N)^{O(1)}$.

If $P_0(t)=At+B$, then $(s,A)=1$ because $s$ divides one value and $(A,B)=1$. All hits are in a single residue class modulo $|s|$, and on this class $P_0(t)/s$ is a square at each hit. In the progression index this last expression is a primitive integral linear polynomial of slope of absolute value $|A|$. Its nonnegative square roots lie in an interval of length $\le\sqrt{|A|N}$. Modulo $|A|$ they lie in $O_\delta(|A|^\delta)$ classes for each $\delta>0$, by the unit square-root bound at prime powers and the Chinese remainder theorem. There are at most
$O_\delta(|A|^\delta(1+\sqrt{N/|A|}))$
hits. Taking $\delta$ sufficiently small in terms of the absolute polynomial height bound proves (1).

If $sP_0(t)=At^2+Bt+C$ has degree two, the equation is

$$
(2At+B)^2-4A y^2=B^2-4AC\ne0.
$$

All quantities have size at most $(2N)^{O(1)}$. If $A$ is a square, factoring gives $O_\delta(N^\delta)$ possibilities for every $\delta>0$. Otherwise $2At+B+2y\sqrt A$ is an algebraic integer in a quadratic field. Its principal ideal divides the ideal of the nonzero right side, so there are $O_\delta(N^\delta)$ ideal choices by the ordinary divisor bound with bounded field degree. The two conjugate absolute values are bounded above and below by powers of $2N$, using the nonzero integral norm. Each ideal therefore gives $O(\log(2N))$ generators in the range. Indeed imaginary quadratic units have bounded order, and a real quadratic unit of absolute value greater than one is bounded away from one uniformly by its integral trace and norm $\pm1$. This proves (1), even $O_\delta(N^\delta)$ here after shrinking $\delta$.

## 4. Cubic polynomials

Translate the source rationally to write
$f(x)=u x^3+v x+w$, $u\ne0$.
When $v=0$ the projective lift coordinates satisfy $X_i^3=t_i A+B$ in $\mathbb P^{m-1}$ with $A,B$ recovered from two equations. This is a smooth complete-intersection curve of $m-2$ cubics by the same finite-map and Jacobian argument, now with at most one coordinate zero. Its canonical bundle is $(2m-6)H$. Equation (3) bounds the heights of the ratios of the lifts by $O(\log(2N))$. Divide all lifts by one nonzero lift. The resulting rational polynomial on this rescaled source has polynomially bounded coefficients in naive height by interpolation at four of the distinct rational lifts.

Assume $v\ne0$. Write $\lambda^2=-v/(3u)$. Then $f(\lambda X)=u\lambda^3(X^3-3X)+w$. The normalized lifts may live over a quadratic field, so applying (3) directly to those lifts would be unjustified. We instead consider the quotient by simultaneous sign change.

### 4.1. The surface and the quotient

In $\mathbb P^m$ with coordinates $[X_1:\dots:X_m:Z]$, put

$$
X_i^3-3X_i Z^2=t_i A+B,\qquad 1\le i\le m, \tag{4}
$$

where $A,B$ are the homogeneous cubics determined by the first two equations. Write $S$ for the surface, and $Q$ for its quotient by $[X:Z]\mapsto[-X:Z]$. This is a fixed family as the targets vary, for instance by the quotient coordinates $[X_i X_j,Z^2]_{i\le j}$. We work over $AZ\ne0$. The rational original lifts $x_i$ supply a rational point of $Q$ through $X_i=x_i/\lambda$, $Z=1$, since all their products are rational. Here $A=1/(u\lambda^3)\ne0$ and $B=-w/(u\lambda^3)$.

The map $[X:Z]\mapsto[X_i^3-3X_i Z^2,Z^3]$ on $\mathbb P^m$ is finite, since it is base-point free and pulls a hyperplane back to an ample divisor. Thus (4) is a complete intersection of $m-2$ cubics. At $Z=0$ at most one $X_i$ vanishes, and the Jacobian has full rank. On $Z=1$ the only possible singularities have $k\ge3$ critical coordinates $X_i=\pm1$, since any two evaluation rows $(t_i,1)$ are independent. Some two have the same critical value, forcing $A=0$, so all critical coordinates have the same sign and $B=\pm2$. These are isolated points. The complete intersection is normal by the codimension-one smoothness and Cohen–Macaulay criteria, hence integral by connectedness.

At such a point the noncritical coordinates can be eliminated in completed local rings. Subtract the common critical value. In a local variable around each critical coordinate the left side minus that value is a square times a unit. Absorbing the square root of the unit gives a cone $z_i^2=t_i A+(B-B_0)$ on the $k$ critical indices. Its projectivization after eliminating $A,B-B_0$ is a smooth intersection of $k-2$ quadrics in $\mathbb P^{k-1}$, by the same Jacobian calculation with at most one zero coordinate. One blow-up resolves this vertex. The discrepancy is $(k-1)-2(k-2)=3-k$ by adjunction in the blown-up $k$-space. The section $A$ vanishes to order at least two there.


Blow up these vertices and also the smooth origin $X=0$, calling the resulting smooth surface $\widetilde S$. The vertices occur in exchanged pairs. The fixed loci are the divisor at infinity and the exceptional curve $E_0$ over the origin, since the action on the tangent space at the origin is minus the identity. Both are smooth and disjoint. The quotient $\widetilde Q$ is smooth, by local reflection coordinates along the fixed curves. Adjunction on $S$ gives $K_S=(2m-7)H$. Subtracting the ramification divisor $H+E_0$ on $\widetilde S$ cancels the discrepancy $+E_0$ of the ordinary smooth blow-up. With $H$ now denoting the pulled-back hyperplane,

$$
\pi^*K_{\widetilde Q}\sim (2m-8)H-\sum_p(k_p-3)E_p
$$

for the quotient map $\pi$, summing over the vertices. For $l=\lceil(m-3)/2\rceil$, the divisor $3lH-\sum_p(k_p-3)E_p$ is effective by the section $A^l$. Since $2m-8-3l>0$, the displayed canonical pullback is big. Bigness descends through a finite surjective morphism, so $Q$ is of general type.

### 4.2. Curves on the open quotient

Suppose a curve of geometric genus at most one on $Q$ meets $AZ\ne0$. Normalize an irreducible component of its inverse image on $S$ to obtain $T$, and let $D>0$ denote the hyperplane degree there. The map to the normalized quotient curve has degree one or two. In degree two it can ramify only over fixed points upstairs, since the nontrivial automorphism acts on this component. There are at most $D$ points over infinity, and at most $D$ above the origin, by using any $X_i$ not identically zero for the latter. Thus $2g(T)-2\le2D$.

Consider the two functions

$$
\phi_\pm=(B\pm2Z^3)/A.
$$

Before cancellation these are pencils of degree $3D$ on $T$. Their common-zero divisors with $A$ have disjoint support, since $A=B=Z=0$ is impossible on $S$. The two cancellation degrees thus sum to at most $3D$. Choose the sign with smaller cancellation degree $e\le3D/2$. This gives a nonconstant morphism $\phi$ of degree $3D-e$ with ramification at most $8D$ by Riemann–Hurwitz.

In the fiber over $-t_i$ the uncancelled numerator is

$$
B+t_i A\pm2Z^3=(X_i\mp Z)^2(X_i\pm2Z).
$$

The double factor alone would contribute at least $D$ ramification per index before cancellation, interpreted as the sum of multiplicities minus one at each zero. More precisely, at a point let $w_i$ be the vanishing order of $X_i\mp Z$ and $c$ the multiplicity in the cancellation divisor. If $c=0$ the contribution is at least $w_i$. When $c>0$ and the point has no residual zero for this index, $2w_i\le c$. When $c>0$ and there is a residual zero, the contribution is at least $w_i-c$ by the multiplicity formula. At most one index has such a residual zero since the $t_i$ are distinct. Summing over all points and indices gives the lower bound

$$
mD-\tfrac m2 e-e\ \ge\ (m/4-3/2)D=8.5D.
$$

This contradicts $8D$. Hence every positive-dimensional geometric subvariety of $Q$ meeting this open is of general type.

### 4.3. Returning to rational cubic coefficients

By (3) the projective quotient coordinates have height $O(\log(2N))$. On a chart $X_j\ne0$, all ratios $X_i/X_j=(X_i X_j)/(X_j^2)$ are rational of naive height at most $(2N)^{O(1)}$. These are exactly the original lift ratios $x_i/x_j$. Interpolation at four of the distinct ratios now gives a rational cubic $f(x_j x)$ of coefficient heights at most $(2N)^{O(1)}$ with unchanged image on $\mathbb Q$. This also explains the interpolation step for $v=0$.

For completeness, write the resulting cubic as $P(x)/q$ with integral coefficients and positive integer denominator, all polynomially bounded in $2N$. A rational solution to $P(x)=qn$ for integral $n$ has denominator dividing the absolute leading coefficient $L$ of $P$. Substitute $x=z/L$ and reduce the common content of numerator and denominator. We must count integers $z$ with

$$
|R(z)|\le N M,\qquad R(z)\equiv0\pmod M,\qquad M\le (2N)^{O(1)}
$$

for an integral cubic $R$ primitive jointly with its positive denominator $M$. The real inequality confines $z$ to at most three intervals of length $\le2(NM)^{1/3}$, by factoring over $\mathbb C$ and using that the absolute leading coefficient is at least one.

For $p^k\parallel M$ the $p$-adic Gauss norm of $R$ is one. Factor over $\overline{\mathbb Q}_p$. By multiplicativity of the Gauss norm, for integral $z$ the factors from roots of absolute value greater than one cancel the absolute value of the leading coefficient. Thus $|R(z)|_p\le p^{-k}$ requires proximity within $p^{-k/3}$ to one of at most three integral roots in the algebraic closure. Each such ball meets the integers in at most one class modulo $p^{\lceil k/3\rceil}$. The Chinese remainder theorem then gives at most $3^{\omega(M)}$ classes of modulus at least $M^{1/3}$, where $\omega(M)$ counts distinct prime divisors. We obtain $O_\delta(N^{1/3+\delta})$ hits for every $\delta>0$. This completes (1).

## 5. From curves to polynomials in any number of parameters

We give details to ensure that no coefficient dependence reenters through specialization.

**Root bound.** For an irreducible polynomial $P(\mathbf T,Y)$ of total degree at most $D$ over $\mathbb Q$ with $Y$-degree at least two, the number of grid parameters where $P$ has a rational root is $O_{r,D}(N^{r-1/2})$. The same bound includes all parameters where its leading coefficient vanishes. We may make $P$ monic by the usual scaling $a^{n-1}P(\mathbf T,Y/a)$ where $a$ is the leading coefficient and $n$ the $Y$-degree, losing only $O_{r,D}(N^{r-1})$ grid points by the polynomial zero bound. Degree costs in what follows are bounded functions of $r,D$.

For $r=1$ the normalization of the projective plane curve has genus bounded by the plane genus formula. Away from the finitely many discriminant zeros each rational root yields a rational point on this normalization. If the curve is not geometrically integral it has no smooth rational point, since the geometric components are transitively permuted. Otherwise (1) applies.

For the induction step write $\mathbf T=(\mathbf s,t)$ and factor the monic $P$ over $\overline{\mathbb Q(\mathbf s)}[t,Y]$ into distinct monic absolutely irreducible factors $P_1,\ldots,P_k$. They are permuted transitively by Galois, by irreducibility. When $k=1$, all but $O_{r,D}(N^{r-2})$ base choices give an absolutely irreducible bivariate polynomial of unchanged degree. Indeed homogenize in $t,Y$, remove the degree-drop locus and use the closed reducible-form locus, the finite union of projective multiplication images for each degree split. That fixed locus has defining equations of bounded degree for each fixed polynomial degree. At least one of the equations is nonzero at the generic point. Counting the bad base choices and applying the one-variable result to the remaining slices proves the bound.

Suppose $k>1$ and write $c_j$ for the coefficient list of $P_j$ in $t,Y$, padding by zeros. The polynomial

$$
\mathcal R(W,\mathbf u)=\prod_j(W-\mathbf u\cdot c_j)
$$

has coefficients in $\mathbb Q[\mathbf s]$ of bounded degree. To see integrality, evaluate $t$ at enough distinct rational constants to interpolate every coefficient. Each specialized factor is monic in $Y$ with roots among those of the corresponding monic $P$, so the coefficients are integral over $\mathbb Q[\mathbf s]$. Interpolation preserves this. Galois invariance and integral closure prove the assertion about the ring. For degree control extend the valuation at total-degree infinity, normalized by $v(f)=-\deg f$ on nonzero polynomials in $\mathbf s$. Roots of each evaluated monic $P$ have pole order at most its total degree by its equation. Taking products of at most $n$ roots, interpolating and multiplying at most $k$ coefficient lists gives a bound in terms of the original degrees.

Choose rational $\mathbf u_0$ separating the generic lists. Then $\mathcal R(W,\mathbf u_0)$ is irreducible over $\mathbb Q(\mathbf s)$ of $W$-degree $k\ge2$ by transitivity. For a rational specialization of $\mathbf s$, the coefficient lists specialize after choosing a place in their finite integral extension, by lying over. Their multiset is Galois stable by the full polynomial $\mathcal R(W,\mathbf u)$ and uniqueness of factorization. Away from the discriminant of $P$ in $Y$ at $(\mathbf s,t)$, a rational root lies on a unique specialized factor. Galois must fix that factor's list, so $\mathcal R(W,\mathbf u_0)$ has a rational root at $\mathbf s$. The induction hypothesis on $r-1$ variables, multiplied by $N$ choices of $t$, gives the required bound. The discarded discriminant locus contributes $O_{r,D}(N^{r-1})$.

**Galois bound.** Apply monic scaling to $F$ and discard leading and discriminant zeros as above. Write $\alpha_1,\ldots,\alpha_n$ for its generic roots and $G\le S_n$ for their arithmetic Galois group. The following explicit resolvent argument avoids any assumption that constants in a qualitative thin-set description are uniform.

For every subgroup $H\le S_n$ encode each right-translation orbit of ordered root tuples under $H$ by the coefficient list of

$$
\prod_{\sigma\in H}\left(W-\sum_i u_i\alpha_{\tau\sigma(i)}\right),\qquad \tau H\in S_n/H.
$$

These lists are distinct by factorization for distinct roots. Use a rational linear functional separating the generic lists and form a monic polynomial with the resulting scalar values as roots. This polynomial is symmetric in the $\alpha_i$, hence has coefficients in $\mathbb Q[\mathbf T]$ of bounded degree by symmetric polynomials. Its irreducible factors are monic with polynomial coefficients by integrality, and degrees bounded by the total degree of the product. Discard its discriminant locus for each $H$, including the trivial subgroup. There are only boundedly many such polynomials.

To compare generic and specialized orbits, specialize the ordered generic roots in a common finite integral extension as above. For $H=1$, the irreducible factor belonging to the orbit of the identity tuple has exactly the specialized scalar labels of that $G$-orbit as roots. Distinctness of labels forces every specialized Galois permutation to belong to $G$. Denote the resulting subgroup by $J$. If $J$ is proper, take $H=J$. The label of the identity coset is now rational. Its generic irreducible factor had degree $[G:J]\ge2$. The root bound applied to all such factors proves (2) and the asserted Galois-group statement. When $n=1$, only leading-coefficient loss is relevant.

## 6. Number fields by restriction of scalars

Let $K$ be a number field of degree $l$. Allow $C,f,a,b$ in (1) to be defined over $K$ and count the same integer indices $j$. After normalizing the progression, remove from the affine line the finite branch values of all $l$ conjugates of $f$. This is a Galois-stable set of at most $l(2g+2d-2)$ points. On the remaining open $V/\mathbb Q$ the cover restricts to a finite étale map $C^\circ\to V_K$. Form

$$
W=V\times_{\operatorname{Res}_{K/\mathbb Q}V_K}
                \operatorname{Res}_{K/\mathbb Q}C^\circ.
$$

Here the first map is induced by scalar extension. A $K$-rational lift of a rational index in $V$ is exactly a $\mathbb Q$-rational point of $W$ above it. Geometrically $W$ is the product over $V$ of the conjugate covers, finite étale of degree $d^l$. Every geometric component is surjective onto $V$ and dominates each conjugate curve since its image there is dense by dimension. Its degree over $V$ is thus between $d$ and $d^l$. The smooth completion has genus bounded in terms of $l,d,g$ by Riemann–Hurwitz, since only the removed points and infinity can ramify.

A rational point belongs to a unique geometric component because $W$ is smooth. This component is Galois-stable and descends to $\mathbb Q$. Apply (1) over $\mathbb Q$ to the smooth completions of all such components and restore the removed indices. This proves (1) with constant depending only on $l,d,g$, without discriminant dependence. The argument does not require the conjugate covers to be independent.

For (2) over $K$ use this new curve bound in the one-parameter base case of Section 5, and run the same induction and resolvent argument over $K$. Linear separation, interpolation and the grid zero bound only require an infinite field, and all degree controls are unchanged. The implicit constant now depends on $l,r,D$.

## Scope and comparison

* Paredes and Sasyk, [*Effective Hilbert's irreducibility theorem for global fields*](https://iam.conicet.gov.ar/wp-content/uploads/sites/222/2025/04/614.pdf), give quantitative results with explicit height dependence. The proposed distinction here is uniformity in all coefficient heights at fixed degrees over $\mathbb Q$. A priority claim requires a broader comparison.
* The linear square case also follows from the reported abc-based argument of Kravatskiy, [*Rudin's Conjecture on Squares in Arithmetic Progressions from the abc Conjecture*](https://arxiv.org/abs/2611.37753). It is included to show how the same surface handles both quadratic branch configurations.
* The height argument uses V on a **fixed** total space with target coordinates in the base. Applying V independently at each tuple would give no uniform constant. Likewise the varying quadratic extension in the cubic normalization cannot simply be ignored.
* The argument gives no usable numerical grid size. Its extension to varying base number fields requires a bound on the field degree. The main review targets are the open-locus height descent, the cubic resolution and quotient, and specialization of the resolvents. A direct search for failures should include maps with unbounded coefficients and rational inputs with large denominators.
