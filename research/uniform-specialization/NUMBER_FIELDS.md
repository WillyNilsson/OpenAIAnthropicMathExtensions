# Which projective covers can cost a logarithm?

Research note, 15 December 2026. ChatGPT performed the work under Willy Nilsson's direction. This synthesis is a proposed proof. The elliptic argument in particular requires specialist review. The more direct [polylogarithmic result](SERRE.md) can be assessed without that refinement.

## Bound

Fix a number field $k$ of degree $D$ and a dominant generically finite morphism $f:X\to\mathbb P^n_k$ of degree $d\ge2$ with integral source. Use absolute multiplicative height $B\ge2$ and set $T=B^D$. The proposed general bound is
$$
 N_f(B)\ll_{k,f} T^n\log(2T).
$$
For $n\ge2$, **only a quadratic cover with general line section of geometric genus zero can require the logarithm**. More precisely, off a fixed closed exceptional set this remaining case is projection from a quadric. The example of [SHARP.md](SHARP.md) attains the logarithm over $\mathbb Q$. This does not assert such growth for every quadric.

The reduction to a finite étale open and smooth integral line sections is [PROJECTIVE.md, §1](PROJECTIVE.md), with the number-field conventions in [AFFINE.md](AFFINE.md). If the open source is geometrically reducible only the excluded target set contributes. Dimension one follows as in [SHARP.md](SHARP.md), using $O_k(U^2)$ rational points of **relative** height at most $U$ on a line by the balanced box argument. The cases $g\ge2$ and $g=0,d\ge3$ follow respectively from the bounded-degree uniform Mordell input and the classical minimal-degree argument in [MINIMAL_DEGREE.md](MINIMAL_DEGREE.md). We supply the changes to the remaining proofs here.

## Genus one

Use [NO_LOG.md](NO_LOG.md), keeping $B$ as absolute height. Work in a fixed integral basis for $s\in\mathcal O_k^n$, with $nD$ integer variables in a box of side $O_f(B)$. Take norms of all excluded denominators to get one nonzero polynomial in those variables as in [AFFINE.md](AFFINE.md). The pole field $K$ in the proof is a fixed extension of $k$. The bounded-degree field extensions, truncated contribution of a whole product of lifts, Hesse inequalities and grid arguments are unchanged. Here are the counting details.

* For exceptional slices use [Goel's good-place estimate as in SERRE.md](SERRE.md). Each slice has $O_{f,k,\epsilon}(B^\epsilon)$ eligible lifts since its fixed norm polynomial has size at most $(2B)^{O_f(1)}$ and the number of primes is bounded by the logarithm divided by $\log 2$. The good family here is the one before the Hesse or twisting change of model.
* Each fixed value of a nonconstant $j$ contributes $O_f(B^{D(n-1)})$ parameter vectors by the grid bound. Small $j$ therefore still gives a power saving for small enough $\gamma$.
* For a nonconstant geometric twist class and a fixed small $c$, the root test in the twisting argument can use the uniform Hilbert estimate directly. Freeze all but one integral basis coordinate in each $s_i$. The remaining $n$ coordinates range in progressions of length $O_f(B)$ inside $K$. Their substitutions are invertible affine changes of variables over $K$, so no factor becomes linear over the rational function field in the new variables. Alternatively vary one coordinate and apply the large sieve in the appendix to [NO_LOG.md](NO_LOG.md). For the first approach apply [UNIFORM_HILBERT.md, §§5–6](UNIFORM_HILBERT.md) uniformly and sum over the frozen coordinates to obtain $O_f(B^{nD-1/2})$ per $c$. The height count for $c$ is over a fixed field.
* In the constant case, use the norm polynomial on $nD$ integer coordinates in the squarefree divisor estimates. A single prime greater than $B$ allows the same grid estimate after a bounded partition. The fixed elliptic curve over $K$ still has only polynomially many points in a logarithmic height ball. The result is $O_{f,k}(B^{nD})$ in this case as well.

## Quadric cone counts in a balanced box

The squarefree branch and Riemann–Hurwitz argument of [SHARP.md](SHARP.md) works over $k$. Choose representatives as in [AFFINE.md](AFFINE.md), clear fixed denominators, and use that a square root in $k$ of an algebraic integer is integral. After the same rational splitting over $k$ it suffices to count $uv=Q(z)$ in $\mathcal O_k$, with every conjugate of each variable bounded by $X\asymp_f B$ and $Q$ a nonzero fixed integral diagonal quadratic form in $n$ variables. The $u=0$ term is $O_f(X^{Dn})$.

For an ideal $\mathfrak a\ne0$, let $m=N\mathfrak a$ and put $R(\mathfrak a)=\rho(\mathfrak a)/m^{n-1}$, using the number of zeros of $Q$ modulo that ideal. Then
$$
 \sum_{N\mathfrak a\le V}R(\mathfrak a)\ll_{k,Q} V\log(2V).
$$
In rank one use $\mathfrak a=\mathfrak b^2\mathfrak c$ with $\mathfrak c$ squarefree and $R\ll_Q N\mathfrak b$. In higher rank the binary local argument of [SHARP.md](SHARP.md) works over every completion with prime norm in place of $p$. At the finitely many bad places the number of unit square roots modulo any prime power is bounded in the fixed field. Indeed the kernel of squaring consists of units congruent to one of $\pm1$ modulo the prime power with exponent diminished by the valuation of 2, by factoring the difference of squares. This gives $R(\mathfrak a)\ll_{k,Q}\tau(\mathfrak a)$. In both ranks the claimed sum follows by convolution and partial summation using $O_k(V)$ integral ideals of norm at most $V$. The latter estimate follows also by choosing balanced generators for principal multiples in finitely many ideal classes.

Fix $u\ne0$ and take $\mathfrak a=(u)$, $m=|N_{k/\mathbb Q}u|$. A residue class modulo $\mathfrak a$ contributes at most
$$
 O_k\left(1+\prod_{\nu\mid\infty}R_\nu^{d_\nu}/m\right)
$$
elements in a product of translated intervals or disks of radii $R_\nu$, with local degrees $d_\nu$. For a proof, partition into boxes of diameter in each real dimension at most a common fraction of the corresponding radius, choosing the fraction $c_k\min(1,(m/\prod R_\nu^{d_\nu})^{1/D})$. The norm of the difference of two distinct elements in one box would be less than $m$ for small enough $c_k$.

The last $n-1$ coordinates therefore cost $O_k((X^D/m)^{n-1})$ per residue vector. For the first coordinate, $|Q(z)|_\nu\le X|\nu(u)|$ confines it to the union of two disks or intervals of radii $O_Q(\sqrt{X|\nu(u)|})$ at each embedding. Factor the quadratic over $\mathbb C$ and use the nearer root. Since $m\le X^D$, the cost is $O_{k,Q}((X^D/m)^{1/2})$. The value of $v$ is forced. Thus the bound for this $u$ is
$$
 O_{k,Q}\big((X^D)^{n-1/2} R((u))m^{-1/2}\big).
$$
In a shell $2^{-j-1} X^D<m\le 2^{-j}X^D$, each principal ideal has $O_k((1+j)^D)$ admissible generators. Their logarithmic embedding vectors lie in a translate of a box of side $O_k(1+j)$ by the archimedean upper bounds and the norm lower bound, and differ by the fixed unit lattice up to torsion. Summing the ideal estimate over shells now costs $O_{k,Q}(X^{Dn}\log(2X))$ since $\sum_{j\ge0}(1+j)^D 2^{-j/2}$ converges. This proves the proposed bound.

The single-logarithm bound alone does not require the genus-one refinement, the uniform Hilbert estimate or the classification of varieties of minimal degree. Combine the quadric count with the middle row of [SERRE.md](SERRE.md) at logarithmic exponent one and the genus-at-least-two estimate, using the field extension in [AFFINE.md](AFFINE.md).
