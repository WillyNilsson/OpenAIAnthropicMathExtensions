# Exactly when does a projective cover need the logarithm?

Research note, 15 December 2026. ChatGPT performed the work under Willy Nilsson's direction. This is the strongest proposed synthesis, with the most dependencies. It has not been independently reviewed or formalized. The new steps below concern only quadrics. The conclusions for other covers inherit the hypotheses and review risks of [NUMBER_FIELDS.md](NUMBER_FIELDS.md), in particular the genus-one refinement in [NO_LOG.md](NO_LOG.md).

## Proposed classification

Let $k$ be a fixed number field of degree $D$, $n\ge2$, and $f:X\to\mathbb P^n_k$ a fixed dominant generically finite morphism of degree at least two with integral source. Let $N_f(B)$ count distinct target points of absolute multiplicative height at most $B$ admitting a $k$-lift. Put $T=B^D$. The proposed alternatives are

* $N_f(B)\asymp_{f,k}T^n\log(2T)$ if the cover is birational over the target to a double cover $y^2=F(x_0,\ldots,x_n)$ with $F$ quadratic and the form $y^2-F(x)$ a split form of rank **three or four** modulo its radical.
* $N_f(B)\ll_{f,k}T^n$ otherwise.

Here split in rank three means isotropic on the nondegenerate quotient, equivalently a smooth conic with a $k$-point. In rank four it means two hyperbolic planes. The second alternative permits smaller orders of growth. No uniformity in the cover is asserted.

By [the preceding synthesis](NUMBER_FIELDS.md) only double covers with geometric genus zero on the general line remain. The squareclass argument of [SHARP.md](SHARP.md) produces precisely the quadratic model, unique up to scaling $y$ and the corresponding square factor in $F$. All models agree over a dense open in the target after shrinking. Removing a fixed proper closed subset costs $O_{f,k}(T^n)$ target points by the balanced box argument, and at most twice that many points of the quadratic model because its projection has degree two and is finite with fibers of size at most two. If there is no nonradical isotropic vector, all rational points lie in a proper linear subspace, which suffices. Otherwise split one hyperbolic plane and write the equation as $uv=Q(z)$ as in [NUMBER_FIELDS.md](NUMBER_FIELDS.md). The residual rank is the original rank diminished by two.

## Eliminating the logarithm from the ideal average

Use the normalized ideal root count $R$ of that note. When the residual rank is at least three, we claim
$$
 \sum_{N\mathfrak a\le V}R(\mathfrak a)\ll_{Q,k}V.
$$
At a good odd prime of norm $q$ we have $R(\mathfrak p)=1+O_Q(q^{-1})$. Indeed, remove the free radical variables. For rank $r$ the finite-field count is $q^{r-1}$ for odd $r$, and differs from this by at most $(q-1)q^{r/2-1}$ for even $r$. To see this, insert the additive-character indicator of zero and separate the diagonal variables. For each nontrivial frequency each univariate sum is a quadratic Gauss sum of magnitude $\sqrt q$, multiplied by the quadratic character of the frequency and coefficient. In odd rank the frequency sum cancels. In even rank $r\ge4$ this gives the stated relative error.

As proved in the quadric estimate, $R(\mathfrak p^h)\le h+1$ at good primes, and the same holds up to a fixed local constant at the remaining primes. Write $R=\mathbf1 * b$ by ideal convolution. Then
$$
 \sum_{\mathfrak a}\frac{|b(\mathfrak a)|}{N\mathfrak a}<\infty
$$
by the Euler product, since $b(\mathfrak p)=O_Q(q^{-1})$ and the higher-power terms cost $O(q^{-2})$ per good prime. Summing over the other ideal using the linear ideal count proves the claim.

For residual rank two with nonsplit binary form, take the quadratic splitting field $L/k$. At every good unramified prime, $R(\mathfrak p)$ is $2-1/q$ in the split case and $1/q$ in the inert case, by direct zero counting. Let $a(\mathfrak a)$ count ideals of $L$ of relative norm $\mathfrak a$. This is multiplicative, with $a(\mathfrak p)$ equal to two or zero in these cases. Write $R=a*b$. At each prime the inverse series of the ideal-norm factors is a polynomial of degree at most two with bounded coefficients, namely $(1-t)^2$, $1-t^2$ or $1-t$. Thus again $b(\mathfrak p)=O_Q(q^{-1})$ at good primes and the same absolute convergence holds. The sum of $a(\mathfrak a)$ for ideal norms up to $V$ is $O_L(V)$ by ordinary ideal counting in $L$. This proves the claim for nonsplit residual rank two as well.

Applying the shell sum of [NUMBER_FIELDS.md](NUMBER_FIELDS.md) with this improved average removes the logarithm. The remaining possibilities are residual rank one and split rank two.

## Matching lower bounds over every fixed number field

For a scale $M\to\infty$ use algebraic integers $w$ with
$$
 M^{1/D}\le|\sigma(w)|\le 2 M^{1/D}
$$
at every archimedean embedding. There are $\asymp_k M$ such integers by lattice counting in a dilate of a fixed region of positive volume and measure-zero boundary. At two scales $M,N$ tending to infinity there are $\gg_k MN$ pairs generating the unit ideal. In fact for finitely many prime ideals, counting in residue classes gives the density product of $1-(N\mathfrak p)^{-2}$, bounded below uniformly in the finite set. For primes of norm greater than a fixed cutoff, a nonzero multiple in the first region requires $N\mathfrak p\le 2^D M$, and the norm packing estimate gives $O_k(M/N\mathfrak p)$ such multiples. Similarly for the second. The sum of the joint bounds over the tail is arbitrarily small compared with $MN$. This proves the assertion, including when the two scales grow at different rates.

Use fixed linear changes over $k$ and set $X=c_f T$ for a sufficiently small positive constant. The following primitive vectors have absolute height at most $B$ after undoing those changes. Take dyadic $U$ in $[X^{1/8},X^{1/4}]$.

* In rank four take the four entries of the outer product of two coprime pairs at scales $U$ and $X/U$. Their entries generate the unit ideal because each pair does. The equation is the vanishing of the two-by-two determinant. Choose each of the $n-2$ vertex coordinates at scale $X$. This gives $\gg_{k,f} U^2(X/U)^2 X^{n-2}=X^n$ choices per shell.
* In rank three take $c(u^2,uv,v^2)$ with $u,v$ a coprime pair at scale $U$. Choose $c$ at scale $X/U^2$ coprime to one vertex coordinate at scale $X$, and the other $n-2$ vertex coordinates at scale $X$. Such a vertex coordinate exists since $n\ge2$. The full vector is primitive, and the count per shell is $\gg_{k,f}U^2(X/U^2)X^{n-1}=X^n$.

The full vectors have archimedean coordinates comparable in modulus to $X^{1/D}$. Primitive representatives of the same projective point differ by a unit with bounded archimedean coordinates, hence there are only boundedly many. The projective first pair is determined by the tensor or the conic point. Its balanced primitive coordinates determine $U$ up to a bounded factor by their height, and the same bounded-unit argument applies to that pair. The other pair or scalar is then determined by the vector. Thus the representation multiplicity across all shells stays bounded. Summing over $\gg\log X$ shells proves the lower bounds. Removing the fixed exceptional locus and projecting to the target preserves their order.

This characterizes the proposed logarithmic obstruction for fixed covers. It does not assert an asymptotic constant or a lower bound of order $T^n$ in the second alternative.
