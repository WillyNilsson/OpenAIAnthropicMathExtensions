# Counting finite-cover events on toric varieties and product cones

Research note, 15 December 2026. ChatGPT under the direction of Willy Nilsson. This is a proposed proof for review. No claim of priority, independent human review or machine verification is made.

A quadratic cover that has exceptionally many rational points in the projective Serre problem presents a second question. How many of those points can also have *another* Galois specialization failure? The following argument gives a limit, with an inverse criterion for its positivity. It treats balanced Segre cones and cones over products of projective spaces in their anticanonical embeddings over arbitrary number fields with projection heights. Theorem 4 gives a full logarithmic hierarchy. Theorem 5 extends the classification to every smooth split projective toric variety over the rationals with an ample monomial height. Theorem 6 shows that testing for a positive secondary coefficient can be as hard as rational Diophantine solvability. Theorem 7 gives the full polynomial in the logarithm with a power-saving error in the toric case. The arguments use no conjectural arithmetic input.

## The statement

Let $k$ be a number field of degree $D$. Write $H$ for the absolute multiplicative projective height. Use one of the following models, with $t\ge1$, $m=p+q\ge2$ and $q\ge0$.

* In the Segre model take $p\ge2$, $b_i=1$ and $m_i=p$ for $1\le i\le t$.
* In the anticanonical model take $p=1$ and $m_i=b_i\ge2$.

Let $X$ be the projective cone with coordinates
\[
 [Y]=[V(a,z):y],\qquad V(a,z)=
 \bigotimes_{i=1}^{t}a_i^{[b_i]}\otimes z,\qquad
 a_i\in k^{m_i}\setminus\{0\},\quad z\in k^p,\quad y\in k^q .
\]
Here $a^{[b]}$ lists all monomials of degree $b$, without multinomial coefficients. The vertex is $V=0$. Away from it, all direction factors $[a_i]$ and, for $p>1$, $[z]$ are recovered over $k$ by coordinate ratios. Put $H_X([Y])=H(\ell_0Y)$ for a fixed linear system over $k$ with no geometric base point on $X$. Call the cone obtained by fixing one direction factor $i$ to a rational value $u$ a **fiber** $L_{i,u}$, with the restricted height. It is of the same form with $t$ reduced by one, permuting Segre factors if needed. The convention for $t=0$ is $\mathbf P^{m-1}$.

A set $S$ in the theorem is a finite union of rational points of proper closed subsets and images of rational points of finite dominant maps of degree at least two from integral varieties. A map may be specified on a nonempty open $U\subset X$, in which case only its image on $U$ is counted. A fiber is **rich** if it is contained in one of the closed subsets or, for at least one map, its generic point lies in the specified open and the pulled back map has a section over $k(L_{i,u})$. This condition uses the original finite map at the generic point of the fiber, even along a branch divisor. For arbitrary subsets of such unions only the upper bound is asserted.

**Theorem 1.** There are explicit positive constants $A_X,A_L$ for the given heights. Using natural logarithms and writing $N(Z,B)$ for the count with height at most $B$, we have
\[
 N(X(k),B)= A_X B^{Dm}(\log B)^t+O(B^{Dm}(\log B)^{t-1}),
\]
\[
 \boxed{\quad \lim_{B\to\infty}
 \frac{N(S,B)}{B^{Dm}(\log B)^{t-1}}
 =\sum_{(i,u):\, L_{i,u}\ {\rm rich}} A_{L_{i,u}} .\quad}
\]
The series converges. In particular a positive limit is equivalent to a single rational fiber satisfying the geometric criterion above. When this series vanishes, Theorem 4 determines the next possible orders, down to a power saving.

**Corollary 2.** Let $U\subset X$ be a nonempty open away from the vertex, with a finite étale torsor under a finite constant group $G$. Write $G_X,G_L,G_x$ for the Galois images at the generic point of $U$, at the generic point of $L$ when $U\cap L\ne\varnothing$, and at $x\in U(k)$, all up to conjugacy. For every real function $f$ on conjugacy classes of subgroups,
\[
 \lim_{B\to\infty}
 \frac{\sum_{x\in U(k),\ H_X(x)\le B}(f(G_x)-f(G_X))}
 {B^{Dm}(\log B)^{t-1}}
 = \sum_{L:\, U\cap L\ne\varnothing} A_L(f(G_L)-f(G_X)).
\]
The series converges absolutely. This formula permits joint tests of several covers by taking their product torsor.

**Corollary 3.** Suppose a finite Galois extension of $k(\mathbf P^n)$ with group $G$ has an index-two fixed field $k(Q)$, for a subgroup $J$, where $Q\to\mathbf P^n$ is a linear double projection of a rank-three split quadric or rank-four split quadric. Take $n\ge2$ and use the projection height. On an open of the base where the maps are étale and the torsor realizes these fields, the number of rational specializations with image *exactly* $J$ is
\[
 \frac{A_Q}{2} B^{Dn}\log B + O(B^{Dn}).
\]
Among the specializations on this open having image contained in $J$, the number with image strictly smaller than $J$, divided by $B^{Dn}$, has limit
\[
 \frac12\sum_{L\subset Q:\,L\ {\rm meets\ the\ open\ upstairs},\ G_L\subsetneq J} A_L .
\]
Use the $J$-torsor upstairs. In rank three take $(t,p,b_1,q)=(1,1,2,n-1)$ and in rank four take $(1,2,1,n-2)$. Every base point with image contained in $J$ has exactly two rational lifts. The two images upstairs are conjugate in $G$. This proves the corollary from Theorem 1 and Corollary 2, since the deleted closed set upstairs costs $O(B^{Dn})$. Other subextensions can have arbitrary degrees and geometry.

## The ambient coefficient

Write $\mathcal O=\mathcal O_k$, $h$ for the class number, $w$ for the number of roots of unity and $\Delta=2^{-r_2}|\operatorname{disc} k|^{1/2}$ for the covolume of $\mathcal O$ with the usual real and complex Lebesgue measures. At archimedean places take weights $d_v=1,2$ and write $s(x)=(\prod_v\|x_v\|_v^{d_v})^{1/D}$. Use maximum norms for the target of $\ell_0$ and Euclidean norms for directions. A tuple is balanced when $(\log\|x_v\|_v-\log s(x))_v$ belongs to a fixed bounded half-open fundamental parallelotope $\Pi$ for the unit logarithms in $\sum d_v u_v=0$. In particular each local norm is comparable with $s(x)$. For a target tuple $x$ of content ideal $I$, $H(x)=s(x)/N(I)^{1/D}$.

Choose integral representatives of all ideal classes. Clear denominators in $\ell_0$. There is an integer $M>0$ such that, on the affine cone, $\ell_0Y_0\in A^l$ implies $MY_0\in A^N$ for every fractional ideal $A$, where $N,l$ are the respective numbers of coordinates. Indeed a power of each coordinate belongs modulo the cone ideal to the ideal of the target forms over $k$ by the homogeneous Nullstellensatz. For a finite place take a coordinate of smallest valuation. The corresponding identity gives a uniform bound on the deficit of its valuation relative to the minimum target valuation, zero outside a fixed finite set. Put $Y=MY_0$, $\ell=\ell_0/M$. Then $\ell Y\in A^l$ is equivalent on the cone to $Y\in A\Lambda$, where
\[
 \Lambda=\{Y\in\mathcal O^N:\ell Y\in\mathcal O^l\},\qquad
 M\mathcal O^N\subset\Lambda .
\]
This follows locally by scaling by a generator of $A$.

Count representatives of content $I$ in the target, balanced there, with $s(\ell Y)\le BN(I)^{1/D}$. There are $w$ choices per projective point. Enforce exact content by ideal Möbius inversion with $A=I\mathfrak d$, $N\mathfrak d\le B^D$. Exclude the vertex throughout. For each direction $a_i$ choose balanced representatives of content $J_i$ from our list, again $w$ choices. The variables $z,y$ are then unique. The condition $Y\in A^N$ amounts to
\[
 z\in (A\prod_i J_i^{-b_i})^p,\qquad y\in A^q ,
\]
where the superscripts on parenthesized coordinate modules denote Cartesian powers. The additional condition $\ell Y\in A^l$ has index $\lambda_{J,\alpha}$ in this lattice, depending only on the list $J$ and $\alpha_i=a_i\bmod M J_i$. This follows by scaling out $A$ locally and observing that changes by $MJ_i$ alter the tensor by an element of $MA^N$. Use only residue vectors primitive at primes dividing $M$, meaning that their coordinates generate $J_i$ locally there. The coefficient lattice has covolume
\[
 \lambda_{J,\alpha}\Delta^m N(A)^m/\prod_i N(J_i)^{m_i}.
\]

Write $r_i=s(a_i)$, $\theta_i=a_i/r_i$, $R=\prod r_i^{b_i}$ and $T=B/(N\mathfrak d)^{1/D}$. Then $r_i\ge1$ by integrality. Let $v(\theta)$ be the real volume of the coefficient body $(z',y')\in k_\infty^m$ where $\ell(V(\theta,z'),y')$ is balanced with $s\le1$. This volume is bounded, positive and Lipschitz on the compact closure of balanced directions of size one. To see the required uniform boundary control, take local coefficient unit vectors $\omega_v$ on Euclidean spheres. The norms $g_{\theta,v}(\omega_v)$ of their local linear images are bounded above and away from zero by absence of a base point. They are uniformly Lipschitz in the arguments. The local radii in the body are
\[
 \rho_v=\tau\exp(u_v)/g_{\theta,v}(\omega_v),\qquad 0<\tau\le1,\quad u\in\Pi .
\]
The boundary is covered by uniformly Lipschitz charts of codimension one using the faces of these parameters, sphere charts and the origin. Radial integration gives the Lipschitz volume claim. The same description applies to the direction bodies.

The coefficient scales are $BN(I)^{1/D}/R$ for $z$ and $BN(I)^{1/D}$ for $y$. Since $z\ne0$, its ideal norm bound implies $R\le CT$ for a fixed $C\ge1$. For $R\le CT$ the number at the given directions, omitting $z=0$, is
\[
 \frac{T^{Dm} v(\theta)\prod_i N(J_i)^{m_i}}{R^{Dp}\Delta^m\lambda_{J,\alpha}}
 +O(T^{Dm-1}R^{1-Dp}). \tag{1}
\]
Indeed $A$ is a balanced scalar multiple of one of finitely many ideals. The coefficient lattice has fundamental cells of diameter $O(N(A)^{1/D})$ since its index in the displayed product lattice is bounded. In the normalized body their diameter is $O(R/T)$, bounded here. The boundary neighborhood of that thickness has volume $O(R/T)$ by the charts. Removing $z=0$ costs $O(T^{Dq})$, absorbed by the error.

Here are details on the angular sums. For one direction of vector length $m_i$ and a fixed allowed residue class put
\[
 \delta_{J_i,\alpha_i}
  =(\Delta N(MJ_i))^{-m_i}
    \prod_{\mathfrak p\nmid M}(1-N\mathfrak p^{-m_i}).
\]
For a Lipschitz function $\psi$ of its balanced normalized direction the sum over that residue class of balanced vectors of content exactly $J_i$ with $r_i\le U$, $U\ge1$, is
\[
 \delta_{J_i,\alpha_i} U^{Dm_i}
 \int_{\text{balanced},\ s(a)\le1}\psi(a/s(a))\,da
 +O(\|\psi\|_{\rm Lip} U^{Dm_i-1}\log(2U)), \tag{2}
\]
where the norm includes the supremum. Apply Möbius inversion to common factors $\mathfrak c$ prime to $M$, $N\mathfrak c\le U^D/N(J_i)$. Each resulting coset has cell diameter $O((N\mathfrak c)^{1/D})$. On dyadic shells $s(a)\asymp S$ the angular weight has Lipschitz constant $O(\|\psi\|_{\rm Lip}/S)$. The shell boundary and weight errors are jointly $O(\|\psi\|_{\rm Lip}(S/(N\mathfrak c)^{1/D})^{Dm_i-1})$ when $S\gg(N\mathfrak c)^{1/D}$. Smaller shells up to this cutoff have total integral contribution $O(\|\psi\|_{\rm Lip})$ in lattice units and boundedly many nonzero lattice points by the ideal norm bound. Sum shells and then ideals using $\sum_{N\mathfrak c\le U^D}(N\mathfrak c)^{-m_i+1/D}\ll\log(2U)$, since $m_i\ge2$. Completing the main Euler sum costs $O(U^D)$, also absorbed.

By partial summation, weighting (2) by $r_i^{-Dm_i}$ gives the same integral times $\delta_{J_i,\alpha_i}Dm_i\log U$ with bounded error $O(\|\psi\|_{\rm Lip})$. Integrate successively on $\sum_i b_i\log r_i\le\log(CT)$, replacing each weighted discrete direction measure by its continuous analogue. With the other variables fixed, integration in one log radius has an interval starting at zero, so the replacement costs a bounded error uniformly by the Lipschitz property of $v$. The other $t-1$ measures have mass $O((\log(2T))^{t-1})$ in total. The continuous simplex contributes $(Dp)^t(\log T)^t/t!$ after including the $Dm_i$ factors, with a lower order error from $C$. The errors of (1) sum to $O(T^{Dm}(\log(2T))^{t-1})$ as well. In shells $j_i=\lfloor\log r_i\rfloor$ there are $O(\exp(Dp\sum b_i j_i))$ tuples. At $\sum b_i j_i=j$ their cell errors cost in total $O(T^{Dm-1}e^j(1+j)^{t-1})$.

Write
\[
 W=\int_{\substack{a_i\ {\rm balanced}\\ s(a_i)\le1\ \forall i}}
 v((a_i/s(a_i))_i)\prod_i da_i .
\]
Summing over $\mathfrak d$ uses $\sum_{\mathfrak d}(1+\log N\mathfrak d)/(N\mathfrak d)^m<\infty$ to replace $\log T$ by $\log B$ and extend the main term. Division by $w^{t+1}$ now gives
\[
 A_X=\frac{h(Dp)^tW}{t!\,w^{t+1}\Delta^m\zeta_k(m)}
 \sum_{J,\alpha}\frac{\prod_i N(J_i)^{m_i}\delta_{J_i,\alpha_i}}
 {\lambda_{J,\alpha}} . \tag{3}
\]
The vertex adds at most $O(B^{Dq})$ by counting balanced integral representatives. For $t=0$ use just the coefficient count with empty directions and $R=1$. The lattice error after Möbius inversion is $O(B^{Dm-1}\log(2B))$, and the main coefficient is still (3) with the empty tuple. This proves all ambient assertions.

## The sieve in boxes

We record the saving used below. For a fixed thin set in affine $N$-space over $k$, take each variable in a fixed fractional ideal, inside a box of side $O(L_i)$ in each integral basis coordinate, $L_i\ge1$. With $L=\min_i L_i$ the number of hits is
\[
 \ll \Big(\prod_i L_i^D\Big)\frac{\log(2L)}{\sqrt L}. \tag{4}
\]
It suffices to prove this for each of the finitely many defining maps. For a proper closed subset use the elementary polynomial zero bound. A non-geometrically-integral integral source in characteristic zero has all its rational points in a proper closed subset, since these points must lie on intersections of conjugate components. Otherwise restrict to a finite étale cover over an open and include the omitted closed locus in the sieve. At rational primes splitting completely in a fixed finite extension, and outside finitely many primes, choose one place of $k$ of residue degree one. Over its residue field the possible reductions omit a fixed positive proportion of the affine space. Indeed the first moment of the number of rational lifts is $1+O(\ell^{-1/2})$ at rational prime $\ell$ by Lang–Weil. The second factorial moment is at least $1+O(\ell^{-1/2})$ by choosing a geometric component of the off-diagonal fiber product and including its field of definition in the splitting field. With at most $d$ lifts, the number of lifts in excess of one on occupied fibers is at least the second factorial moment divided by $d$, on average. This forces the missing proportion. Rational lifts reduce over this open by finiteness and the valuative criterion, and omitted closed loci cost $O(\ell^{N-1})$ residues.

Freeze all but one integral basis coordinate in each field variable. Outside finitely many primes the free basis element is a unit at the chosen place, so the resulting residue change on $\mathbf F_\ell^N$ is an affine bijection. Tile the remaining integer box by cubes of side $\lceil L\rceil$, allowing overhang. For a set of $Z$ hits in one cube, Parseval and Cauchy–Schwarz give a sum of squares of exponential sums over the nonzero frequencies $a/\ell$ of size at least $c Z^2$ per prime. These frequencies over all chosen $\ell\le\sqrt L$ are separated by at least $1/L$ in the torus sup metric. The additive large sieve gives an upper bound $O_N(L^N Z)$ for their combined sum of squares. For completeness, dualize and majorize the cube indicator by a constant times a product of squared sinc functions centered at the cube midpoint, scaled to have Fourier transforms supported inside $(-1/(2L),1/(2L))$. Poisson summation leaves only diagonal terms, of size $O_N(L^N)$. By Chebotarev there are $\gg\sqrt L/\log(2L)$ chosen primes for $L$ large. Summing cubes and frozen coordinates proves (4).

The affine parameter map $(a,z,y)\mapsto[V(a,z):y]$ preserves thinness on pullback. Its function field is purely transcendental over $k(X)$ since one may choose the first coordinate in each direction and the overall scale freely on a chart. Hence an integral cover of degree greater than one still has that degree and is integral generically after pullback. Off the chart, insert a proper closed set. In the case $p=1$ the same assertion holds with any fixed nonzero $z$ since the scales of the $a_i$ can be chosen freely and $y$ then follows from the target ratios.

## The contribution away from fixed fibers

Use the balanced representatives as before with $A=I$, dropping primitivity and congruence restrictions for upper bounds. The variables in each nonempty shell lie in fixed ideal boxes of sizes
\[
 L_i=e^{j_i},\quad L_z=e^{j_*},\quad L_y=B,\qquad
 j_*=\left\lfloor\log(CB)-\sum_i b_i j_i\right\rfloor\ge0 .
\]
The volume bound per shell is $O(B^{Dm})$, by $m_i=b_i p$. Write $j_{\min}=\min(j_*,j_1,\ldots,j_t)$. For any fixed value $j_{\min}=j$ there are $O((\log(2B))^{t-1})$ shells. If the minimum occurs at $j_*$, one weighted sum is specified within an interval of bounded length, which gives this same bound. Formula (4) gives the upper estimate of Theorem 1 and, for $j_{\min}\ge H_0$, the sharper tail bound
\[
 \ll B^{Dm}(\log(2B))^{t-1}\sum_{j\ge H_0}(1+j)e^{-j/2}. \tag{5}
\]

If some $j_i<H_0$, its direction belongs to a finite list depending only on $H_0$. The same is true of $j_*$ when $p\ge2$. For $p=1$ and $j_*<H_0$ there is a finite list of nonzero scalars $z$. Fix each one and sieve again in the remaining variables. Here $\sum b_i j_i=\log B+O_{H_0}(1)$. For $t\ge2$ the number of shells per fixed $\min_i j_i$ is $O_{H_0}((\log(2B))^{t-2})$, giving a contribution one log smaller than the scale of (5). For $t=1$ the unique radius index is $\log B/b_1+O_{H_0}(1)$, giving $o_{H_0}(B^{Dm})$. Thus, except for (5) and a lower order term, a finite union of fibers contains all the hits.

On any one fixed fiber a generic section supplies all rational points off a proper closed set. Without a section the restricted finite map has only components of generic degree greater than one or components above a proper closed subset, after reduction. Hence on that fiber either the complement or the hit set is thin, with the appropriate choice determined by richness. The upper bound just proved with $t-1$ in place of $t$ gives the leading contribution, and for $t-1=0$ use (4) on the affine representatives of $\mathbf P^{m-1}$, whose map again has purely transcendental generic fiber. Two distinct fibers intersect in the vertex or in a member of the family with two directions fixed, of lower order. When $t=1$ in the Segre model, fixing both factors leaves $\mathbf P^q$, of growth $O(B^{D(q+1)})$ with $q+1<m$.

For every finite choice of rich fibers their coefficient sum is bounded by the liminf of the normalized count, hence by a common finite constant. Take the supremum to get convergence and the lower bound. Conversely use the finite lists for $H_0$ above and let $H_0\to\infty$ in (5). This proves Theorem 1.

For Corollary 2, the torsor over the smooth open has a connected component defined over $k$ with group $G_X$ after choosing a labeling. A drop in the specialization group is detected by rational lifts to quotients by proper maximal subgroups of $G_X$. The same reasoning applies to the smooth open on every fiber with group $G_L$. Thus the summand vanishes outside a thin set globally, and equals $f(G_L)-f(G_X)$ generically outside a thin set on each fiber. Apply the finite-list and tail argument to the signed sum, bounding absolute values by the same thin upper estimate with a constant multiplier. This proves the claimed formula and absolute convergence.


## A full logarithmic hierarchy and a power-saving alternative

**Theorem 4.** Allow a fiber now to mean fixing *any* $r$ distinct rational directions, $1\le r\le t$. Use the same definition of richness. If $r$ is the least such number giving a rich fiber, then
\[
 N(S,B)\sim B^{Dm}(\log B)^{t-r}
        \sum_{\substack{L\ {\rm rich}\\r\ {\rm directions\ fixed}}} A_L ,
\]
where the series is finite in value and strictly positive. If no such $r$ exists then $N(S,B)=O(B^{Dm-\eta})$ for some $\eta>0$. In Corollary 3 the zero-limit alternative for strictly smaller subgroups therefore has a power saving, provided fibers entirely outside the test open are discarded as in the statement. This last assertion uses the actual images of the maximal-subgroup quotients on the open, without adjoining its complement.

The improvement needs a uniform version of the affine sieve, for which we give the details.

**Small parameters.** Suppose a fixed family of finite maps and closed sets as above is given on affine space with coordinates $(u,x)$, where $u$ is a parameter and $x$ varies in the boxes of (4). It suffices that the maps are finite over specified opens. Allow also a fixed rational parameterization regular on the domain being counted. Suppose that on the given slice $u$ each closed set pulls back to a proper subset, and no active map has a section over $k(x)$, ignoring maps whose specified open misses the whole slice. Then for fixed constants $\epsilon,\gamma>0$ depending only on the family and $k$, whenever $H([1:u])\le L^\epsilon$ the proportion bound in (4) can be replaced by $O(L^{-\gamma})$, uniformly in $u$.

Here are details justifying the dependence on heights. Stratify the parameter space into finitely many locally closed affine pieces. On each, after a fixed finite étale surjective change of parameter, we may work off a hypersurface in $x$ of uniformly bounded degree, proper in each fiber, where each active map after reduction is a disjoint union of geometrically integral finite étale covers of the $x$-open in each geometric parameter fiber. For every piece of degree bigger than one an off-diagonal geometric component for its second factorial moment can also be chosen geometrically integral. To obtain these descriptions work at the generic point of an irreducible parameter space, reduce the finite algebras there and split their geometric components over a finite extension of the parameter function field, including the off-diagonal components. Discard a hypersurface in the $x$-space to make the stated decompositions finite étale. Spread the finite extension, decompositions and hypersurface to an open in the parameters, shrinking by constructibility of geometric integrality and nonemptiness. Nilpotents do not affect field-valued points, and the reductions used generically have the same underlying point sets after shrinking, by spreading the nilpotence identities. Repeat on the proper closed remainder by Noetherian induction. Treat identically inactive opens and exceptional closed sets on the same stratification. The resulting data spread over $\mathcal O$ with finitely many primes inverted, after further shrinking the corresponding integral models to the loci of these same geometric properties. Equivalently, on each of finitely many affine charts finitely many nonvanishing conditions suffice.

For a rational $u$ and one point above it on the parameter change, the resulting field has bounded degree. Its Galois closure over $\mathbf Q$, including $k$, has bounded degree and a monic integral primitive polynomial $F$ of height $\ll (2H([1:u]))^C$. The primes excluded by the charts and reductions, together with the prime divisors of $\operatorname{disc} F$, have product $\ll (2H([1:u]))^C$ after increasing $C$. Indeed the parameter change can be described on charts using integral generators satisfying fixed monic equations over the localized parameter ring. Their specialized algebraic heights are bounded by a fixed power of $2H([1:u])$ by the polynomial root height bound. The same holds for the finitely many chart functions and their inverses. Taking ideal norms of denominators gives the excluded-prime bound. For the primitive polynomial, clear denominators of the generators and of all their conjugates and take a bounded integral linear combination separating the finitely many embeddings. Such coefficients exist by avoiding a bounded number of proper linear hyperplanes in a fixed integer grid. The conjugate bounds give the stated coefficient and discriminant estimates.

Rational hits off the discarded hypersurface must lift to a geometric piece defined over $k$, because different pieces there are disjoint. A degree-one piece defined over $k$ would be a section. Even when a piece is already defined over $k$, the off-diagonal component used for the second moment may require the parameter extension. For each of the remaining pieces separately, at good primes splitting completely in this closure the preceding first and second moment proof applies uniformly by bounded-complexity Lang–Weil. The hypersurface costs $O(1/L)$ in relative box volume by the polynomial zero bound.

For clarity, many splitting primes in the required short range follow by an elementary argument. Write $e=\deg F$, bounded by $E$. Set $P=\lfloor L^{1/(4E)}\rfloor$ and take $\epsilon$ sufficiently small so that the coefficients of $F$ are at most $P^{1/2}$ for large $L$. For $P<n\le2P$,
\[
 \tfrac12 P^e\le |F(n)|\le (3P)^e\le\sqrt L .
\]
For each prime $\ell$ factor $F$ over $\overline{\mathbf Q}_\ell$. For any integral root $\alpha$, the integers $n$ with $v_\ell(n-\alpha)>j$ for nonnegative integer $j$ lie in a single residue class modulo $\ell^{j+1}$, if any exist. Each valuation is bounded by $v_\ell(F(n))\ll_E\log P/\log\ell$. Summing over roots and levels gives
\[
 \sum_{P<n\le2P}v_\ell(F(n))
 \le eP/(\ell-1)+O_E(\log P/\log\ell).
\]
Thus primes $\ell\le P^{1/4}$ account for at most $(e/4+o(1))P\log P$ of the logarithm of the product, by the elementary Mertens estimate. Each larger prime contributes $O_E(P^{3/4}\log P)$. The excluded larger primes number $O(1)$ by the product bound above. Consequently $\gg_E P^{1/4}$ distinct remaining primes divide some $F(n)$. Each splits completely since a simple root modulo an unramified prime in a primitive presentation of a Galois field gives residue degree one. The cube large sieve proof of (4) now gives the asserted uniform power saving.

**Choosing a gap.** Sort the $t+1$ nonnegative shell indices $j_i,j_*$ as $s_1\le\cdots\le s_{t+1}$. Suppose no fiber fixing fewer than $r$ directions is rich, allowing $r=t+1$ for the empty case. We claim the shell cost is
\[
 \ll B^{Dm} \exp(-c s_r) \tag{6}
\]
with some fixed $c>0$. Starting at $a=r$, decrease $a$ while $a>1$ and $s_{a-1}>s_a/K$, for a sufficiently large fixed $K$. Then $s_a\ge K^{-t}s_r$. Fix the actual vectors for the first $a-1$ indices in all possible ways. Their joint affine height is at most $C_1\exp(s_a/K)$ by fixed denominators. All remaining box sides are at least a constant times $\exp(s_a)$. There are only finitely many choices of which variables to fix. Use the small-parameter estimate for all these families with a common $\epsilon$ and choose $K>2/\epsilon$. Bounded $s_a$ needs only the trivial estimate.

On such a slice the remaining affine variables map dominantly to the fiber fixing the corresponding directions, with purely transcendental function field extension. In the Segre case any remaining factor can play the role of $z$. In the anticanonical case fixing the scalar $z$ imposes no direction and still leaves a free $a_i$ if $z$ has been fixed, since $a-1\le t$. The chart argument above applies also if all directions were fixed and $z$ is free. No such fiber is rich. Thus no section can appear after transcendental base change, and the uniform sieve applies. Summing over the fixed variables restores at most the original box volume, proving (6).

For $r=t+1$, $s_{t+1}\gg\log B$ since $\sum b_i j_i+j_*=\log B+O(1)$. Absorb the polynomial in $\log B$ counting shells into the power saving. Otherwise the number of shells with $s_r=j$ is
\[
 O((1+j)^{r-1}(\log(2B))^{t-r}).
\]
Indeed specify the $r$ smallest indices, then the weighted sum determines one of the remaining indices up to bounded ambiguity. Therefore $s_r\ge H_0$ contributes an arbitrarily small proportion of the asserted scale by (6). For $s_r<H_0$ only finitely many vectors occur in the first $r$ positions. When all are directions this gives a finite union of fibers. If the scalar in the anticanonical model is among them, only $r-1$ directions were fixed. Use (6) on these shells with $s_{r+1}$ in place of $s_r$, because at most $r-1$ directions are now fixed at every step of the gap argument. With the first $r$ bounded, summing gives $O_{H_0}(B^{Dm}(\log(2B))^{t-r-1})$ when $r<t$, and a power saving for $r=t$. On fixed fibers apply the ambient asymptotic and thin upper bound as before. Intersections of distinct fibers fixing $r$ directions are lower order, including when all $t+1$ Segre directions are fixed. The same liminf and tail proof gives Theorem 4.

Every logarithmic order here occurs. Require that the first coordinate ratio on each of $r$ specified directions be a square, restricting to the open where these ratios are nonzero and defined. This is the image of the simultaneous finite root cover of degree $2^r$ since the ratios are independent coordinates. Fixing fewer than $r$ directions leaves at least one free ratio of odd order along its zero divisor, precluding a section. Setting all $r$ ratios to one on rational directions supplies a rich fiber.


## Boolean events

A useful extension before changing the geometry is to allow every finite Boolean combination of the predicates above, including the condition of belonging to a specified open. Evaluate such a formula generically over the function field of any slice, including the full space. The generic value of an image predicate is truth of existence of a function-field point above the generic input, with the input required to be in the specified open. In Theorem 4 replace richness by generic truth of the formula. Include $r=0$ when the event is generically true, in which case the leading term is that of the whole space.

Indeed on an affine parameter slice a change of truth from the generic value forces a change for at least one atom. For a closed predicate this costs a hypersurface or is impossible. A finite image generically false on a slice is handled by the small-parameter estimate, including the case of an identically inactive open. A generically true image can disappear only where the specified open or parameter chart fails. Over the normal open of an affine parameter space every generic section of a finite map extends by integral closedness, as is seen directly on rings. Thus disappearance again costs at most a hypersurface of uniformly bounded degree. This proves the uniform sieve for deviations from the generic value of any fixed Boolean formula. The main and tail arguments now apply verbatim, using the complement of the formula for the error on a rich fiber. In particular every prescribed conjugacy-invariant condition on the specialization subgroup of a finite constant-group torsor is covered. Containment in a conjugate of $H$ is the image test for the quotient by $H$, and exact subgroup tests follow by Boolean operations.

## An inverse theorem for all smooth split projective toric varieties over the rationals

The preceding method has a wider application. In this section take $k=\mathbf Q$ and use a toric monomial height. No Fano assumption is needed.

Let $X$ be a positive-dimensional smooth split projective toric variety with dense torus $T$, fan $\Sigma$ and primitive ray generators $v_1,\ldots,v_s$ in its cocharacter lattice. Put $n=\dim X$. Choose a torus-invariant ample Cartier divisor $D_0=\sum_i a_i D_i$ and its complete monomial system, with matrix
\[
 A_{m i}=a_i+\langle m,v_i\rangle ,
 \qquad m\text{ a lattice point of the divisor polytope}.
\]
The entries are nonnegative integers. Each column has a positive entry by full dimension of the divisor polytope. Write $H$ for the projective height in these sections. Let $\mathcal E$ be any finite Boolean combination of closed-set tests and finite-image tests over specified opens in $T$, evaluated on $T(\mathbf Q)$. Allow finite maps of arbitrary degree. The counts in this section are on the dense torus throughout.

Define a compact polytope, a real exponent and an optimizing face by
\[
 \mathcal P=\{x\in\mathbf R_{\ge0}^s: Ax\le\mathbf 1\},\qquad
 \sigma(x)=\sum_i x_i,\qquad
 \beta=\max_{\mathcal P}\sigma,\quad F=\mathcal P\cap\{\sigma=\beta\}.
\]
Here $\beta>0$. Consider the nonempty coordinate faces $F_I=F\cap\{x_i=0,\ i\in I\}$, including $F$. For each distinct face use its **full** index set $I$ of identically vanishing coordinates, with complement $J$. Then some point of $F_I$ is strictly positive in every coordinate of $J$.

For a signed tuple $c\in(\mathbf Z\setminus\{0\})^I$, say it is admissible if for every prime $\ell$ the rays indexed by $i\in I$ with $\ell\mid c_i$ are contained in a cone of $\Sigma$. Say $(I,c)$ is rich when this tuple is admissible and the event holds generically on the remaining affine variables $z_j$, $j\in J$, under the map
\[
 (z_j)_{j\in J}\longmapsto
 \prod_{i\in I}v_i(c_i)\prod_{j\in J}v_j(z_j)\in T .
\]
Here $v_i(z)$ denotes evaluation of the cocharacter. The test is over the rational function field $\mathbf Q(z_j:j\in J)$. This choice matters if that monomial map has a nontrivial isogeny factor.

**Theorem 5.** Let $d$ be the greatest dimension of a coordinate face admitting a rich tuple. If it exists then
\[
 \boxed{\quad
 \#\{P\in T(\mathbf Q):H(P)\le B,\ \mathcal E(P)\}
 \sim C_{\mathcal E} B^\beta(\log B)^d,\qquad 0<C_{\mathcal E}<\infty .
 \quad}
\]
If there is no rich tuple, the count is $O(B^{\beta-\eta})$ for some $\eta>0$. The coefficient is the convergent sum (8) below. In particular the whole torus has logarithmic exponent $\dim F$. For a thin image on the torus a full-dimensional contribution requires the event to become generically true after fixing the coordinates that vanish identically on $F$. When $F$ meets the strictly positive orthant, any thin image of the kind in Theorem 1 loses at least one logarithm or has a power saving, since then the full monomial map has purely transcendental generic fiber by smoothness of the fan.

### Integral representatives

Use signed nonzero integer coordinates $z_1,\ldots,z_s$ subject to the same admissibility condition at every prime, now on the full tuple. The map $z\mapsto\prod v_i(z_i)$ is exactly $2^{s-n}$ to one onto $T(\mathbf Q)$. Indeed each valuation vector of a torus point lies in a unique minimal cone. Its expression as a nonnegative integral combination of the rays of that cone is unique by smoothness, and only finitely many primes have nonzero valuations. The sign map has rank $n$ over $\mathbf F_2$ because a maximal cone gives a lattice basis. The monomial target coordinates are primitive. At a given prime choose a maximal cone containing its nonunit rays. The Cartier datum of that cone is a polytope lattice point whose row vanishes on all those rays, since the divisor is ample. Character ratios identify these monomials with the chosen system on $T$. Thus
\[
 H(P)=\max_m\prod_i|z_i|^{A_{mi}} .
\]
In particular for $t=\log B$ the log vector $(\log|z_i|)$ lies in $t\mathcal P$.

### A fixed face and its coefficient

Fix a full index set $I$ with $F_I\ne\varnothing$ and an admissible tuple $c$. Write $a=(\log|c_i|)_{i\in I}$ and $d_I=\dim F_I$. Regard $F_I$ in the free coordinates $\mathbf R^J$. Let $p$ be a relative interior point, $E$ the linear space parallel to $F_I$, $W=E^\perp$, and $R$ the rows of $A$ for which $A_{m,J}p=1$. With Euclidean measures and zero-dimensional point volume one put
\[
 K_{I,c}=\operatorname{vol}_{d_I}(F_I)
 \int_{\{w\in W:\ A_{R,J}w\le -A_{R,I}a\}}e^{\sigma(w)}\,dw .
 \tag{7}
\]
Here $\sigma$ on the free space sums its coordinates. This integral is positive as a sufficiently large negative multiple of the projection of $p$ onto $W$ satisfies all inequalities strictly. It is finite since $\sigma(w)<0$ for every nonzero $w\in W$ with $A_{R,J}w\le0$. Otherwise $p+\epsilon w$ for small positive $\epsilon$ is feasible, since $p$ has positive free coordinates. This violates maximality or puts $w\in E$. Compactness on the unit sphere gives exponential decay, and the domain in (7) lies in this cone by nonnegativity of $A$ and $a$.

The continuous volume in positive real variables $|z_j|\ge1$, with the given fixed tuple, is asymptotic to $K_{I,c} B^\beta t^{d_I}$. Indeed set $x_j=\log |z_j|$ and decompose $x=tp+y+w$ with $y\in E$ and $w\in W$. The Jacobian in log coordinates is one and that for passing to the original coordinates is $e^{\beta t+\sigma(w)}$. The active rows impose exactly the inequalities of (7). For fixed such $w$, the volume of the allowed $y$ divided by $t^{d_I}$ tends to $\operatorname{vol}_{d_I}(F_I)$ by scaling $y$ by $t$ and using the other inequalities. Their boundaries have zero measure in the face unless identically active, already handled in $R$. For $d_I=0$ the inactive constraints hold eventually. The scaled sections have uniformly bounded volume by compactness of $\mathcal P$. Dominated convergence proves the assertion.

We spell out the shell bound needed for lattice approximation and localization. For any set of indices $I'$ and $x\in t\mathcal P$ let $u=\beta t-\sigma(x)$ and suppose $x_i\le h$ on $I'$. Then $x$ is within $O(u+h)$ of $tF_{I'}$ if this face exists. Otherwise $t=O(u+h)$. To see this, write $x/t$ as a convex combination of vertices of $\mathcal P$. On every vertex outside $F_{I'}$ the nonnegative functional $\beta-\sigma(v)+\sum_{i\in I'}v_i$ is bounded below by a common positive number. Thus the total weight off the face is $O((u+h)/t)$, proving both statements. In integer log shells $j_i=\lfloor\log|z_i|\rfloor$ the same assertion applies to $j$ itself since $A\ge0$. At an integer deficit level $U=\lfloor\beta t-\sigma(j)\rfloor$ the number of such shells is
\[
 \ll (1+t)^{\dim F_{I'}}(1+U+h)^s
\]
for a nonempty face, by covering a bounded-radius neighborhood of a dilated polytope by unit cubes and then thickening. For an empty face use $O((1+t)^s)$ and $t\ll1+U+h$. Each full shell contains $O(e^{\sigma(j)})$ tuples.

For fixed $(I,c)$, requiring a further free coordinate bounded by a fixed constant contributes $o(B^\beta t^{d_I})$, by that bound since its additional coordinate face is smaller or empty. The same holds for continuous volume by the log shells. Hence integer points in any fixed system of residue classes in the free variables have the continuous leading term times their residue density and the number of sign choices. For detail, restrict first to positive magnitudes above $M$ in the free variables, with a fixed modulus $b$. Tiling by boxes of side $b$ changes each log by at most $O(b/M)$ for $M>2b$. Bound above and below by the volumes with $t$ changed by $\pm O_A(b/M)$, discarding bounded-coordinate strips, and let $M$ tend to infinity. Negative signs simply permute residue classes.

Let $\nu_\ell(I,c)$ be the fraction of tuples in $\mathbf F_\ell^J$ for which the zero-coordinate rays together with the rays of the fixed entries divisible by $\ell$ lie in a cone. Then
\[
 C_{\mathcal E}=2^{n-s}
 \sum_{\substack{(I,c)\ {\rm rich}\\\dim F_I=d}}
 2^{|J|} K_{I,c}\prod_\ell\nu_\ell(I,c).
 \tag{8}
\]
To see the local factor for a fixed tuple, apply the preceding lattice estimate at all primes up to a cutoff. Each density is positive by admissibility. Outside the primes dividing fixed entries, failure requires divisibility of at least two free coordinates by the same prime, since each single ray is a cone. Thus $1-\nu_\ell=O(\ell^{-2})$. In a log shell each such pair costs $O(e^{\sigma(j)}/\ell^2)$ even for large $\ell$, since nonzero multiples in an interval of magnitudes at most $e^{j_i+1}$ number at most $2e^{j_i+1}/\ell$. The fixed-coordinate shell bound sums these tails with cost $\ll_{I,c} B^\beta(1+t)^{d_I}\sum_{\ell>\text{cutoff}}\ell^{-2}$. This proves the fixed-slice asymptotic.

Finally deviations from the generic Boolean value on this slice have lower order. Shells having any free coordinate bounded by a fixed constant are negligible. In all other shells the affine sieve gives a relative volume saving tending uniformly to zero as that constant grows. Summing the shell bound proves the assertion for each fixed tuple.


### Localization and proof of Theorem 5

First, if a tuple at a possibly incomplete index set $I'$ is admissible and generically satisfies the event, and $F_{I'}$ is nonempty, it extends to a rich tuple on the full index set $I$ defining the same face. In fact, vary the additional coordinates $I\setminus I'$ up to $X^{\epsilon'}$ and the remaining $J$ up to $X$, using positive integers and any sufficiently small fixed $\epsilon'>0$. A fixed positive proportion are admissible, by the finite-prime sieve and the same two-coordinate tail bound in these boxes. The exceptional primes dividing the original tuple are included in the finite sieve. The affine sieve for deviations from the generic truth value gives density one for the event before imposing admissibility. If no admissible intermediate assignment were rich, the uniform small-parameter estimate applied to the $J$-variables would instead give density zero for admissible hits, a contradiction. This proves the extension claim. The case $I=I'$ needs no argument.

Write $d=-1$ if no rich tuple exists, and assign dimension $-1$ to the empty face. In a log shell order the indices by increasing $j_i$, breaking ties deterministically. Let $I_k$ be the first $k$ indices, and choose the least $k\ge0$ such that $\dim F_{I_k}\le d$. This always exists since $\beta>0$. When $k>0$ let $h$ be the $k$th smallest index value. Every admissible assignment on fewer than $k$ of these initial coordinates has generically false event on the remaining variables, by the extension claim and maximality of $d$. Thus exactly the gap argument for (6), fixing actual small signed entries and dropping the remaining coprimality conditions for upper bounds, gives
\[
 \#\{\text{admissible hits in this shell}\}
 \ll e^{\sigma(j)-c_0 h}
 \qquad(c_0>0).
\]
Here each remaining side is comparable with $e^{j_i}$ and the family is one of finitely many fixed coordinate pullbacks of the formula. When $k=0$ put $h=0$ and use the trivial shell bound.

For an empty face $F_{I_k}$ the bound $t\ll1+U+h$ gives a power saving on summing all shells, since each costs $\ll B^\beta e^{-U-c_0 h}$ and their total number is polynomial in $1+t$. This covers $d=-1$. Otherwise at fixed $U,h$ use the shell bound with $I'=I_k$ to bound the count by
\[
 \ll B^\beta(1+t)^d(1+U+h)^s e^{-U-c_0 h}.
\]
There are only finitely many orders of the indices. Consequently the tail $U+h>M$ has arbitrarily small relative contribution at the asserted scale as $M\to\infty$.

For $U+h\le M$ all coordinates identically zero on $F_{I_k}$ have bounded log index $O(1+M)$ by the vertex argument, including any outside $I_k$. We are left with a finite union of fixed tuples of the type already counted. Faces of lower dimension give lower order, as do false generic values. Distinct tuples for one face are disjoint as sets of representatives. Two distinct full index sets defining faces of dimension $d$ intersect only over a smaller face or an empty one, so overlaps are negligible by the shell bound. Thus every finite partial sum in (8) bounds the normalized liminf from below, and the total series is finite by the previous uniform upper estimate. The finite lists and vanishing tail bound the limsup by that series. Division by the exact multiplicity of the integral representatives gives (8) and completes the proof.

For example, on $\prod_i\mathbf P^{m_i-1}$ in the anticanonical height the constraints reduce to $\sum_i m_i\max_j x_{ij}\le1$. The optimizing face has $x_{ij}=u_i$ throughout each block and $\sum_i m_i u_i=1$. In the equal-dimensional Segre model this specializes to the rational case of the hierarchy above after the conventional change of height. More generally the theorem separates contributions of different coordinate faces even when the height is unbalanced. This geometric argument identifies the leading term. Theorem 7 supplies the full polynomial with a power-saving remainder by a separate argument.


## A decision problem equivalent to Hilbert's tenth problem over the rationals

The existential issue is already present in the case of one double cover. The following reduction also tests the sharpness of the zero-limit alternative for that case.

**Theorem 6.** Let $a\ge1$ vary. Give $\mathbf P^a\times\mathbf P^a$ over $\mathbf Q$ the Segre height. On the chart with all homogeneous coordinates nonzero, use the affine ratios $x=(x_1,\dots,x_a)$ and $y=(y_1,\dots,y_a)$. Consider a geometrically integral double cover
\[
 z^2=R(x,y)
\]
for a polynomial with rational coefficients, restricted to the open $R\ne0$. Let $N_R(B)$ count base points on this open having a rational lift. Deciding whether
\[
 \lim_{B\to\infty} B^{-(a+1)}N_R(B)>0
\]
is Turing-equivalent to deciding the existence of rational zeros of integer polynomials in arbitrary numbers of variables. In the negative case there is a power saving $N_R(B)=O_R(B^{a+1-\eta})$ for some $\eta>0$. The same decision equivalence holds for the anticanonical height on these products after replacing the normalizing power by $B$.

Indeed, by Theorems 1 and 4, positivity is equivalent to existence of a rational choice of one entire factor in the chart for which the specialized polynomial in the other factor is nonzero and square in the corresponding rational function field. A polynomial square in that field is the square of a polynomial over $\mathbf Q$ by unique factorization. The degree of a possible square root is bounded by the degree of $R$. Matching coefficients gives polynomial equations over $\mathbf Q$ in the fixed values and the unknown coefficients. Nonvanishing can be expressed by inverses, and finite conjunctions and disjunctions of polynomial equations by sums of squares and products over $\mathbf Q$. This proves one reduction.

Conversely, take a nonzero integer polynomial $f$ in $r$ variables, handling the identically zero input separately. Set $a=2r+1$, use coordinates $(s,u_1,\ldots,u_r,v_1,\ldots,v_r)$ in the first factor, and write $t=y_1$ in the second. Take
\[
 R=1+t\,s\,f(u_1-v_1,\ldots,u_r-v_r).
\]
The polynomial is linear of degree one in $t$ over the field of the other variables, so defines a geometrically integral double cover, étale on the specified open. Fixing the second factor cannot produce a square since the resulting polynomial has degree one in $s$. Fixing the first produces a square precisely when $f(u-v)=0$, since $s\ne0$ and a polynomial of degree one in $t$ is never a square. Every rational number is the difference of two nonzero rational numbers. Thus the positive secondary term occurs precisely when $f$ has a rational zero. This proves the equivalence. The anticanonical monomial height is the $(a+1)$st power of the Segre height.

This reduction uses existence of rational zeros over $\mathbf Q$. It makes no claim to resolve that decision problem.


## A full polynomial with a power-saving remainder

The preceding face argument identifies the leading term geometrically. A different decomposition also recovers the lower coefficients. In particular Theorem 6 has a power-saving remainder on the positive side too, since its chart is precisely the dense torus and its logarithmic degree is then zero.

**Theorem 7.** Under the hypotheses of Theorem 5 there are a real polynomial $P_{\mathcal E}$ and $\delta>0$ with
\[
 \#\{P\in T(\mathbf Q):H(P)\le B,\ \mathcal E(P)\}
   =B^\beta P_{\mathcal E}(\log B)+O(B^{\beta-\delta}).
\]
The polynomial vanishes precisely in the power-saving case of Theorem 5. Otherwise its degree and leading coefficient are $d$ and $C_{\mathcal E}$ there.

**Step 1. Differences of generic values.** Use signed integral representatives as before. For every subset $I$ of the coordinates, let $g_I(c)$ be the generic truth value in $\{0,1\}$ with the coordinates in $I$ fixed to the nonzero integer tuple $c$. Here all remaining coordinates are independent variables and admissibility is imposed later. Define
\[
 w_I(c)=\sum_{K\subseteq I}(-1)^{|I|-|K|}g_K(c_K).
\]
The actual event indicator at $z$ equals $\sum_I w_I(z_I)$ by inclusion-exclusion. For log shell indices $j_i=\lfloor\log |c_i|\rfloor$, $i\in I$, we claim
\[
 \sum_{c\ {\rm in\ shell}}|w_I(c)|
 \ll \exp\big(\textstyle\sum_{i\in I}j_i-\kappa\max_{i\in I}j_i\big) \tag{9}
\]
for a fixed $\kappa>0$, with empty maxima zero.

For $I$ nonempty choose a gap by the argument for (6) starting at the largest index in $I$. This partitions $I$ into a small part $S$ and a nonempty large part $L$, with $\min_{i\in L} j_i\gg\max_{i\in I}j_i$ and $\max_{i\in S}j_i\le(\min_{i\in L}j_i)/K_0$ for a sufficiently large fixed $K_0$. Small bounded indices require only a change of the constant. In the alternating sum we may subtract $g_{K\cap S}(c_{K\cap S})$ from every $g_K(c_K)$ because the subtracted terms cancel over subsets of $L$. For $K\cap L\ne\varnothing$ fix $c_{K\cap S}$ and apply the uniform sieve to the original event, letting the variables of $K\cap L$ vary in their shells and all still unspecified variables in auxiliary boxes of common arbitrarily large side $Y$. The proportion differing from $g_{K\cap S}$ is exponentially small in $\min_{i\in L}j_i$, uniformly for $Y$ at least the largest shell side. For each fixed assignment of $c_{K\cap L}$ the limiting density in the auxiliary variables is the truth value $g_K$, by the fixed affine sieve for deviations. If there are no auxiliary variables the value is already exact. Letting $Y$ tend to infinity proves the same bound on the proportion of assignments where the two generic values differ. Sum over the remaining coordinates and the finitely many $K$. This proves (9).

**Step 2. Coprimality and integer discrepancies.** Fix $I$, put $J=I^c$ and write $t=\log B$. Express admissibility as
\[
 \sum_{d_i\mid z_i\ \forall i}\mu_\Sigma(d)
\]
where $d$ consists of positive squarefree integers. Locally the coefficient for a prime on a subset of the coordinates is the Boolean inclusion-exclusion transform of the indicator that the subset lies in a cone. Thus the empty coefficient is one, the singleton coefficients vanish and the others are bounded in terms of $s$. In particular
\[
 \sum_d |\mu_\Sigma(d)|(\prod_i d_i)^{-a}<\infty\qquad (a>1/2). \tag{10}
\]
For each $d$ sum $w_I(c)$ over the shell $j$ subject to $d_i\mid c_i$ on $I$. Combining (9) with the elementary multiple count by geometric interpolation gives
\[
 \sum_{\substack{c\ {\rm in\ shell}\\d_i\mid c_i,\ i\in I}}|w_I(c)|
 \ll e^{\sum j_i-\kappa\max j_i/4}\prod_{i\in I}d_i^{-3/4}. \tag{11}
\]

The remaining signs contribute $2^{|J|}$. For $i\in J$ write $|z_i|=d_i n_i$ with $n_i\ge1$. In log coordinates decompose the counting measure of positive integers exactly as
\[
 \sum_{n\ge1}\delta_{\log n}=e^x\,dx+\nu,\qquad x\ge0.
\]
The discrepancy $\nu$ is a locally finite signed measure. On every bounded interval, with any endpoint conventions, $|\nu(\text{interval})|\ll1$ by the floor function. Its total variation on $[h,h+1)$ is $O(e^h)$. Expand the product of these measures and let $V\subseteq J$ be the set of discrepancy variables with measure $\nu$, restricted to unit shells $[h_i,h_i+1)$, $i\in V$. The variables $U=J\setminus V$ are integrated continuously.

Consider a single block with indices $I,d,j,V,h$, including the weights $w_I(c)$ and $\mu_\Sigma(d)$, the divisibility conditions and the continuous and discrepancy measures. Denote its contribution by $D(t)$. The global multiplicity and sign constants may be inserted at the end. Set
\[
 R_0=1+\sum_{i\in I}j_i+\sum_{i\in V}h_i+\sum_{i=1}^s\log d_i .
\]
For some fixed $\xi>0$ and all $t\ge1$ we have
\[
 |D(t)|\ll e^{\beta t}(1+t)^s
 |\mu_\Sigma(d)|(\prod_i d_i)^{-2/3}e^{-\xi R_0}. \tag{12}
\]
Indeed, if $V$ is nonempty integrate first in a variable of largest $h_i$. With all others fixed, the constraints cut out an interval, so this costs $O(1)$ in place of $O(e^{\max h_i})$. For every remaining contribution the continuous variables $x_U$ satisfy
\[
 \sigma(x_U)\le\beta t-\sum_{i\in I}j_i
                  -\sum_{i\in J}\log d_i-\sum_{i\in V}h_i,
\]
because the total log vector lies in $t\mathcal P$. The continuous log volume is $O((1+t)^s)$. Apply total variation to the other discrepancy variables and (11) to the fixed entries. This yields the savings $e^{-\max h_i-\kappa\max j_i/4}$, together with $\prod_{i\in I}d_i^{-3/4}\prod_{i\in J}d_i^{-1}$. These imply (12), also with empty sets. By (10), summing (12) over $R_0>c t$ for any fixed $c>0$ gives a power saving.

**Step 3. Continuous integrals with shifted faces.** For fixed entries and discrepancy variables the remaining integral is
\[
 \int_{\{x_U\ge0:\ A_U x_U\le t\mathbf1-b\}}
 e^{\sigma(x_U)}\,dx_U ,
\quad
 b=A_I\log |c|+A_J\log d_J+A_V x_V .
\]
Here $A_U$ means the specified columns. We have $0\le b_m\ll R_0$. For $t\ge K R_0$ with a sufficiently large fixed $K$, this integral is
\[
 e^{\beta t}Q_b(t)+O\big((1+t)^s e^{(\beta-\omega)t+C R_0}\big) \tag{13}
\]
for a fixed $\omega>0$ and a polynomial $Q_b$ of degree at most $s$, possibly zero. The formula includes $U=\varnothing$, when the integral is one.

Here is a justification uniform even on walls of the parameter chambers. For $U\ne\varnothing$ and $t\ge KR_0$ with $K$ sufficiently large, the shifted polytope is compact and full-dimensional, since $t\mathbf 1-b>0$ and every free column has a positive entry. Intersect any independent set of $|U|$ supporting hyperplanes, including the coordinate planes. Its candidate vertex has form $t v+w(b)$ with $v$ fixed and $w$ linear. In every remaining inequality the sign is independent of $t$ in the stated range, because a nonzero coefficient of $t$ dominates the shift and a zero coefficient leaves only the shift. Take a common $K$ over the finite lists. Thus vertex incidences and face directions are constant in $t$ for fixed $b$, and each feasible $v$ is a vertex of the unshifted polytope on $U$. Its extension by zeros lies in $\mathcal P$, so $\sigma(v)\le\beta$ with a fixed gap for strict inequality.

To integrate on any positive-dimensional face where $\sigma$ is nonconstant, apply the divergence theorem in its affine span to $e^\sigma\nabla_{\rm face}\sigma/\|\nabla_{\rm face}\sigma\|^2$. The integral reduces to a linear combination of facet integrals with coefficients from a fixed finite set, since all directions are fixed. On any face where $\sigma$ is constant the integral is that exponential times face volume. Such volumes are polynomials in $t$ of degree at most $s$, by a fixed pulling triangulation and determinants in the affine direction space. The signs of the nondegenerate determinants cannot change in the stated range of $t$. All volumes are $O((1+t)^s)$. This expresses the integral as a sum of exponentials $e^{t\sigma(v)+\sigma(w(b))}$ times polynomials. Group the terms with $\sigma(v)=\beta$ and bound the others to obtain (13). All constructions use finitely many linear comparisons in $b$ and are measurable.

**Step 4. Interpolation and summation.** Integrate (13) over the bounded discrepancy shells and sum over the fixed entries. Total variation and trivial counting on these shells cost at most $\exp(O(R_0))$. Increasing $K$ absorbs this exponential and the polynomial loss into the fixed gap in (13). For $t\ge KR_0$ we obtain
\[
 e^{-\beta t}D(t)=Q_{I,d,j,V,h}(t)
      +O\big(|\mu_\Sigma(d)|(\prod_i d_i)^{-2/3} e^{-\omega' t}\big)
\]
with $\omega'>0$ uniform and degree at most $s$. The factor $(\prod d_i)^{-2/3}$ can be inserted since its reciprocal is at most $e^{2R_0/3}$.

Evaluate at $s+1$ consecutive arguments starting at $KR_0$. Estimate (12) and polynomial interpolation at these arguments bound every coefficient by
\[
 \ll |\mu_\Sigma(d)|(\prod_i d_i)^{-2/3} e^{-\xi' R_0}
\]
for some $\xi'>0$. Indeed the interpolation matrix for consecutive arguments costs only a polynomial in $1+R_0$ for fixed degree. These bounds are summable with exponential tails by (10). Sum all block polynomials with the sign and multiplicity constants. At a given $t$, the blocks with $R_0\le t/K$ have total normalized approximation error exponentially small by (10) and the polynomial number of shell indices $j,h$. The remaining blocks and the tails of their polynomials are exponentially small by (12) and the coefficient bound. This proves Theorem 7.


## Check on a split quadric

On $\mathbf P^1\times\mathbf P^1$ over $\mathbf Q$ with the standard Segre coordinates, the height is the product of the two heights. The full ambient coefficient in (3) is $8/\zeta(2)^2$. Indeed $p=2,t=1,q=0$, the normalized first direction $\theta$ lies on the Euclidean circle, and $v(\theta)=4/\|\theta\|_\infty^2$. Radial integration gives $W=16$ in (3). Equivalently, on the dense torus the number of rational slopes of height exactly $k$ is $4\varphi(k)$ for $k>1$ and two for $k=1$. The sum through $T$ is $2T^2/\zeta(2)+O(T\log(2T))$, giving the same leading coefficient by convolution.

Require now that the first slope be a square, with both slopes still nonzero and finite. Each permissible first slope has two rational square roots and $H(v^2)=H(v)^2$. Thus the count is
\[
 \frac{B^2}{\zeta(2)}\left(\frac{4\zeta(3)}{\zeta(4)}-2\right)
 +O(B(\log(2B))^2).
\]
Indeed sum the preceding one-dimensional estimate at $T=B/H(v)^2$ over roots of height at most $\sqrt B$, dividing by two. Completing the leading sum over all roots costs $O(B)$ by the exact shell count. Only the first-factor fibers with square slope are rich, and this calculation sums their coefficients directly.

As a numerical check, set $m(1)=2$, $m(k)=4\varphi(k)$ for $k>1$ and evaluate $\tfrac12\sum_{k\le\sqrt B}m(k)\sum_{\ell\le B/k^2}m(\ell)$ by an integer totient sieve. The first forty values of $m$ were checked by enumerating coprime pairs. The predicted normalized limit is approximately $1.484865679744$.

| $B$ | Exact count | Count divided by $B^2$ |
| ---: | ---: | ---: |
| 100 | 14,946 | 1.4946 |
| 10,000 | 148,492,778 | 1.48492778 |
| 1,000,000 | 1,484,865,665,586 | 1.484865665586 |

## Context and scope

* [The projective-cover paper, version 2](https://certxiv.org/abs/certxiv:2612.00100v2) motivates Corollary 3. Here the arguments start on the split quadrics themselves. The unconditional conclusions concern counts on the indicated varieties and associated specialization events. They do not prove an unconditional sharp bound for all covers of projective space.
* Batyrev and Tschinkel, [Height zeta functions of toric varieties](https://webdoc.sub.gwdg.de/pub/math/2006/tschinkel/4-math96.pdf), give the ambient asymptotic in much greater generality. Pieropan and Schindler, [Hyperbola method on toric varieties](https://arxiv.org/abs/2001.09815), develop a polytope method for split toric varieties, with applications to Campana points. The ambient toric asymptotic and the use of optimizing faces themselves are established techniques.
* Browning and Loughran, [Sieving rational points on varieties](https://research-information.bris.ac.uk/files/144396662/Sieves4.pdf), Theorem 1.2, give zero density of thin sets under equidistribution for almost Fano varieties. Paredes and Sasyk, [Effective Hilbert's irreducibility theorem for global fields](https://arxiv.org/abs/2202.10420), study effective bounds with explicit dependence on the polynomial. The additional question pursued here is which faces govern the asymptotic of a prescribed finite Boolean event and whether its count admits a power saving if no face contributes.
* The inverse criterion is existential. It does not decide the presence of rational tuples with the prescribed generic behavior. The leading coefficient need not be effectively computable by the arguments here. Neither a full literature priority check nor a referee report is implicit in these comparisons.
