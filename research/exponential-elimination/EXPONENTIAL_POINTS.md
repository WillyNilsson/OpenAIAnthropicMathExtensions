# Exponential points on moving torus fibers

**Research note, 15 December 2026.** ChatGPT developed this argument under Willy Nilsson's direction. The evidence is a written proof candidate. It has no Lean formalization or independent expert review. Novelty is unresolved. The result below addresses explicitly restricted cases of Zilber's exponential-algebraic closedness problem. It leaves the general problem open.

## Question and claim

For a complex algebraic variety $V$ in $\mathbb C^n\times T$, $T=(\mathbb C^*)^n$, when are the points $(z,\exp z)$ Zariski dense in $V$? Exponentiation acts coordinatewise. We treat fibers that move algebraically with the additive coordinates, including cases with nonlinear additive projection. Our input at the last stage is Gallinaro's result for a product of a linear space with a torus subvariety [G]. The tropical and analytic argument below concerns passage to this product and back.

Let $V$ be closed irreducible of dimension $n$, with $X$ the closure of its additive projection, $1\le d=\dim X<n$, $r=n-d$. Write $W$ for its geometric generic fiber over $X$, of pure dimension $r$. Write $\Sigma=\operatorname{Trop}_0(W)$ for the fan over the trivially valued function field, with **growth sign**, so $a$ means normalization of the torus coordinates by $\exp(-ta)$ as $t\to+\infty$. Equivalently a Laurent polynomial uses the maximal weight terms. For coefficients of order $t^b$ the logarithmic scale uses maximal $b+\langle a,m\rangle$ for monomial $m$. Let $Y$ be an irreducible reduced component of the cone at infinity of $X$, the cone over the intersection of its projective closure with the hyperplane at infinity. Call $Y$ additively free when no nonzero integer linear form vanishes identically on it.

**Theorem.** Under any of the following conditions there are solutions $(z,\exp z)\in V$ with arbitrarily large $\|z\|$ outside each prescribed proper Zariski closed subset of $V$.

1. $Y=L$ is an additively free complex linear space and some maximal cone $\sigma$ of $\Sigma$ has span $U$ with $L\oplus U_{\mathbb C}=\mathbb C^n$.
2. $d=n-1$, $Y$ is additively free, and for some ray with direction $v$ of $\Sigma$ the projection of $Y$ along $\mathbb C v$ is dominant. Here one may subdivide a line into rays. For $Y=Z(G)$ with $G$ irreducible homogeneous, dominance just means $\partial_vG\not\equiv0$. In particular this holds in every nonzero direction if the projective hypersurface is smooth of degree at least two.
3. More generally, $Y$ is additively free, and for some maximal cone $\sigma$ of $\Sigma$ with span $U$, the real quotient $p:\mathbb R^n\to\mathbb R^n/U\simeq\mathbb R^d$, complexified with the same notation, has a local holomorphic inverse branch $w$ on $Y$ over a neighborhood of an open patch of $i\mathbb R^d$, with $\operatorname{Re}w(i\eta)\in\sigma$ throughout that patch. We require $Y$ smooth along the branch and $p$ there étale.

Thus one cone-direction test suffices. No genericity assumption on the dependence of the fibers on $x$ is needed beyond the indicated test. The proof uses complex geometry and takes no arithmetic conjecture as a premise.

### Why these cases reach beyond a product

For instance take $n=3$ and
$$
 z_1^2+z_2^2+z_3^2=1,\qquad
 y_1+y_2+y_3=z_1,\qquad
 y_1+2y_2+3y_3=z_2.
$$
Over the quadric the fibers are open subsets of affine lines, parametrized by $s=y_3$ with $y_2=z_2-z_1-2s$ and $y_1=2z_1-z_2+s$. This gives irreducibility and dimension three. Both the additive surface and the moving constraints are genuine. The direction $(1,1,1)$ occurs as $s$ grows. The top quadric is smooth projectively and irreducible. The theorem supplies Zariski dense solutions of two coupled exponential equations on this affine quadric. The projection to the torus is dominant as well, since $y$ fixes $z_1,z_2$ and $z_3$ satisfies one quadratic equation.

A ramified example replaces the quadric by $(z_1+\sqrt2 z_2+\sqrt3 z_3)^2=z_1$, with the same two torus equations. The additive surface is irreducible by a linear change of coordinates. Its cone at infinity is a double plane whose reduced support is free and transverse to the same ray. Its first correction generally has size $t^{1/2}$, too large for a logarithmic correction alone.

## Proof

We give details of four steps because losing a dimension of the limiting fiber, a torus phase, or an exceptional component would invalidate the transfer.

### 1. Finding an admissible direction

Case 2 implies case 3. On a nonempty Zariski open set in the quotient there are local inverse branches by generic finiteness and characteristic zero. The imaginary real form is Zariski dense, so choose an open patch there. On it $\operatorname{Re}w$ is a real multiple of $v$. If that multiple ever differs from zero, shrink and use $w'(q)=-w(-q)$ on the reflected patch if needed. If identically zero, use the zero face.

For case 1 we use two elementary facts about finite positive balanced polyhedral complexes. Real subspaces below need not be rational. Use Euclidean weights, so positive multiples of the outward unit conormals at a codimension-one face sum to zero. For lattice weights this amounts to multiplying each facet weight by the covolume of its tangent lattice.

**Escape lemma.** Let $\Delta$ be a finite positive balanced complex of pure real dimension $m$ in a real Euclidean space and $\Omega$ a constant complex-valued alternating $m$-form nonzero on at least one facet. Then some facet on which it is nonzero has recession cone of dimension $m$.

For $m=0$ this is immediate. Otherwise orient each facet $P$ by a unit tangent multivector $\xi_P$. The complex chain with coefficient $c_P\Omega(\xi_P)$ on $P$ is closed, by balancing at each face. Here $c_P$ denotes Euclidean weight. Its integral against $\bar\Omega$ in a radius $R$ ball equals
$$
 M(R)=\sum_P c_P|\Omega(\xi_P)|^2\,\operatorname{vol}_m(P\cap B_R).
$$
Apply Stokes with $\iota_x\bar\Omega/m$, where $x$ is the radial vector. On $P$ write $x=x_T+x_\perp$ for the split along its tangent plane. The second term is constant on $P$. The tangential term on a generic sphere contributes $c_P|\Omega(\xi_P)|^2 |x_T|/m$ per unit boundary area. The radial coarea formula for $M'(R)$ has factor $R/|x_T|$, with $|x_T|^2=R^2-O(1)$. The perpendicular term is bounded per unit boundary area. Finitely many facets and omission of zero coefficients give, for almost all sufficiently large $R$,
$$
 m M(R)\le (R+C) M'(R).
$$
Since $M$ is locally absolutely continuous and positive from some radius on, integration gives $M(R)\gg R^m$. A polyhedron with recession dimension $j$ is a bounded polytope plus its recession cone, hence contributes only $O(R^j)$. This proves the lemma.

Put $B=\operatorname{Re}L$, $k=\dim_{\mathbb R} B$, $m=k-d$. Translate $B$ generically to meet the relative interior of the given complementary facet of $\Sigma$. This is possible since $B+U=\mathbb R^n$. The transverse slice $\Delta=\Sigma\cap(B+b)$ is a positive balanced complex of dimension $m$. For precision, weight each transverse facet by its original Euclidean weight times the normal Jacobian of projection from its tangent plane to $B^\perp$. To see balancing, project the original balance at the unsliced wall to $B$ along the wall tangent, modulo its intersection with $B$. Each projected unit normal has length equal to the ratio of the facet and wall projection Jacobians, by the volume formula, giving the assertion.

Take $\Omega$ pulled back from a nonzero complex volume form on $B_{\mathbb C}/L$, of dimension $m$. It is nonzero on the sliced initial facet since $L\cap U_{\mathbb C}=0$. By the lemma there is a facet with span $U'$ in the original fan for which $L\cap U'_{\mathbb C}=0$ and $B\cap\sigma'$ contains a relatively open set of $B\cap U'$. Indeed the recession cone of the slice is $B\cap\sigma'$, and a failure of complementarity would give a kernel in $(B\cap U')_{\mathbb C}$. The real-part map from $\{l\in L:p(l)\in i\mathbb R^d\}$ onto $B\cap U'$ is surjective, where $p$ now quotients by $U'$. Since $p|_L$ is an isomorphism, this proves case 3.

We work from now on in case 3. Shrink the imaginary patch so that $\operatorname{Re}w$ lies in the relative interior of a fixed face $\tau\subset\sigma$. Such a subpatch exists by finitely many faces. Choose a general point $w$ of the patch. More precisely, the patch is Zariski dense on $Y$ by holomorphic uniqueness on a real form. Thus we can avoid finitely or countably many proper algebraic subsets by Baire's theorem. For $L=T_wY$, the locus of points where a given integer form kills $L$ is proper, since $w\in T_wY$ and $Y$ is free. We may assume $L$ additively free and $L\oplus U_{\mathbb C}=\mathbb C^n$.

Again write $B=\operatorname{Re}L$, $k=\dim B$, $m=k-d$. Then
$$
 D=B\cap U,\quad \dim D=m,\quad D\subseteq K=\operatorname{span}_{\mathbb R}\tau.
$$
The inclusion holds by differentiating $\operatorname{Re}w(i\eta)\in K$. The derivative image is exactly $D$, since $p|_L$ is an isomorphism and $\operatorname{Re}p(l)=0$ iff $\operatorname{Re}l\in U$.

### 2. Keeping the torus fiber at successive scales

We recall the precise tropical inputs [T]. Tropicalizations are positive balanced polyhedral complexes. At a weight in the tropicalization the unvalued fan of the initial degeneration is the local star. In the nontrivially valued case the recession fan is the tropicalization over the same field with trivial valuation. These statements follow respectively from Gubler, Theorem 13.11, Proposition 10.15, and Corollary 10.17 with the height-zero slice of the homogenized Gröbner fan. Use subdivisions compatible with Gröbner cones in step 1. In particular at $\operatorname{Re} w$ the initial degeneration is invariant under the subtorus of the rational space $K$. Its fan has $K$ as a space of translations and contains a full-dimensional cell with span $U$.

We need the following simple consequence of balancing. Let $\Lambda$ be a pure $r$-dimensional positive balanced complex with lineality containing $K$ and a facet whose direction $U_0$ satisfies $B+U_0=\mathbb R^n$. Then for every $c\in\mathbb R^n$ some point of $c+B$ lies in the **closed** support of a facet with that transversality. Here $D\subset K$ has dimension $m=k-d$. Quotient by $D$ and project to $\mathbb R^n/B$. Source and target have equal dimension $r-m=n-k$. The images of full-rank facets cover the target. Indeed the sum of their positive weights times absolute linear Jacobians above a generic point is constant. Across a projected wall the jump is zero by balancing, obtained by applying the target determinant to the wall tangent frame and each outgoing normal. Lower-dimensional walls can be avoided by a generic path. This sum is positive somewhere by hypothesis, and finitely many closed polyhedral images suffice to pass to all points. The case $n=k$ is immediate. Quotients here use cells saturated by lineality, or equivalently the product of a quotient decomposition with the lineality space.

For any such facet $U'$ we have $B\cap U'=D$, since $D$ lies in the lineality and dimensions agree. Therefore $L\cap U'_{\mathbb C}=0$, by $L\subseteq B_{\mathbb C}$ and $D\subset U$. At the point selected in this way the local star still has a complementary facet and retains $K$ as lineality. This remains true for successive initial degenerations because invariance under the same subtorus is preserved by diagonal rescaling. It also applies on passing to a nontrivial valuation, since a full-dimensional transverse recession cone belongs to a full-dimensional transverse cell. One can choose subdivisions saturated by $K$ by taking the torus quotient first.

### 3. Constructing the local limit

Fix any proper closed $F\subset V$. Shrink the base to a nonempty open set where the projective closures of $W_x$ and of the forbidden fibers $F_x$ in $\mathbb P^n$ form flat families, and $X$ is smooth. This uses generic flatness, taking closures over the base before shrinking. The forbidden generic fiber is empty or has dimension $<r$. Retain the Hilbert points of both families in equivariant Plücker embeddings, each with a finite list of rational-function coordinates on $X$. Choose nonzero lists on the shrunken open set. All generic choices of $w$ in step 1 can be taken after these finite data are fixed.

Near a general point of $Y$ at infinity we can choose a local analytic family
$$
 x=t\Phi(s,q),\quad s=t^{-1/e},\quad p\Phi(s,q)=q,\quad \Phi(0,q)=w(q),
$$
with $t>0$ large and $q$ near $q_0=pw$. Here $e$ is a positive integer. To see this, take the closure of $(a,ax)$ for $a\ne0,x\in X$ and normalize it. The special fiber has support the cone at infinity, by homogenization. At a general point of a divisor lying over $Y$, the normalization and reduced divisor are smooth and the divisor projects étale locally to the $q$-space by generic separability. The function $a$ is a local equation to some power $e$ times a unit. Choose this divisor equation $h$ algebraically on a suitable open set and write $a=h^e H$. After passing to an étale cover adjoining an $e$-th root of the unit $H$, take $s=h H^{1/e}$ and choose a general lift of the point on the divisor. Use the inverse function theorem with the coordinates $(s,q)$ on this cover. Each nonzero rational function among the Hilbert coordinates is then $s^j$ times a holomorphic unit, after avoiding its other zero and pole divisors. Do the same for any prescribed base exclusions. Thus the leading coefficients and orders at $s=0$ are unchanged by **any** choice $q\to q_0$.

Use
$$
 q=q_0+\sum_{j=1}^{e-1}s^j q_j+s^e\log(t)q_*+s^e u,\qquad u\in\mathbb C^d
$$
for $u$ in bounded sets. With $A=\partial_q\Phi(0,q_0)$ an isomorphism onto $L$, Taylor expansion gives
$$
 x_t(u)=tw+\sum_{j=1}^{e-1} t^{1-j/e}(b_j+Aq_j)
             +\log(t)Aq_* + b_e+Au+o(1).
$$
Each $b_j$ depends only on the preceding choices. The error tends to zero locally uniformly in $u$.

Work over the extension of the rational function field of $X$ obtained by adjoining the extra scaling variable $a$. The divisor above defines a discrete valuation there with $\operatorname{val}(a)=1$, so $s$ has order $1/e$ in the local extension. First use **trivial** valuation for all strictly positive powers of $t$. Start with the initial degeneration at $\operatorname{Re}w$. For each $j<e$ choose $q_j$ by step 2 so that $\operatorname{Re}(b_j+Aq_j)$ lies on a complementary closed facet of the current fan, then take that initial degeneration. Finally take the valued tropicalization of the resulting torus variety, with coefficients ordered by their powers of $t$. Use step 2 with $c=0$ to choose $q_*$ so that $\operatorname{Re}(Aq_*)$ lies on a complementary closed facet, and take this valued initial degeneration. The final unvalued fan still has a facet complementary to $L$.

Here are details on identifying the analytic limit with these operations. For the projective family use torus eigen-coordinates on its Hilbert embedding, in degree sufficiently large for the fixed Hilbert polynomial. In diagonal rescaling each coordinate is multiplied by a character. We use the action on the homogeneous ideal by inverse pullback, so normalizing points by $\exp(-ta)$ gives weights $+\langle a,m\rangle$ on equation monomials. A limit first retains the coordinates of largest scaling exponent, then repeats on the tied coordinates for the next positive power of $t$, and finally maximizes the logarithmic exponent including the order of the coefficient. Divide by the winning common factor. This is precisely successive Hilbert limits under the indicated weights. For rational weights the statement follows by the one-parameter flat limit over a valuation ring, and restriction to the torus gives the initial degeneration by contraction of its ideal on the torus chart. Projective boundary components remain on the boundary under any further diagonal scaling. Real weights give the same rule by choosing rational weights in the same relatively open polyhedral cells of the Gröbner and Plücker decompositions, using the rational coefficient orders and a consistent choice of roots of the local rescaling parameter. At the valued step, leading functions on the divisor are evaluated at the chosen general point above $w$. We may take this point generic over a countable algebraically closed field containing all defining data. Indeed all Hilbert coordinates, the finite type varieties and the divisor descend to such a field. Nonzero residues defined there stay nonzero, and selecting subsets of torus eigen-coordinates introduces no extra scalar coefficients. Equivalently, on those data specialization embeds the residue function field in $\mathbb C$. This includes the finite residue extension from adjoining the root of $H$ on the étale cover. Hence the resulting fan is preserved. These procedures apply over the geometric generic fiber by extension of the valuation. The same Hilbert-limit rule applies to $F$, without any transversality requirement.

Set $a_t=x_t(0)$. Pass to a subsequence so that the compact phase $\exp(-i\operatorname{Im}a_t)$ converges. The Hilbert points of
$$
 \exp(-a_t)W_{x_t(u)},\qquad \exp(-a_t)F_{x_t(u)}
$$
now converge locally uniformly in $u$ to constant projective fibers, whose torus parts we denote $W_\infty,F_\infty$. Indeed the preceding weight comparison accounts for the positive powers and $\log t$, and the constant term and limiting phase act by one fixed torus translation. Such translation preserves an unvalued fan. The additive graph in the rescaled coordinates is $\exp(x_t(u)-a_t)\to\exp(Au)$. The constancy of the limiting fibers in $u$ uses the unit expansions above. A limit at a single base point alone would not justify this step.

### 4. Finding and lifting an isolated intersection

Choose an irreducible component $Z$ of the reduced torus limit whose fan contains a full-dimensional piece in the complementary direction $U'$. Such a component exists by the finite union property and the bound $\dim W_\infty\le r$. Then $\dim Z=r$, and $L\times Z$ is rotund. In fact for each integer matrix $M$ of rank $a$, the monomial image of $Z$ has dimension at least $\dim M U'$ by tropical projection, and $\dim ML+\dim M U'\ge a$ by complementarity. The first inequality also follows by restricting valuations to monomials and using the dimension theorem for tropicalizations. Since $L$ is additively free, Gallinaro [G, Corollary 8.10] gives Zariski density of $\exp(L)\cap Z$ in $Z$.

We need an isolated intersection. The map $(l,y)\mapsto y\exp(-l)$ on $L\times Z$ is open on a nonempty Zariski open set by [G, Proposition 3.7 and the surrounding open mapping criterion]. Its differential has full rank somewhere on the smooth locus, by the open image and Sard's theorem. This rank depends only on $y$ and is a Zariski open condition, since it is determined by $L$ and the logarithmic tangent of $Z$. Use density to choose $y_0=\exp(Au_0)$ there, away from other components and from $F_\infty$ of dimension $<r$. Then $(u_0,y_0)$ is an isolated zero of $y-\exp(Au)$ on the limiting product.

For clarity, take a small closed ball about this zero in $(u,y)$-space, with no limiting zeros on its boundary and avoiding the limiting forbidden family. For all sufficiently large members of our subsequence the moving family in the ball still avoids the forbidden family near the zero, and $y-\exp(x_t(u)-a_t)$ is bounded away from zero on its boundary by a common positive constant. Both assertions follow by compactness, uniform convergence and closedness of the universal Hilbert incidence. There are points of the moving family at $u=u_0$ tending to $y_0$, because the universal family is flat and flat morphisms of complex spaces are open [A]. The moving family has pure local dimension $n$ on the torus, since for fixed $t$ the parameter map $u\mapsto x_t(u)$ is a local chart and the family there is a translate of $V$.

Restrict the indicated difference map to the preimage inside the ball of a small open target ball about zero below the boundary bound. It is proper by the boundary bound, nonempty by the approximating points, and has finite fibers since compact analytic subsets of a ball are finite. Its image is therefore closed analytic of full dimension by the proper mapping theorem and dimension formula. It fills the target ball. This proves existence of a zero for all sufficiently large members of the subsequence, with no assumption that the limiting schemes are reduced. Undo the translation. As $x_t(u)/t\to w\ne0$ on this ball, the resulting solutions escape to infinity outside $F$. This completes the proof.

## Equivalent geometric condition in case 1

The complementary cone test of case 1 is equivalent to rotundity of $L\times W_0$ for some geometric component $W_0$ of $W$. Rotundity here means that for every rank-$a$ integer matrix $M$, $\dim ML+\dim\overline{M(W_0)}\ge a$, using monomial action on $W_0$. All dimension and trivial-valuation statements can be checked over $\mathbb C$ by first taking data over a countable field, then embedding the algebraic closure of its function field into $\mathbb C$. One direction is the tropical projection argument of step 4.

For the converse, work over $\mathbb C$ and let $P$ be an $r\times n$ matrix with kernel $L$. The differential argument in step 4 applied to $L\times W_0$ gives a nonzero rational top form
$$
 \omega=\bigwedge_{j=1}^r\left(\sum_i P_{ji}\,d\log y_i\right)
$$
on the smooth locus. Use a smooth projective resolution of a compactification with the zeros and poles of the $y_i$ supported on a simple normal crossings divisor, by resolution of singularities in characteristic zero.

We record why a nonzero top form that is a constant linear combination of wedges of logarithmic differentials of rational functions has a nonzero iterated residue of full length. If all first residues vanish the form is holomorphic, since all its poles are logarithmic. In this case integrate $\omega\wedge\bar\omega$ using a smooth cutoff vanishing near the divisor. For each wedge in the first factor, the corresponding integrand without the cutoff is the exterior derivative of
$$
 \log|f_1|^2\,d\log f_2\wedge\cdots\wedge d\log f_r\wedge\bar\omega
$$
on the complement. The antiholomorphic derivative term vanishes by top degree. Use a product cutoff that changes from zero to one where a smooth norm of a local divisor equation is between $\varepsilon$ and $2\varepsilon$, with derivative bounded by $O(1/\varepsilon)$ there. In a normal crossings chart the derivative term in direction $z_j$ forces the remaining differentials to omit $dz_j$, leaving at most one factor $1/|z_i|$ per other variable. The component in other directions from the smooth metric has bounded derivative and permits a single $1/|z_j|$. The resulting error is $O(\varepsilon(1+|\log\varepsilon|))$ by polar integration. Thus the integral is zero, contradicting positivity after multiplication by the usual constant phase. Some residue is nonzero. Taking that residue gives another constant linear combination of wedges of logarithmic differentials on the divisor. In a local equation $h$ for it, replace each $f_i$ by $f_i h^{-\operatorname{ord}(f_i)}$ before restricting the unit parts. The residue depends only on the combined wedge and these restrictions are rational functions on the divisor. Repeat. If the rational functions in an intermediate expression have extra poles, resolve their union afresh for the Stokes contradiction only. A nonzero holomorphic top form pulls back to a nonzero holomorphic top form there. Thus the original intermediate form itself cannot be holomorphic, so a nonzero residue exists on its original divisor. All iterated poles lie on intersections of the original normal crossings components because residues of logarithmic forms are logarithmic there.

At the resulting deepest stratum let $v_1,\ldots,v_r$ be the vectors of orders of $(y_i)$ along the meeting divisors. The full residue equals $\pm\det[Pv_1,\ldots,Pv_r]$, so it is nonzero. The cone generated by $-v_j$ is in the growth-sign tropical fan. Indeed one can approach the stratum with positive integral orders in its local parameters and take the resulting growth vectors, then rescale and close. The map to the torus obeys the equations of $W_0$ wherever the coordinates are units. This cone has dimension $r$ and complementary span, so a maximal fan cone with that span exists. This proves the equivalence.

## Boundary of the result

An additively free variety need not have an additively free component at infinity. For example $X=\{(s,s^2):s\in\mathbb C\}$ has the rational vertical line as its cone at infinity. Even for a free linear additive projection, joint rotundity of $V$ may hold through dependence on the base that disappears on passing to the generic fiber. Consider
$$
 z=(s,\sqrt2s,t),\quad y=(t,t+1,u),\quad t(t+1)u\ne0.
$$
The torus projection is not dominant, but the variety is free and rotund. Indeed every rank-one or rank-two additive projection has dimension at least one, and in the rank-two case where its dimension is one both rows must have zero third coordinate. Then some monomial in $t,t+1$ varies independently of $s$. Rank three preserves the full dimension. The torus fiber direction $e_3$ lies in the additive plane. Consequently the complementarity condition fails. A general proof must deal with such dependencies and with more general directions at infinity.

The new step proposed here is a sufficient criterion for a moving family. Gallinaro's linear-product theorem, the dominant-additive-projection theorem [AKM], and the cited tropical and analytic inputs belong to their authors. This note does not claim that these restricted cases have been independently confirmed as new. It does not derive general exponential closedness, quasiminimality, or strong exponential closedness. No use of the truth of Schanuel's conjecture enters the analytic argument.

## Sources

* [G] F. Gallinaro, [Exponential sums equations and tropical geometry](https://arxiv.org/abs/2203.13767), Selecta Mathematica 29, 49 (2023), especially §§3 and 8. [Published version](https://doi.org/10.1007/s00029-023-00853-y).
* [AKM] V. Aslanyan, J. Kirby, V. Mantova, [A geometric approach to some systems of exponential equations](https://arxiv.org/abs/2105.12679), IMRN 2023, 4046–4081.
* [T] W. Gubler, [A guide to tropicalizations](https://arxiv.org/abs/1108.6126), especially §§8–10, 12–13. His valuation sign is converted to the growth convention throughout.
* [A] G.-M. Greuel, C. Lossen, E. Shustin, [Introduction to Singularities and Deformations](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/greuel.pdf), Springer 2007, I §1 on flatness and Theorem 1.84 on Douady's openness theorem. We also use the standard proper mapping and dimension theorems for complex analytic spaces.
