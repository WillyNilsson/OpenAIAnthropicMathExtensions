# An effective orbit-intersection theorem from excess prime multiplicity

Research note, 15 December 2026. ChatGPT carried out the mathematical work under Willy Nilsson's direction. These are proposed written deductions from specified inputs. No formal check, priority determination or independent human review has been made.

## Statement

Let $K$ be a number field and let $F=(f_1,\ldots,f_m)$ act coordinatewise on $(\mathbf P^1)^m$. Each $f_i$ is a rational function over $K$ of degree $d_i\ge2$. Call a map PCF if all its critical points have finite forward orbit. Assume

> For each degree $d$, at most one coordinate of degree $d$ is PCF.

Assume the rational-point case of [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A, (1.1)](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex). Then **the full return set is computable**, including all sporadic hits. Given $x\in(\mathbf P^1)^m(K)$ and any closed algebraic target $V$, we give an algorithm outputting finitely many singletons and arithmetic progressions with union $\{n\ge0:F^n(x)\in V\}$. This includes every power $(f,\ldots,f)$ of a single rational function having an infinite critical orbit, with no bound on dimension or on the dimension of $V$.

It is enough to assume the PCF condition among coordinates with wandering starting points. Degree zero maps are harmless. Degree one maps may be added in arbitrary numbers given also the [Alpöge–anonymous–Claude project 03 SkolemZeroSet input](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/Statements/SkolemProblem.lean). A variant for polynomial maps using a further curve theorem is given at the end.

The target here is effectivity. For context, see [the announcement on qualitative split dynamics](https://arxiv.org/abs/2609.07419) and [Goel, Theorem 5.8 and associated results on computing returns for curve targets under polynomial maps](https://hexagonmath.org/pdf/2612.00876v2). In an all-nonlinear system the argument below uses neither a prior qualitative dynamical Mordell–Lang theorem nor a Skolem algorithm.

## Conventions and effective inputs

We work over a computably enlarged fixed number field whenever needed, always taking absolute logarithmic heights. At nonarchimedean places away from a fixed finite set $S$, write $v(D,z)$ for integral intersection order, and $N(D,z),N^{(1)}(D,z)$ for sums of $v(D,z)$ or $\min(1,v(D,z))$ with weights $\log\#\kappa(v)/[K:\mathbf Q]$. Omit $S$. Use flat projective models after enlarging $S$. For homogeneous equations evaluate on locally primitive coordinates. Set $\mathrm{Exc}(D,z)=N(D,z)-N^{(1)}(D,z)$.

The precise input V used below is that on any smooth projective integral variety $Y$, for a reduced geometric normal crossings divisor $B$ (possibly empty), a big bundle $A$ and rational $\epsilon>0$, one can compute a proper exceptional closed subset and a constant such that off this subset
$$
 h_{K_Y+B}(q)\le N^{(1)}(B,q)+\epsilon h_A(q)+O(1),\qquad q\in Y(K).
$$
The field discriminant term is constant. We only use explicitly presented line bundles as differences of globally generated bundles. The resolution birational maps, divisor transforms and exceptional images can be computed in characteristic zero. One may search for a suitable sequence of blowups and verify all smoothness, multiplicity and normal crossings conditions by algebraic operations. Heights in the proof can be arranged additively by Segre products. In particular for an effective divisor $E$ on a resolution, choose generators of a sufficiently positive twist $L$ and of $L+E$, including the products of the generators of $L$ with the canonical section of $E$. Projection onto these coordinates gives $h_E\ge N(E)$ off $E$ after excluding finitely many places, using the resulting difference presentation. Indeed the coordinates retained vanish to at least the indicated orders at good primes, while at all places taking a subtuple cannot increase the maximum norm. This handles effectiveness of all lower bounds on exceptional heights. Larger $S$ can be fixed after constructing the model but before invoking V.

For a wandering coordinate $y_i(n)=f_i^n(x_i)$ there are computable positive $c_i,C_i$ and a computable starting index such that
$$
 c_i d_i^n\le h(y_i(n))\le C_i d_i^n.
$$
The standard estimate $|h(f_i(y))-d_i h(y)|\le C$ follows effectively from a homogeneous presentation and the resultant identity. Search until a repeat occurs or the height is strictly above $C/(d_i-1)$, using Northcott finiteness. The same test classifies all critical points and decides membership of a fixed algebraic point in the postcritical set, here defined by **positive** iterates of critical points. For a finite forward orbit, separate the finite prefix and residue classes and specialize that coordinate to a constant. All degree conditions on wandering maps persist under common positive iteration. A map with a critical point of infinite forward orbit retains one on iteration. We may assume all nonlinear coordinates are wandering.

If affine-linear or fractional-linear dynamics are present, write the corresponding orbits in Jordan coordinates. After splitting a finite number of residue classes the time parameter is
$$
 z_n=(n,\lambda_1^n,\ldots,\lambda_s^n)
$$
with multiplicatively independent algebraic bases. Compute the bases by the multiplicative relation lattice and remove torsion, for example by prime ideal valuations and the unit group in a number field. On each class the original degree-one coordinates are fixed morphisms of these parameters on $\mathbf A^1\times\mathbf G_m^s$. Take the closure of the transformed target in the product with the compactification $B=(\mathbf P^1)^{s+1}$. On the open parameter set this recovers exactly the desired locus. In the absence of a slow parameter take $B$ to be a point.

The slow orbit is dense on every progression, by independence of polynomial-times-exponential sequences with different bases. Its height is $O(n+1)$. A proper closed target in $B$ has an effectively computable finite hit set using SkolemZeroSet. Clear the Laurent denominators and represent the resulting linear recurrence over a number field via a rational basis, then multiply its matrix and starting and output vectors by suitable integers. The zeros are unchanged, and Cayley–Hamilton gives integer recurrences in the convention of the cited input. Intersect the coordinate answers. Density excludes any infinite progression. On a subsequent step change $n=a+qt$ the new slow parameter is related to the old by an automorphism of $B$ followed on the orbit by use of bases $\lambda_i^q$. All induction below permits this harmless reparametrization.

## Excess lemma

Use any subcollection of the wandering nonlinear coordinates together with $B$. Write $X=B\times(\mathbf P^1)^r$ and $y(n)$ for this product orbit. Let $D$ be a reduced hypersurface of $X$. Assume that whenever an entire coordinate hyperplane $y_i=a$ is a component of $D$ for a nonlinear coordinate, the value $a$ is outside the postcritical set of $f_i$. Write $d$ for any common upper bound on the degrees, here the largest degree in the ambient problem.

**Lemma.** For every rational $\eta>0$ one can compute a proper closed $Z\subset X$, a finite $S$ and $N_0$ such that
$$
 \mathrm{Exc}(D,y(n))\le \eta d^n\qquad(n>N_0,\ y(n)\notin Z).
$$
Enlarging $S$ further preserves this upper bound. If $D$ is empty there is nothing to prove.

**Proof.** Fix $k$ and pull the coordinates back by $k$ iterations, leaving $B$ unchanged. Denote the finite map by $G_k$ and the earlier point by $u=(z_n,y_1(n-k),\ldots,y_r(n-k))$. As the branch locus is contained in the postcritical hyperplanes, $D_k=G_k^*D$ is reduced. Let $U$ exclude all exceptional dynamical points in the nonlinear factors, that is, points with finite full backward orbit. The finite exceptional set for any $f_i$ consists of totally ramified cycles and is computable. Indeed a finite backward orbit has every point in it as a totally ramified image by counting preimages in that finite set, and total ramification has at most two points. The converse follows by uniqueness of the inverse on such a cycle. The orbit avoids the exceptional set and stays away from its reduction outside fixed $S$. For this last assertion use good reduction, disjointness of the initial point from the exceptional locus modulo those primes and the totally ramified preimage identities.

On $U$ every local degree of $f_i^k$ is $\le M_k$ for a computable sequence $M_k=o(d^k)$. In any three successive factors of the local degree product at least one is strictly less than $d_i$. Otherwise a totally ramified point repeats, placing the entire segment on an excluded cycle. Thus one may take
$$
 M_k=\max_i d_i^{\,k}\left((d_i-1)/d_i\right)^{\lfloor k/3\rfloor}
$$
rounded up and at least one. With $L$ the sum of multidegrees of $D$, the multiplicity of $D_k$ at every point of $U$ is at most $LM_k$. In independent local coordinates take a lowest-degree term of a local equation of $D$ and substitute the one-variable ramification orders. The minimum weighted-degree terms have distinct leading monomials, hence cannot cancel.

Take a log resolution $\pi:Y\to X$ of $D_k$, isomorphic off its support, and put $R=K_Y-\pi^*K_X$, $T=(\pi^*D_k)_{\rm red}$. For any exceptional prime $E$ meeting $\pi^{-1}U$ one has
$$
 \operatorname{ord}_E(\pi^*D_k)\le LM_k(1+\operatorname{ord}_E R).
$$
Indeed at a general point of its center in $U$, an ambient coordinate partial derivative of order at most $LM_k$ of the local equation is a unit. One differentiation downstairs costs at most $1+\operatorname{ord}_E R$ in the upstairs valuation, by the inverse Jacobian matrix and the fact that a regular coordinate derivative decreases that valuation by at most one. Iterate this assertion. Strict transforms have coefficient one. After spreading out, no exceptional divisor supported over $X\setminus U$ can contribute at the primes counted. Therefore for $q$ above $u$ off the excluded loci,
$$
 \mathrm{Exc}(D,y(n))\le 2LM_k\bigl(N(T,q)-N^{(1)}(T,q)+N(R,q)\bigr).
$$
At a prime where an exceptional component occurs, the discrepancy $r_E=\operatorname{ord}_E R$ is at least one, so its multiplicity $m_E$ satisfies $m_E-1\le2LM_k r_E$. For strict transforms $m_E=1$. Sum the extra multiplicities against local contact orders, then add the reduced excess $\sum a_j-1$ where $a_j$ are the orders on the branches of $T$ at this prime. This gives the display even at crossings.

Apply V with $B$ in its statement replaced by $T$, $A=\pi^*\mathcal O(1,\ldots,1)$, and $\epsilon=1$. Since $K_X=-2\mathcal O(1,\ldots,1)$, the sum in parentheses is at most $3h_X(u)+O_k(1)$ outside a computable proper closed set. Project its image under $G_k\pi$ and include $D$, still a proper closed set. Here $h_X(u)\le C d^{n-k}+O(n+1)$ with $C$ independent of $k$ by the coordinate height bounds. Choose $k$ sufficiently large and then $N_0$. This proves the lemma. $\square$

## Forced large multiplicities

For a wandering coordinate $y_i$ of degree $d$ and a fixed nonexceptional $c$, a positive computable $\gamma$ independent of $S$ gives
$$
 N^{(1)}(c,y_i(n))\ge \gamma d^n
$$
for all sufficiently large $n$, effectively once $S$ is chosen. Choose a level $t$ with at least four distinct preimages of $c$ at that level. Such a level exists. Otherwise the bounded nondecreasing level sizes stabilize and every point in every sufficiently deep level has exactly one inverse image. These inverses are totally ramified, so the full backward orbit is finite. Apply V to the reduced preimage divisor at $y_i(n-t)$ on $\mathbf P^1$, with $A=\mathcal O(1)$ and $\epsilon=1$. The excluded points are eventually avoided by effective height growth. Away from the added finitely many bad primes, every contact counted upstairs gives a contact with $c$. One can take $\gamma=c_i d^{-t}/2$. This argument works for every enlargement of $S$, changing only the cutoff.

Consider now an irreducible hypersurface $H$ in $B\times(\mathbf P^1)^m$, depending on every nonlinear variable, with $m\ge2$. Suppose $i$ has maximal degree $d$ and a critical point $c$ with infinite orbit. Specialize at $y_i=b=f_i^\ell(c)$, $\ell\ge1$. Suppose the resulting divisor $D_b$ in the remaining factors is reduced and has no vertical components above postcritical values of any remaining nonlinear coordinate. The principal application is when there are no vertical components at all. For a hit on $H$, local polynomial evaluation in integral projective coordinates gives
$$
 v(D_b,y_{\ne i}(n))\ge v(b,y_i(n))\ge 2v(c,y_i(n-\ell)).
$$
The second inequality follows from the ramification at $c$ and the first from substituting $b$ into the multihomogeneous equation. They hold away from finitely many bad primes. When the specialized value vanishes exactly, include the point in the proper projection exception instead. The last display forces
$$
 \mathrm{Exc}(D_b,y_{\ne i}(n))\ge N^{(1)}(c,y_i(n-\ell))\ge \gamma d^{n-\ell}.
$$
Apply the excess lemma with $\eta<\gamma d^{-\ell}$. Thus all sufficiently late hits on $H$ project into an explicit **proper** closed set of a product with one fewer nonlinear coordinate.

## Existence of a specialization and the two-coordinate alternative

Only finitely many specializations at $b$ fail reducedness. The generic fiber over the $i$th line is geometrically reduced in characteristic zero and reducedness holds on a nonempty open. Alternatively, the locus of multihomogeneous forms with a repeated factor is a finite union of closed images of projective multiplication maps. If $H$ is not an equation involving only the pair $(i,j)$, the set of $(b,a)$ for which the fiber at $b$ contains $y_j=a$ is finite. Expand the equation in the remaining variables. A curve of common zeros of the resulting binary-pair coefficients would force a common bihomogeneous factor in those coefficients and hence in $H$. This is impossible by irreducibility. All these conditions can be tested by factorization and elimination. This proves termination of the specialization search unless $H$ is a cylinder over a pair curve.

For a pair curve $C$ involving both coordinates, if their degrees differ, the two heights are comparable up to constant factors and bounded errors on $C$, by the elementary height bound for roots in either variable. The specialized coefficient vector never vanishes identically since that would give a vertical component. Thus only effectively bounded times can hit. Assume both degrees are $d$. Test distinct $b=f_i^\ell(c)$ in turn. Reducedness eventually holds and postcritical membership of each root of $C(b,\cdot)$ is decidable. If no good $b$ occurs, then for every large $\ell$ there are a critical $c'$ of the partner $g$ and $t\ge1$ with
$$
 ( f_i^\ell(c),g^t(c'))\in C .
$$
For large $\ell$ the point $c'$ is wandering by height comparison, which also gives $|t-\ell|\le L_0$ for a fixed $L_0$. Color each large $\ell$ by one such $(c',t-\ell)$. In each block of length one greater than the number of colors a color repeats. Infinitely many such pairs use the same gap $q>0$ and color. The corresponding infinitely many distinct points lie in $C\cap(f_i,g)^{-q}C$, proving periodicity. Run the search for $b$ and the test for periodicity in parallel. No height threshold for the coloring is needed.

For a periodic pair curve of period $q$, work separately along the $q$ residue classes with the pair map $T=(f_i,g)^q$. A first entry at positive time has predecessor on a component of $T^{-1}C$ different from $C$. Each such component maps onto $C$, is nonperiodic under $T$ and is a curve involving both coordinates. Hence the specialization test succeeds on each one. The resulting one-coordinate proper exceptions are finite, and all their orbit hits can be computed by height growth. This computes whether and when each progression enters $C$. If entry occurs the full forward tail of the original orbit lies on the finite cycle of pair curves. This includes the case of starting on one of them.

## The algorithm

An irreducible proper target with no proper projection after omitting a nonlinear coordinate is a hypersurface, by dimension, and involves every nonlinear coordinate. For $m=1$ its coefficient functions on $B$ have common zero locus proper, with only finitely many computable visits. Away from these the root height bound $O(n+1)$ contradicts exponential height growth beyond an effective threshold. For $m\ge2$ if just one coordinate has maximal degree, use the same argument with the other variables included: except at the proper common zero locus the root height is $O(n+1+\sum_{j\ne i}d_j^n)$, with computable constants. If the maximum is shared there is a maximal degree coordinate with an infinite critical orbit by hypothesis. Apply the specialization argument above.

These steps give the following preliminary procedure for any proper closed target, by induction on the number of nonlinear factors. Return either a finite candidate set containing all hit times or a certificate that the orbit has a tail in a periodic cycle of pair curves. In the first outcome test each candidate directly. For a reducible target take the union, interrupting if any pair certificate is found. If a projection omitting a nonlinear coordinate is proper, apply the procedure there. The same applies to the exceptional projections just constructed. For $m=0$ use the slow orbit argument, or the empty set on the point. In the periodic pair case the preceding first-entry procedure either produces the certificate or excludes hits on that pair. The certificate is a property of the ambient orbit and need not certify that the original target is hit.

To finish, prove the return algorithm by induction on $m$, the case of the entire ambient space being immediate. If there is a certificate, test the finite prefix, then pass to progressions so the pair curve is fixed under the step. We have an invariant cylinder $Y$ admitting a finite projection $\rho$ to the product with one nonlinear coordinate omitted, by dropping one coordinate in the pair. Indeed both projections of an irreducible projective pair curve involving both variables are finite. The projection commutes with the dynamics. It is enough to test a closed $W\subset Y$ along an orbit already contained in $Y$.

Apply the full algorithm in one less nonlinear dimension to the closed target $\rho(W)$. Test sporadic candidates. On an infinite progression the entire projected suborbit belongs to $\rho(W)$. Intersect $\rho(W)$ with all inverse images of itself for that step, stopping when the descending sequence stabilizes. Equality at one step implies stability and Noetherianity guarantees termination. The resulting closed set $B'$ is forward invariant under that step and contains the projected suborbit. Its inverse image inside $Y$ is forward invariant of dimension at most $\dim W$ by finiteness. Decompose that inverse image into irreducible components. Choose one containing the initial point and for each component choose a component containing its image. This finite deterministic route is eventually periodic. Test the prefix and split the rest into progressions, each staying in one component $A$. If $A\subset W$, keep the entire progression. Otherwise repeat on $A\cap W$, whose dimension is strictly smaller than $\dim W$. In this recursion retain $Y$ as the original finite cover with the new step and start. Empty targets have no hits. This descending induction proves termination and proves both completeness and soundness of the return sets.

## Extension when a critical point is periodic

For polynomial maps one can weaken the PCF condition further, using as an additional input a complete return algorithm for pair curves under split polynomials, as claimed by [Goel, Theorem 5.8](https://hexagonmath.org/pdf/2612.00876v2). For each nonlinear degree allow any number of maps with an infinite critical orbit, any number with a nonexceptional periodic critical point, and at most one remaining map. In particular this covers arbitrary products of quadratic polynomials with an infinite critical orbit or a finite nonexceptional periodic critical point.

Here are the additional steps. For a pair curve independent of $B$ apply the pair algorithm. Infinitely many hits along a progression imply periodicity by irreducibility and distinctness of the first coordinates. This gives exactly the certificate used above. For any other hypersurface $H$ needing treatment, take a maximal degree coordinate with a nonexceptional periodic critical point $b$. Such a point stays periodic and critical under iteration. Let $P$ denote the specialized equation at $b$, which is nonzero by irreducibility. Factor it with multiplicities. Take out all factors given by nonlinear-coordinate values $y_j=a$ and call the product of the remaining distinct factors $D$. Work off the proper projection locus $P=0$. Let $M\ge1$ bound all multiplicities. One can choose a multiple $\ell$ of the period with local degree at least $2M$ at $b$. At a prime where $y_i(n-\ell)$ meets $b$ one has $v(P)\ge2M$. Thus either $D$ has contact order at least two, or some $y_j$ meets such a fixed $a$ at the same prime. In the latter case $y_i(n)$ meets $b$ there as well.

Simultaneous contact with $(b,a)$ has arbitrarily small truncated mass relative to $d^n$ outside an effective proper exceptional locus of the two-coordinate projection. To see this, pull both coordinates back $k$ steps and blow up the finite reduced set $(f_i^k,f_j^k)^{-1}(b,a)$ on the smooth surface. Away from the added finitely many bad primes, every simultaneous contact gives at least a simple contact with the exceptional divisor. The relative canonical divisor is that exceptional divisor. Apply V with empty boundary, the pullback of $\mathcal O(1,1)$ and tolerance one. The bound is $3(h_i(n-k)+h_j(n-k))+O_k(1)$ outside a proper effectively given exception. Take $k$ large. This argument needs no bound on local degrees and works even for exceptional $a$.

The pair projection is a proper subproduct when $m\ge3$. When $m=2$ and $H$ also involves $B$, it still has only two nonlinear variables. Apply the pair algorithm without $B$ to this exceptional locus. Any infinite answer on an irreducible curve again supplies a periodic pair certificate. The excess lemma applied to $D$ handles the other primes. Choose the individual tolerances so their sum is strictly less than $\gamma d^{-\ell}$ in the lower bound for $b$. This forces a smaller projection target or the pair certificate, as required.

## Limits

The method above does not settle general nonsplit endomorphisms or arbitrary PCF tuples of a common degree. The obstruction in the latter case is precise. A finite critical orbit may give only bad specialization fibers of $H$, and a strictly preperiodic critical point gives no arbitrarily high ramification on one fixed fiber. The estimates are qualitative algorithms conditional on their effective inputs, with no practical time bound. No numerical experiment certifies the proof.


## Further extension to maps covered by powers

Additional working argument. This is separate from the manuscript and has not had a second mathematical review.

Call a degree $d$ map **covered by a power** if for some $q\ge1$ a nonconstant rational $R$ satisfies
$$
 f^q\circ R(t)=R(t^{d^q}).
$$
Examples include powers, reciprocal powers and signed Chebyshev maps up to conjugacy, by the parametrization $t+t^{-1}$ and passage to a suitable iterate. Existence for a fixed choice of $q,\deg R$ is decidable by algebraic elimination. A power cover persists under iteration. Conversely, if some iterate has one then so does the map.

**Proposed extension.** The main return theorem above, with the same arithmetic inputs, allows arbitrarily many power-covered maps in addition to the stated class. Thus of the wandering nonlinear coordinates of each degree, only those that are PCF **and** have no power cover count towards the limit of one.

On finding such a cover, pass to the indicated step on each residue class, choose any algebraic inverse image of the new starting value under $R$, and pull the target back. Combine the pure-power coordinates of each degree into a multiplicatively independent list of bases as in the main slow-coordinate reduction. The torsion factors have eventually periodic values since $d^n$ modulo an integer is eventually periodic. For a progression $n=a+qt$, use bases $\lambda_i^{d^a}$, step $d^q$ and the appropriate constant torsion multipliers. Take the closure of the target preimage from the torus. Thus every pure-power block of degree $d$ has coordinates
$$
 z_n=(\lambda_1^{d^n},\ldots,\lambda_r^{d^n})
$$
with multiplicatively independent bases. This property persists under deletion and step change.

### Independence in the presence of small parameters

Let $S$ here denote a product of projective lines parameterizing auxiliary values $s$, and let $h_S$ be their sum height. If $Y$ is a proper closed subset of $S\times(\mathbf P^1)^r$, one can compute a proper closed $S'\subset S$, $\delta>0$ and $N$ such that
$$
 n>N,\qquad h_S(s)\le \delta d^n,\qquad (s,z_n)\in Y
 \quad\Longrightarrow\quad s\in S'.
$$
All points are taken over the fixed number field, which may be enlarged for each individual construction. The output is uniform in $s$.

We prove this by induction on $r$. At rank zero take $S'=Y$. At positive rank treat irreducible components separately. If a projection omitting a torus coordinate is proper, apply induction. Otherwise $Y$ is an irreducible hypersurface dominating $S$ and every such projection. Work on its part in the torus, with generic equation $P$ over the function field of $S$. We can ignore proper closed subsets of $Y$ since their projections omitting any one torus coordinate are proper by dimension.

If the exponent support of $P$ is on an affine line, then a nontrivial monomial $z^u$ is algebraic over the function field of $S$. Away from a proper parameter set its height is at most $C(h_S+1)$ by the root bound. Yet $h(z_n^u)=d^n h(\lambda^u)$ with strictly positive coefficient. This gives the conclusion.

In all other cases two logarithmic derivatives $z_i P_{z_i}$ have a ratio $w$ nonconstant over the geometric generic fiber, meaning transcendental over the function field of $S$. Indeed if all ratios are algebraic, work over an algebraic closure on one generic irreducible component. The logarithmic gradient of its irreducible equation has constant projective direction there. Every derivative in a constant logarithmic direction annihilating this direction is divisible by the equation. The support inclusion forces the quotient to be a scalar by Newton polytopes. Thus all exponent differences are parallel. The conjugate components have the same support up to translation, implying that of $P$ also lies on an affine line. This proves the alternative, including the case of geometric splitting.

Resolve the closure of $Y$, resolving also the reduced inverse image $T$ of the toric boundary. The invariant logarithmic $(r-1)$-forms obtained by dropping one $dz_i/z_i$, wedged with an affine coordinate volume form on $S$, are sections of $K+T$ after twisting by a fixed pullback from $S$ to remove the base poles. Their ratios are the logarithmic derivative ratios up to sign, by differentiating $P=0$. Consequently V gives, off a computable proper subset, for any rational $\epsilon>0$,
$$
 h(w)\le \epsilon(h_S(s)+h(z_n))+ C h_S(s)+O_\epsilon(1).
$$
Indeed $T$ has no contacts outside a fixed set of places since the bases are units there. Use the big pullback of the ambient product height for V. The height of the pair of sections is bounded above by the twisted bundle height by taking a sufficiently ample tensor factor and including both sections multiplied by its generating tuple among the generators, then projecting onto this subtuple. These constants are effective as in the main note.

Project to the remaining $r-1$ torus coordinates and augment the parameters by $w$. The image closure is proper by dimension and dominates $S\times\mathbf P^1_w$ by transcendence. Apply induction with this augmented parameter space. Choose $\epsilon$ and then $\delta$ small enough for its height tolerance, absorbing constants at a computable threshold. The resulting proper exceptional parameter set pulls back to a proper subset of $Y$ by dominance, handled as above. This finishes the induction.

### A consequence for covers of the torus

Consider a generically finite dominant map from an irreducible variety $W$ to $S\times(\mathbf P^1)^r$. On the geometric generic fiber over $S$ take the normalization of the torus in the extension of function fields, on any geometric component. If that finite morphism to the torus is ramified, points of $W$ over $(s,z_n)$ with small parameter height can be excluded except over a computable proper subset of $S$, as in the independence conclusion. Here and below we only need points in the open where $W$ is birational to its normal model. The complement projects to a proper subset, handled by independence.

For this use [Kawamata's theorem as recalled in Theorem 4.2 of *Logarithmic Surfaces and Hyperbolicity*](https://www.numdam.org/article/AIF_2007__57_5_1575_0.pdf). A finite surjective morphism from a normal variety to a torus gives nonnegative logarithmic Kodaira dimension, and the morphism is étale when the logarithmic Kodaira dimension is zero. Thus in the ramified case the logarithmic Kodaira dimension is positive. We may embed the algebraic closure of the generic field into the complex numbers. Spaces of logarithmic pluricanonical sections commute with extension of fields on a fixed projective log resolution.

Take the normalization of $S\times(\mathbf P^1)^r$ in the given function field and resolve, with $T$ again the reduced inverse torus boundary. Its geometric generic fiber is an admissible compactification of a resolution of the finite torus cover. For some $m>0$ two sections of $m(K+T)$ on the generic fiber have nonconstant ratio $w$ on a geometric component. Existence descends by base change of the vector space of sections, and the geometric components are conjugate. Such sections extend to the total resolution on twisting by a fixed pullback of an ample bundle power on $S$, by clearing vertical poles. Search for $m$, twist and sections in parallel, checking transcendence algebraically. There is no need for an effective bound in Kawamata's theorem. The same V estimate as above bounds $h(w)$ with arbitrarily small leading coefficient, since the finite normalization and resolution are generically finite over the base product and the pulled-back product bundle is big.

The image in $(s,w,z)$ is proper by dimension, dominant in $(s,w)$. Apply independence, now with rank $r$ and the augmented parameter space. As $w$ is transcendental over the parameter field the resulting exceptional set and the other discarded loci project to proper subsets in $(s,z)$. Apply independence again there. This proves the assertion.

### One additional map of the same degree

Let a hypersurface in $(s,z,y)$ dominate $(s,z)$, where $y=f^n(x)$ for a wandering point of degree $d$ dynamics and $r\ge1$. Suppose the hypersurface depends on $y$ and genuinely on the torus variables. Pull back **only** $y$ by $f^k$, keeping $(s,z)$ unchanged, and test the point $(s,z_n,f^{n-k}(x))$. If at some level every component dominating the base has ramified generic torus cover, the preceding argument excludes all late visits outside a proper parameter set. Work level by level, with the case $k=0$ included. Ramification can be tested by normalization and the étale locus, or by searching for the section certificates at each level in parallel.

If no such level exists, an infinite compatible chain of étale geometric generic components exists by finite branching. Indeed any subextension inside an étale torus cover again gives an étale normalization, as one sees from the character lattices or the Galois correspondence for finite étale covers of a torus. Thus for each $k$ there is a connected torus cover $T_k\to T_0$ of degree at most $d^k$, with nonconstant rational functions $Y_k$ satisfying
$$
 f^k\circ Y_k=Y_0\circ(T_k\to T_0).
$$
Here $T_0$ is itself a torus over the algebraic closure of the parameter field. We use that a connected finite étale cover of a torus in characteristic zero over an algebraically closed field is an isogeny of tori after choosing origins. Over the complex numbers this follows from the finite-index sublattices of the fundamental group and the algebraic correspondence for finite covers. The function $Y_0$ is nonconstant since otherwise it is algebraic over the parameter field, contrary to genuine dependence on $z$ and irreducibility.

Choose a translated one-parameter subgroup of $T_0$ such that $Y_0$ restricts to a nonconstant rational function $V(t)$. It can be chosen over the complex numbers avoiding containment in the countably many images of indeterminacy loci, by choosing a general translate of a coordinate subgroup on which the function varies. Pulling back $T_k$ along this line in the torus and taking a connected component gives
$$
 f^k\circ U_k(t)=V(t^{N_k}),\qquad 1\le N_k\le d^k .
$$
The degree identity shows $\deg U_k\le \deg V=D$ and $N_k\ge d^k/D$. At zero the local degree of $f^k$ at $U_k(0)$ is at least $d^k/D^2$, contradicting the $o(d^k)$ local degree bound of the excess lemma unless $U_k(0)$ belongs to a totally ramified cycle for all large $k$. The same holds at infinity. If there are two exceptional points, the map is conjugate to a scalar multiple of a power or reciprocal power, hence power-covered. Otherwise conjugate the unique exceptional point to infinity, making $f$ polynomial. All poles of $V$ lie at zero and infinity, since any other pole has $N_k$ distinct inverse images, each a pole of $U_k$. Both ends are poles, and the $U_k$ are Laurent polynomials of degree at most $D$.

After a further affine conjugation make $f$ monic. In formal Laurent series at infinity let $\Phi(f(t))=\Phi(t)^d$, $\Phi(t)=t+O(1)$ and write $\Psi=\Phi^{-1}$. These series exist by recursive coefficient comparison in characteristic zero, the next coefficient of $\Phi(t)^d$ always having multiplier $d$. Write $m_k$ for the pole order of $U_k$ at infinity. Taking formal $d^k$th roots of $\Phi(V(t^{N_k}))$ gives
$$
 \Phi(U_k(t))=a_k t^{m_k}(1+O(t^{-N_k})),\qquad
 U_k(t)=\Psi(a_k t^{m_k})+O(t^{m_k-N_k}),
$$
where $a_k\ne0$. Some $1\le m\le D$ occurs infinitely often. For each fixed $j>D$ the coefficient of $t^{-jm}$ in the second identity on this subsequence forces the coefficient of $t^{-j}$ in $\Psi$ to vanish. Hence $\Psi$ is Laurent polynomial and $f\circ\Psi(t)=\Psi(t^d)$ is a rational identity. This is a power cover. The identity can be sought over algebraic numbers by elimination because its coefficients are algebraic constraints and a complex solution exists.

### Inserting the extension into the return algorithm

Search for power covers in parallel. Whenever one is found for a new original coordinate, launch a fresh run from the original full target and starting point converting all coordinates with known covers before any induction. Keep the chosen conversion fixed throughout that run. Thus any pair certificate refers to coordinates of the same transformed ambient system throughout its recursion. There are finitely many restarts. To run the original preliminary procedure, keep the unique largest degree and wandering-critical steps, including the pair argument. These steps allow any remaining maps as partners. The new case is a tied largest degree with only PCF coordinates. After all available conversions, these are independent powers and at most one other map. If two or more unconverted PCF maps remain at this degree, that run may stall. Under the proposed hypothesis another successful conversion will launch a new run. Any power cover eventually found also works on the new step after passage to progressions.

In the all-power case apply the independence statement with every smaller-degree coordinate and the slow variables as parameters. Their total height is $o(d^n)$ with an effective threshold for any prescribed tolerance. In the case with one additional map, use the same parameters and the one-map argument. A target omitting any nonlinear variable was already handled by projection, so the required genuine dependence holds. If the cover search for that map never succeeds, the argument proves that a finite pullback level gives the required exclusion. The resulting parameter exception has fewer nonlinear coordinates. Thus the original induction, periodic pair detection and finite-cover descent apply. One can implement the competing searches by dovetailing the whole procedure with the runs after newly discovered conversions. A positive-dimensional power relation removed by the initial change of variables does not need to be lifted back as a pair certificate, since every target was pulled back and only times are being computed.

No assertion about arbitrary collections of PCF maps without power covers follows from this extension.


## A separate obstruction for PCF pair targets

Let $C$ be an irreducible pair curve involving both variables. Normalize $C$ and let $p$ be the projection to one nonlinear coordinate with PCF map $f$ of degree $d$, wandering initial point $x$, and finite postcritical set $P$ of cardinality $s$. If $p$ has a branch value outside $P$ then V gives an effective cutoff for hits. In a common iterate the same $P$ works. Thus the obstruction can also be tested on components of every fixed pullback level.

Indeed the reduced set $f^{-k}P$ has cardinality $(s-2)d^k+2$ by Riemann–Hurwitz, since every branch value of $f^k$ is in $P$. Consequently, for $u_n=f^n(x)$,
$$
 N^{(1)}(P,u_n)
 \le ((s-2)d^k+2)h(u_{n-k})+O_k(1)
 \le (s-2+2d^{-k})h(u_n)+O_k(1).
$$
Here places are chosen after $k$, and the first inequality uses the elementary height bound on contacts with the reduced inverse set. Let $T=(p^*P)_{\rm red}$ on the normalization $\widetilde C$. Then
$$
 K_{\widetilde C}+T=p^*(K_{\mathbf P^1}+P)+R_{\rm out},
$$
where $R_{\rm out}$ is precisely ramification away from $P$. Apply V at the unique lifts of nonsingular hits, taking $A=p^*\mathcal O(1)$ and tolerance $\epsilon$. The truncated contact with $T$ equals that with $P$ outside fixed bad places. It follows that
$$
 h_{R_{\rm out}}\le(\epsilon+2d^{-k})h(u_n)+O_{k,\epsilon}(1).
$$
If $R_{\rm out}$ is nonzero, a sufficiently large multiple of it dominates $p^*\mathcal O(1)$ up to an effective divisor by Riemann–Roch. Search for such a multiple and a section. Then $h_{R_{\rm out}}\ge c h(u_n)-O(1)$ for effective $c>0$ away from a finite set. Choose $k$ large and $\epsilon$ small to get the cutoff. The finitely many singular or excluded points can be handled directly by growth of $h(u_n)$. This criterion does not cover pair curves whose two projections are branched exclusively over their respective finite postcritical sets.
