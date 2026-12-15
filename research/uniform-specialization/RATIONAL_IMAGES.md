# Rational maps, moving branch values and the number of poles

Research note, 15 December 2026. ChatGPT performed the mathematical work under Willy Nilsson's direction. This is a candidate written proof conditional on the empty-boundary Vojta input V of [the Hilbert note](UNIFORM_HILBERT.md). There is no claim of formal verification, independent human review or priority.

## Proposed theorem

Let $f:\mathbb P^1\to\mathbb P^1$ be any rational map of degree $d\ge2$ defined over $\mathbb Q$. In any arithmetic progression of $N$ rational terms with nonzero step, the number of values taken by $f$ on $\mathbb P^1(\mathbb Q)$ satisfies

$$
\begin{cases}
O_d(N^{1/d}) &\text{if }f\text{ has one geometric pole},\\
O_{d,\epsilon}(N^\epsilon) &\text{if }f\text{ has at least two geometric poles},
\end{cases}
$$

for every $\epsilon>0$, uniformly in the coefficients, step and initial term. Pole counts are without multiplicities. A single pole is rational, and a rational change of source puts it at infinity. The first exponent is sharp by $x^d$.

The proof below supplies another route to the geometry of [polynomial images](POLYNOMIAL_IMAGES.md) and to the genus-zero cases of the Hilbert note. It uses three marked lifts to control degeneration and differentiates the varying branch values of a map. The number of branch values is bounded even when the number of marked lifts is arbitrarily large.

## 1. The geometric statement

Fix $m$ distinct finite target values $t_i$. Consider the incidence space of pairs consisting of a degree-$d$ map $f=[F:G]$ and points $x_i$ of the source with $f(x_i)=t_i$. Here $F,G$ are binary forms of degree $d$ up to simultaneous scaling with nonzero resultant. Fix $x_1=0,x_2=1,x_3=\infty$. This normalization is possible whenever the lifts are rational and their targets distinct.

**Claim.** For $m$ sufficiently large depending only on $d$, every positive-dimensional geometric subvariety of this incidence space is of general type after smooth projective completion.

Work over $\mathbb C$ or descend to a finitely generated field and embed it into $\mathbb C$. Let $Y$ be a smooth projective model of such a subvariety and resolve the coordinate maps to projective spaces. Write $H$ for the pullback of a hyperplane from the map coefficients and $D_i$ for the pullback of a point by $x_i:Y\to\mathbb P^1$. The class $H$ is big because the lifts have finitely many choices given the map. We use $D\preceq E$ for divisor classes when $E-D$ is linearly equivalent to an effective divisor.

Omit the first three indices, any index with $t_i=0$, and any index where $t_i$ equals a constant branch value of the generic map. This leaves at least $m-4-(2d-2)$ indices. For each of these the source derivative at $x_i$, in the fixed target coordinate, is a nonzero rational section of $x_i^*\Omega_{\mathbb P^1}^1$, with divisor of class $-2D_i$.

On every block $J$ of $2d+1$ retained indices, interpolation gives

$$
H\preceq d\sum_{i\in J}D_i. \tag{1}
$$

Indeed each row of the linear system $F(x_i)=t_iG(x_i)$ has degree $d$ in its source coordinates. The solution space has dimension one, since another solution would have cross product with $(F,G)$ vanishing at $2d+1$ distinct points and thus identically, and $F,G$ are coprime. The maximal minors therefore represent the coefficient map. Removing their common divisorial part proves (1).

## 2. Scales of regularity

Fix a prime divisor $E$ on $Y$. Write $v$ for its valuation and take $F,G$ primitive over the corresponding discrete valuation ring by simultaneous rescaling. Write $R_E=v(\operatorname{Res}(F,G))$, so $R=\sum_E R_E E$ has class $2dH$. At each lift use the ordinary affine coordinate or its reciprocal so that the coordinate $x_i$ is integral. Use the corresponding dehomogenized forms. Then

$$
\alpha_i=v(G(x_i))=v(F(x_i))\le R_E
$$

since $t_i$ is a nonzero constant and the resultant belongs to the ideal of the two dehomogenized forms by the Sylvester identity.

Choose the least rational $r_i\ge0$ such that after $X=x_i+\lambda Z$ with $v(\lambda)=r_i$ both polynomials $F(X),G(X)$ have all coefficients of valuation at least $\alpha_i$. Such scalings may be made over finite extensions, keeping $v$ normalized on the base field. The minimum exists by the finite coefficient inequalities, and $r_i\le\alpha_i$ by integrality. Divide the new forms by a scalar of valuation $\alpha_i$ to get integral $F_i(Z),G_i(Z)$, with $G_i(0)$ a unit. The order of the derivative in this scaled source coordinate is

$$
\delta_i=v(df|_{x_i})+r_i\ge0.
$$

Here $df|_{x_i}$ always means the derivative in the source variable, and its valuation is taken in a regular cotangent frame there. The two permitted source charts agree up to a unit when the lift is a unit.

If a marked source $0,1,\infty$ coincides with the reduction of $x_i$, their intersection multiplicity is at most $r_i$. Otherwise a marked point would be strictly inside the scaled disc, at $v(Z)>0$, and would have the same reduced target $t_i$ since $G_i(0)$ is a unit. This contradicts the distinct constant targets. At most one of the three marked sources meets $x_i$ at any given divisor. The total contact divisor with each is of class $D_i$, so

$$
D_i\preceq \sum_E\delta_i(E) E. \tag{2}
$$

We allow rational divisors and rational linear equivalence here and below. Equation (2) uses the three contact divisors to compensate the negative class $-2D_i$ of the derivative.

## 3. Degenerations that consume the derivative

Set $W_i=F_i'G_i-F_iG_i'$ in the scaled coordinate, and let $\kappa_i$ be the minimum valuation of its coefficients, so $0\le\kappa_i\le\delta_i$. We claim that at each $E$

$$
\sum_i \kappa_i\le 4d^2 R_E. \tag{3}
$$

First, before the change of coordinate, the polynomial $W=F'G-FG'$ has content valuation at most $R_E$. In fact if its content has valuation $k>0$, choose as denominator the member of the primitive pair which has a unit coefficient, swapping the pair if needed. Translate by a constant so this denominator is a unit at zero. The formal power series for the quotient has derivative zero modulo the $k$th power of the uniformizer, hence is constant modulo that power since every positive integer is a unit. The two polynomials are consequently proportional modulo that power, forcing resultant valuation at least $k$. Integral translation preserves content. Scaling to $W_i$ multiplies $W(x_i+\lambda Z)$ by a scalar of valuation $r_i-2\alpha_i$. As $\deg W\le 2d-2$, this proves
$\kappa_i\le R_E+(2d-1)r_i\le 2d R_E$.

It remains to bound the number of positive $\kappa_i$. When $\kappa_i>0$, the reduced quotient is constant $t_i$ by characteristic zero. For $r_i=0$ we have $\alpha_i=0$ by primitivity, and only one such constant is possible. Suppose $r_i>0$. At the minimal radius parameter, at least one nonconstant coefficient of $F_i$ or $G_i$ is a unit. As their reductions are proportional with nonzero ratio $t_i$, the reduction of $G_i$ is nonconstant. Thus the closed disc $v(X-x_i)\ge r_i$ contains a nonempty subset of the geometric poles of the original map. Indeed the degree of the reduction equals the number of roots in this disc with multiplicity, by factoring over an algebraic closure, separating factors with roots outside the disc and reducing the integral factors. The disc also contains the same number of zeros with multiplicity.

These discs are disjoint or nested. This can be checked in one common affine chart by sending a constant residue class different from all their centers to infinity. Such a change is an isometry on the residue discs concerned, preserving reduced constant values and the pole and zero sets. Nested discs with exactly the same pole subset also have identical zero subsets by the equality of counts. In that case their reduced constants agree. To see this, write the rational function as a constant times the product of its zero factors divided by its pole factors, choosing the chart to avoid a zero or pole at infinity. For either disc the outside factors reduce after normalization to constants given by their values at its center. The ratio of these constants for the two centers is a unit reducing to one. The inside factors yield monic polynomials in the scaled variable, and their scaling powers cancel because the counts agree. The constant ratio of their reductions must be one by monicity. This proves the asserted agreement, contrary to distinct $t_i$.

Hence the nonempty pole subsets are distinct and nested or disjoint. A family of such subsets of at most $d$ elements has size at most $2d-1$, by adjoining the full set and singletons and counting the vertices of a rooted tree in which each internal vertex has at least two children. Including the case $r_i=0$ gives at most $2d$ positive contents. This proves (3).


## 4. Converting the remaining orders to a cotangent tensor

There are at most $b=2d-2$ finite geometric branch values of the generic map. Over the function field of $Y$ form

$$
T=\prod_{\beta\ \mathrm{distinct,\ finite,\ nonconstant}} d\beta
\quad\text{in}\quad
\operatorname{Sym}^{q}\Omega_Y^1\otimes\mathbb C(Y),\qquad q\le b.
$$

These differentials are now in the **base** variables. The tensor is nonzero and descends by Galois invariance in characteristic zero. The empty product is one.

Whenever $\delta_i>\kappa_i$, the polynomial $W_i$ has a root $c$ with $\rho=v(c)>0$. Indeed its constant coefficient has valuation $\delta_i$, whereas the minimum coefficient valuation is $\kappa_i$. Factor into linear factors and choose a root with maximal valuation $\rho$. The coefficients of $W_i(cZ)$ all have valuation at least $\delta_i$ since every root has valuation at most $\rho$. Moreover $G_i(cZ)$ has unit constant term and its other coefficients have strictly positive valuation. Consequently the corresponding finite branch value $\beta=F_i(c)/G_i(c)$ satisfies

$$
v(\beta-t_i)\ge\delta_i+\rho. \tag{4}
$$

For example, integrate $cW_i(cZ)/G_i(cZ)^2$ from zero to one as a convergent power series in the completed extension field. Division by integers preserves valuations. The denominator is a unit on this smaller disc, and the formal primitive agrees with the rational function up to its constant term. The value in (4) cannot be constant by our removal of indices. Different charged indices at the same divisor give distinct branch values.

We record the possible pole and ramification costs in passing to $d\beta$. The polynomial

$$
B(S)=\operatorname{disc}_{X,Y}(F(X,Y)-S G(X,Y))
$$

uses the binary-form discriminant in the two source coordinates. It is nonzero since the generic fiber is separable. Its roots are exactly the finite branch values, allowing multiplicities. Its coefficients are sections of $bH$. Write $L$ for the vanishing divisor of its generically leading nonzero coefficient, of class $bH$. Every finite branch value has $v(\beta)\ge-L_E$ by its polynomial equation. Let $\Delta$ be the discriminant of the monic squarefree part of $B$ over the function field, using one for degree at most one. Set

$$
D_\Delta=\operatorname{div}(\Delta)+b(b-1)L,\qquad
D_{\rm bad}=\operatorname{supp}(R+L+D_\Delta)_{\rm red}.
$$

The first divisor is effective by the root pole bounds. In particular
$D_{\rm bad}\preceq [2d+b+b^2(b-1)]H$.

Along any divisor the coefficients of $d\beta$ in a regular base frame have valuations at least $v(\beta)-1$, and the same applies with $\beta-t_i$ in place of $\beta$. This follows by writing the base uniformizer as a unit times the $e$th power of a uniformizer upstairs. In a frame completed by lifts of residue parameters, differentiating loses at most $1/e$ upstairs and solving for the upstairs uniformizer differential loses at most $(e-1)/e$. See also [the differential order argument in the polynomial note](POLYNOMIAL_IMAGES.md). Outside $D_{\rm bad}$ all branch values are integral in an unramified extension by the unit discriminant of the monic squarefree part. Here the uncharged differentials are integral. Also $r_i=0$, so $\delta_i$ is integral. Positive contact in (4) then gives $v(\beta-t_i)\ge\delta_i+1$ by integrality of the valuation group of the branch field. Thus the charged differential has order at least $\delta_i$.

On bad divisors we can always use $-L_E-1$ as baseline per factor. A charged differential gains at least $\delta_i$ above that baseline by (4). The indices with $\delta_i=\kappa_i$ require no charge. Combining (2) and (3), the divisor of minimum coefficient orders of the tensor satisfies

$$
\operatorname{div}(T)\succeq
\sum_i D_i -4d^2 R - q(L+D_{\rm bad})
\succeq \sum_i D_i-C(d)H,
$$

where $C(d)=8d^3+b[2d+2b+b^2(b-1)]$ is sufficient.

By (1), any $m$ with
$\lfloor(m-4-b)/(2d+1)\rfloor>d C(d)$
makes this divisor big. In particular the empty product is impossible. The section gives a big line subsheaf $\mathcal O_Y(\operatorname{div}(T))$ of a symmetric cotangent power and therefore of a tensor power by symmetrization. By [Campana–Păun's criterion, Theorem 1 in Schnell's proof](https://epiga.episciences.org/3871/pdf), the canonical class of $Y$ is big. This proves the claimed geometry.

## 5. Counting rational values

Normalize the target progression to $0,\ldots,N-1$. If there are at least $m$ hits, apply the height lemma in [Section 2 of the Hilbert note](UNIFORM_HILBERT.md) to the incidence family with these $m$ distinct targets varying. The projective coefficient height of the source-normalized map is $O_d(\log(2N))$. Thus it has primitive integral binary forms $F,G$ of coefficients bounded by $(2N)^{O_d(1)}$. If there are fewer hits the desired bound is immediate.

For a single geometric pole we may apply the polynomial result directly after placing the pole at infinity. Now suppose that $G$ has at least two distinct geometric roots. A rational source point is represented by coprime integers $(u,v)$, and for a hit,

$$
F(u,v)=nG(u,v),\qquad G(u,v)\ne0.
$$

Both $|u|,|v|$ are polynomially bounded in $2N$ by the rational root theorem on $F-nG$, removing factors corresponding to zero or infinity. Also $G(u,v)$ divides the nonzero integer $\operatorname{Res}(F,G)$ by the two homogeneous Sylvester identities and coprimality. This resultant is polynomially bounded as well.

If $G$ has two distinct rational linear factors, take primitive integral representatives. Each evaluates to a signed divisor of the resultant by Gauss's lemma. Each pair of evaluations determines $(u,v)$ uniquely, so the divisor bound gives $O_{d,\epsilon}(N^\epsilon)$ possibilities. Otherwise $G$ has an irreducible homogeneous factor $J$ of degree $k\ge2$ over $\mathbb Q$. Take a primitive integral representative. Its coefficients are polynomially bounded by the usual fixed-degree factor bound, or by expanding in its roots, whose sizes are polynomially bounded. Write $a$ for its leading coefficient in $J(X,1)$, and $\theta$ for a root. Then $a\theta$ is an algebraic integer and

$$
z=a(u-\theta v),\qquad
\operatorname{Norm}_{\mathbb Q(\theta)/\mathbb Q}(z)=a^{k-1}J(u,v).
$$

The principal ideal $(z)$ divides the ideal of $a^{k-1}\operatorname{Res}(F,G)$, a nonzero polynomially bounded integer. In degree at most $d$ the number of such ideals is $O_{d,\epsilon}(N^\epsilon)$ for every $\epsilon>0$ by prime ideal factorization and the divisor bound. Every archimedean absolute value of $z$ is bounded above and below by powers of $2N$, using the coefficient and source bounds and the nonzero integral norm. Thus each ideal gives at most $O_d((1+\log(2N))^d)$ possible generators in the range. Indeed their ratios are units whose logarithmic embedding vectors lie in a box of side $O_d(\log(2N))$. Distinct vectors have a positive minimum separation depending only on $d$ by Northcott finiteness for bounded-degree non-torsion units of bounded height. The torsion kernel is uniformly bounded for the same reason. Since $\theta$ is irrational, $z$ determines $(u,v)$. Shrinking $\epsilon$ absorbs the logarithmic factor and completes the proof.

## What remains outside this argument

The pole classification concerns a rational source and rational witnesses. The Hilbert note gives a separate bound for arbitrary source genus. Its bounded-degree field extension does not by itself transfer the degree or pole refinements here. The principal geometric review target is (3), especially the contributions of nested discs and the choice of affine coordinate. A separate arithmetic review should check the height uniformity and norm count at changing number fields.
