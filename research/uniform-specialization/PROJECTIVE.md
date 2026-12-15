# Projective thin sets and the exponent in Serre's question

Research note, 15 December 2026. ChatGPT performed the mathematical work and writing under Willy Nilsson's direction. This is a proposed written deduction from the specified arithmetic inputs. Independent expert review and priority remain open.

**Later development.** This note records the first route and supplies the geometry in §1. The [fixed-pole reduction](SERRE.md) addresses the logarithmic gap below under Goel’s integral-point input. [The single-logarithm bound](SHARP.md) treats the last quadratic case directly.

## Statement and comparison

Let $n\ge2$ and let $f:X\to\mathbb P^n_{\mathbb Q}$ be a fixed dominant quasi-finite morphism of degree $d\ge2$ with $X$ integral. Write $H$ for projective height, the maximum absolute coordinate in a primitive integral representative. For every $\epsilon>0$ the proposed conclusion is

$$
\#\{x\in f(X(\mathbb Q)):H(x)\le B\}
       \ll_{f,\epsilon} B^{n+\epsilon},\qquad B\ge2. \tag{1}
$$

When the smooth curve over a general line is geometrically integral of genus at least two, the bound is $O_f(B^n)$.

[Buggenhout, Cluckers, Salberger, Santens and Vermeulen, arXiv:2506.13471v2, Theorem 1.1 and §1.4](https://arxiv.org/pdf/2506.13471) formulate Serre's type-II question with upper bound $B^n(\log B)^{O_f(1)}$. They obtain that bound in degrees at least four, and in degrees two and three give a general bound with power $n-1+2/\sqrt d$ and logarithmic factors. They also discuss sharper special cases. In degrees two and three (1) would reduce the general exponent to $n+\epsilon$ over $\mathbb Q$. The arbitrary $\epsilon$ in this first argument leaves a gap to the polylogarithmic target. See [the later deduction](SERRE.md). Constants here may depend on the entire cover. A bounded search for later work did not settle priority.

The inputs used below are the rational uniform Mordell statement U of [the Hilbert note](UNIFORM_HILBERT.md), the bounded Szpiro ratio over $\mathbb Q$ and the subpolynomial count of degree-at-most-24 fields unramified outside specified primes in [the elliptic note, §3](ELLIPTIC_IMAGES.md). For the Szpiro ratio one may instead use the ordinary abc inequality as explained there. We only need the arithmetic packing argument for small models. In particular the following proof avoids both the stable-map incidence argument and any moving-family Vojta inequality. The fixed cover already gives polynomial bounds on the sizes of the required equations.

## 1. Lines through a single unramified point

On shrinking the base to a dense open $U$, the map is finite étale of degree $d$. Points outside $U$ contribute $O_f(B^n)$, by the grid bound for a nonzero homogeneous polynomial vanishing there. If the smooth integral preimage of $U$ is not geometrically integral, its geometric components are disjoint and transitively permuted, so it has no rational points. Otherwise normalize projective space in the function field of the cover, and take a smooth projective resolution $Y$ which is an isomorphism over the étale part. Write $g:Y\to\mathbb P^n$ for the resulting morphism.

For a general projective line $\ell$, $Y_\ell=g^{-1}(\ell)$ is a smooth geometrically integral curve. To see this over an algebraic closure, successively take $n-1$ general pullbacks of hyperplanes. At each step the system is base-point free and its associated morphism has image of dimension at least two before cutting. Bertini smoothness and irreducibility apply. Alternatively, the divisor cut is nef and big on the current smooth variety, so connectedness follows from the divisor sequence, Serre duality and Kawamata–Viehweg vanishing. Its top intersection is $d$ throughout. Restrict to a nonempty open of the line Grassmannian on which these curves form a smooth projective family of fixed genus and the maps to their lines have degree $d$.

Choose $e\in U(\mathbb Q)$ such that a nonempty open of lines through $e$ belongs to this family. Such choices exist by the point-line incidence correspondence and Zariski density of rational points in projective space. After a fixed unimodular integral change sending a primitive vector for $e$ to the last basis vector, it suffices to count vectors

$$
(s,t)\in\mathbb Z^n\times\mathbb Z,\qquad
\max(\|s\|_\infty,|t|)\le C_f B.
$$

The case $s=0$ gives at most one projective point. For $s\ne0$, the line parametrized by $t\mapsto[s:t]$ depends on $[s]$. Its point at infinity is $e$. The excluded directions lie on a proper closed locus in $\mathbb P^{n-1}$. They involve $O_f(B^{n-1})$ choices of $s$ and hence $O_f(B^n)$ vectors. On each remaining line, the function $t$ on $Y_\ell$ has **$d$ distinct geometric poles**, because $e$ is unramified. The count on a slice is at most the number of eligible rational lifts. For genus at least two U gives $O_f(1)$ per slice, finishing this case.

## 2. Heights on a fixed family

Use fixed projective coordinates on $Y$. Every lift over $U$ of a point with height at most $B$ has logarithmic height $O_f(\log B)$. For instance cover $U$ by finitely many principal affine opens in projective coordinate charts. Their inverse images are finite over them, so fixed affine generators satisfy monic equations in each chart. Evaluating at the base point and applying the elementary polynomial root height bound controls their heights. The maps to the fixed projective embedding are regular and have finitely many expressions by coordinate ratios. This proves the claimed bound.

Each slice contributing a hit thus has a rational point $P_0$ of logarithmic height $O_f(\log B)$ in addition to the parameter $s$ of that height. Work over the fixed family of good nonzero vectors $s$ and a marked point $P_0$ on the corresponding curve. In genus zero this identifies the curve with $\mathbb P^1$ over the parameter field. In genus one it supplies an origin and a short Weierstrass equation. Both assertions give formulas on finitely many locally closed strata over $\mathbb Q$. Indeed over the generic point of each irreducible base choose the isomorphism by Riemann–Roch with the given point. Spread the isomorphism, inverse and equations to a dense open, and proceed by Noetherian induction on the complement. This works over the field of the marked base itself. We need no uniform bound on the complexity as $f$ varies.

In genus zero include the rational function $t$ in these data. It is defined in families by the coordinate ratio $s_j X_{n+1}/X_j$ on any chart $s_j\ne0$ of the vector parameter, with $X_j$ the projective target coordinates. Over the generic point it is represented on $\mathbb P^1$ by coprime degree-$d$ binary forms. Shrink the stratum so that the resultant stays nonzero. In genus one include evaluation of the Weierstrass coordinates of any other lift. All these coefficients and rational point coordinates have logarithmic height $O_f(\log B)$ by the finitely many rational formulas just obtained, using charts where the denominators are nonzero. This is why a possibly large-height choice of an unrelated origin is unnecessary.

## 3. Counting on the two remaining kinds of slices

In genus zero write $t=F/G$ in coprime integral binary forms with coefficients bounded by $B^{O_f(1)}$. The denominator has at least two distinct geometric roots. The arithmetic part of [the rational-map note, §5](RATIONAL_IMAGES.md) now gives $O_{f,\epsilon}(B^\epsilon)$ hits. In detail, coprime source coordinates $(u,v)$ are polynomially bounded by the rational root theorem for $F-tG$. The nonzero integer $G(u,v)$ divides the fixed-on-this-slice resultant of $F,G$. Two independent rational linear factors give two bounded divisor choices determining $(u,v)$. An irreducible factor of degree at least two instead gives an algebraic integer proportional to $u-\theta v$ with norm dividing a polynomially bounded integer, for an irrational root $\theta$. The number of possible ideals is $O_{f,\epsilon}(B^\epsilon)$ for every $\epsilon>0$. The archimedean bounds give only a polylogarithmic number of unit multiples per ideal uniformly in bounded degree, by Northcott separation. Each algebraic integer determines the pair.

In genus one clear denominators by Weierstrass scaling. The model coefficients and rational lift coordinates still have logarithmic heights $O_f(\log B)$. Write $D=1+\log|\Delta_{\min}|$ for that elliptic curve. The packing argument in [§3 of the elliptic note](ELLIPTIC_IMAGES.md) gives $D\ll_f\log B$, canonical heights $O_f(\log B)$ for the lifts, minimum positive canonical height $\gg D$, and Mordell–Weil rank $r=o(D)$ uniformly as $D\to\infty$. The field count bounds $r$ uniformly for bounded $D$ as well. Hence the number of lifts is at most

$$
O(1)\big(1+C_f\sqrt{\log B/D}\big)^r=B^{o_f(1)}.
$$

There are $O_f(B^n)$ choices of $s$. Adding the exceptional contributions proves (1). The principal limitation is the per-slice subpolynomial estimate in small genus. No polylogarithmic estimate for those slices is inferred from this argument.
