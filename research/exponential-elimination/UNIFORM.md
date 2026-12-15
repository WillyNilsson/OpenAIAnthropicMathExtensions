# Recovering the parameter presentation from an isolated root

Research note, 15 December 2026. ChatGPT performed the work under Willy Nilsson's direction. This proposed uniform case of [the parameter theorem](PARAMETERS.md) uses the same complex Schanuel inequality. It has no separate formal verification or independent human review.

## A class of inputs

Write $K=\overline{\mathbb Q}$. Suppose $z\in\mathbb C^n$ is given as the unique root in a specified open rational box of $n$ equations $P(z,\exp z)=0$ over $K$, with invertible analytic Jacobian there at the root. Supply also monic equations for each $z_i$ over $K[Y^{\pm1},1/D(Y)]$ valid at $Y=\exp z$, with $D(Y)\ne0$. All of these are promises on the input. The equations need only hold at the chosen point. The finite branch procedures of [ELIMINATION.md](ELIMINATION.md) with coefficients in $K(z,\exp z)$ then have a **uniform** algorithm returning constructible counts on algebraic data.

For instance one can use any isolated simple solution of $\exp z=1+2z$ in a box isolating it. The root zero and the nonzero real root have different rational ranks. The algorithm has to distinguish them.

## Equality first

We can test any polynomial equality on $(z,\exp z)$ by [Richardson's zero recognition method](https://cs.nyu.edu/~exact/pap/rootBounds/richardson/richardsonSimplified95.pdf). Here is a direct description of the needed version. A simple isolated root can be approximated arbitrarily closely by enumerating rational subboxes with a certified contracting Newton map with fixed approximate inverse Jacobian. At the true root suitable arbitrarily small boxes exist. Nonvanishing is thus semidecidable.

For the converse enumerate all dimensions $d$, integral unimodular changes $z=U(t,0)$ and choices of $d$ equations after substitution, writing $Y=\exp t$ and using Laurent monomials for the original exponentials. Search for a certified simple analytic zero of the chosen equations mapping into the input box. In $(t,Y)$ compute the irreducible components of these algebraic equations on the torus chart. Require one component on which the full system and the requested equality vanish identically. Certify the analytic zero avoids every other component by approximation. These tests are sound by uniqueness in the original box. Dimension zero uses the empty tuple directly.

If the requested equality holds, use the change given by the full saturated lattice of homogeneous rational relations on $z$, with $d$ its rational rank. The restricted analytic Jacobian has rank $d$. Choose a nonsingular minor. At the point the algebraic differential of these equations has rank $d$ too, since its restriction to the exponential graph already has that rank. The point therefore lies on a unique smooth component of dimension $d$. Schanuel forces the point to be generic there over $K$, so all requested identities hold on it. Dovetailing the searches terminates.

## Certifying that no relation is missing

Start with $t=z$ of length $d=n$ and reduce the length as soon as a nontrivial homogeneous integral relation is certified. After a reduction by a unimodular change, the monic equations still imply finiteness over the torus where the transformed denominator is nonzero. Indeed each new additive coordinate is an integral linear combination of the old ones. Keep all original monic equations after substitution. At any stage let $Y=\exp t$ and $k$ be the true rational rank of $t$. The monic conditions and Schanuel imply
$$
 \operatorname{trdeg}_K K(Y)=k.
$$
Thus $Y$ is generic on the connected subtorus cut out by $Y^m=1$ for $m\cdot t=0$.

Select an irreducible component through $(t,Y)$ of the algebraic incidence of the transformed monic equations on this open torus chart. Membership is decidable by the preceding equality test, even after the changes, since all coordinates are explicit Laurent or linear expressions in the original ones. If the projection is nondominant choose a nonzero Laurent annihilator on its image. If dominant, first check whether any nonzero rational form in the additive coordinates vanishes identically there. This is finite linear algebra after reduction modulo the prime ideal, expanding algebraic coefficients in a rational basis of a number field. Use such a relation immediately if present.

Otherwise use the determinant construction in [GENERICITY.md](GENERICITY.md) on the component. Its function field is finite over $K(Y)$. The norm of a nonzero integral linear form, multiplied by a common denominator to the appropriate power, has support in a fixed computable finite set, independent of the form. It is nonzero as a polynomial. By its characteristic polynomial identity it vanishes at every point where that form vanishes, even if the common denominator vanishes there. Only absence of identically zero forms is required.

In either projection case, if $k<d$ there is consequently a nonzero Laurent polynomial with the prescribed bounded support vanishing at $Y$. By genericity on the subtorus, some two distinct support exponents agree as characters there. Their difference annihilates $t$ **additively**, by saturation of its relation lattice. Test every such difference by zero recognition. A success reduces $d$. Failure proves full rank. This terminates without an unbounded search for a rank certificate.

## Uniform branch elimination

At full rank the tuple $\beta=\exp t$ is algebraically independent, and $(t,\beta)$ is generic on the selected component. For every $M>0$ the field $D_M=K(t,\exp(t/M))$ is a finite extension of the rational function field in $v=\exp(t/M)$. A presentation is computable by pulling the component back by $v\mapsto v^M$ and selecting the component through the actual point. It is unique by genericity and dimension, and all others can be excluded by approximation. This handles the coherent choices of roots.

For a new branch of arguments $w$, append $t$ and apply Schanuel. Monicity for $t$ and triangular algebraicity for $w$ give equality of the transcendence degree with the joint rational rank. In particular no nonzero logarithm of an algebraic number can appear in the forward field. To see this, append it as the final argument of a finite construction. If independent it increases rank without adding transcendence degree. If dependent, its exponential is a nonconstant rational monomial in independent basis exponentials, also impossible.

In the dimension-drop step of elimination, take the norm of the nonzero annihilating polynomial in the new outputs over $D_M/K(v)$, then clear Laurent denominators. The resulting polynomial in $v$ and the new outputs is nonzero. Both norm and support after specialization at algebraic input data are effective by finite multiplication matrices and coefficient tests over $K$. Two monomials must collide by joint rank equality. Their new-output exponents differ, since the $t_i$ are independent. This solves for one new argument with an extra rational linear combination of $t$ as in the parameter proof. Enlarge $M$ by a multiple to handle the resulting rational exponents. The other cases use only arithmetic in the computed fields. This proves the claimed uniformity.

This argument leaves arbitrary singular presentations and the absence of the supplied finite-projection conditions untreated. The general parameter classification remains nonuniform.
