# A log-free bound for rational sections with at least three poles

Research note, 15 December 2026. ChatGPT performed the work under Willy Nilsson's direction. This is a separate candidate deduction from OpenAI's truncated Vojta inequality. It requires review, especially of the descent of the low-height parameters. The general single-logarithm bound in [SHARP.md](SHARP.md) is independent of this refinement.

## Claim

In the setting of [SERRE.md](SERRE.md), if $g=0$ and $d\ge3$, then $N_f(B)\ll_f B^n$. The key distinction is between a rational function of the line parameters that occasionally takes integral values and a linear form that always clears the variable denominators.

Use the same fixed unramified point $e$, integral representatives $[s:t]$ and a fixed finite Galois field $K$ splitting the poles. Put three pole sections at $0,1,\infty$ with coordinate $z$. The map is
$$
 t=R(s,z),\qquad R\in K(s_1,\ldots,s_n)(z).
$$
It has degree $d$ in $z$ over the function field. Remove a fixed proper closed set of $s$ wherever necessary, at cost $O_f(B^n)$. Scaling $s$ by $\lambda$ describes the same projective line, with target coordinate scaled by $\lambda$. The ordered triple is unchanged and its normalized coordinate is unique. Hence
$$
 R(\lambda s,z)=\lambda R(s,z).
$$
Take the reduced fraction $R=A/D$ over $K[s,z]$. These polynomials have no common zero in finite $z$ on every remaining slice after including their resultant and leading coefficients in the exclusion. In particular any lift over a finite target has $D(s,z)\ne0$.

## Large coordinate height

Let $L=\log(2B)$ and fix $\gamma>0$ small. By [the simultaneous spreading argument](SERRE.md), on any slice the rational lifts all give $z\in K$ avoiding $0,1,\infty$ in reduction outside places over a nonzero integer $P(s)$ of size $(2B)^{O_f(1)}$. Consider any ordered $m$-tuple of these coordinates of logarithmic height at least $\gamma L$ each. Apply [OpenAI's truncated Vojta Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex) over the fixed field $K$ on $(\mathbb P^1)^m$ with boundary the union of the three coordinate sections per factor. The log canonical divisor is the sum of hyperplane classes of the factors, ample. Taking it as auxiliary height, with $\epsilon=1/2$, gives off a proper closed locus
$$
 \tfrac12\sum_i h(z_i)\le C_f L+O_{f,m}(1).
$$
The truncated count at a place meeting any number of sections costs only one copy of that place. Its coefficient $C_f$ is consequently independent of $m$. Take $m>2(C_f+1)/\gamma$. Every such tuple lies in the proper exceptional locus for large $B$. A nonzero polynomial vanishing on that locus on the finite chart cannot vanish on a full Cartesian power of more points than its individual degree, by successive univariate interpolation. This bounds the number of large coordinates on each slice by a fixed constant.

## Low coordinates with a denominator depending on the slice

There are $O_f(\exp(C_K\gamma L))$ elements of $K$ of height below $\gamma L$, by the elementary bounded-degree height count. For each such $z$ consider $R_z(s)=R(s,z)$, excluding identically zero denominators. If some conjugate of $R_z$ as a rational function differs from it, then $R_z(s)\in\mathbb Q$ forces the vanishing of a nonzero bounded-degree polynomial in $s$. This costs $O_f(B^{n-1})$ vectors. Otherwise $R_z\in\mathbb Q(s)$. In reduced form its numerator and denominator have bounded degree and integral coefficients of size $(2B)^{O_f(1)}$ after common scaling. For example solve the cross-multiplication identity with the original specialized pair by linear algebra over a fixed rational basis of $K$, using the least possible total degree bound on the pair. A minimal pair is coprime up to a common scalar. Bounded-size minors give the asserted heights.

Suppose the reduced denominator is nonconstant. By one of finitely many unimodular changes, make its leading coefficient in the last variable a nonzero constant using a primitive direction where its top form does not vanish. Such a direction can be chosen from a fixed bounded grid by the degree bound. The box is enlarged by a fixed factor. The resultant in that variable of the coprime pair is a nonzero polynomial in the remaining variables, with bounded degree and coefficients of polynomial size. The possible exceptional vectors of the remaining variables where it vanishes cost $O_f(B^{n-1})$ including the free last variable. Otherwise integrality forces the nonzero denominator value to divide the specialized resultant, by the integral Bézout identity. There are $O_{f,\epsilon}(B^\epsilon)$ choices, each giving boundedly many last coordinates. This proves an $O_{f,\epsilon}(B^{n-1+\epsilon})$ bound per low coordinate. Choose $\epsilon$ and then $\gamma$ small enough so their total is $O_f(B^n)$.

If the denominator of $R$ in $K(z)[s]$ depends on $s$, the specializations at which $R_z$ is a polynomial are finite. Indeed divide the numerator by the single denominator using a monomial order in $s$ over $K(z)$. A nonzero remainder and the leading terms survive away from finitely many values. The exceptional $z$ each give at most one $t$ per $s$, which suffices.

## Low coordinates when the entire family is linear

It remains to consider $R\in K(z)[s]$. Homogeneity forces
$$
 R(s,z)=\sum_{j=1}^n a_j(z)s_j,\qquad a_j\in K(z).
$$
All poles of the generic function of $z$ are now constant, since they are exactly the union of the poles of the $a_j$. Their common pole divisor, with maximum order at each point, has degree $d$ by taking generic $s$. Shrink the parameter open to retain all poles. Each fixed point over $e$ therefore has constant $z$-coordinate, since it is a section with values in this fixed finite set.

This gives a fixed descent condition on $z$. For each $\sigma\in\operatorname{Gal}(K/\mathbb Q)$ the conjugate normalized coordinate differs from the original by a fractional linear transformation independent of $s$. Indeed its three marked poles are among the same constant sections. Consequently all rational lifts at rational $s$ have $z$ fixed by the same semilinear transformations of $\mathbb P^1(K)$, each a fractional linear map composed with $\sigma$. If there are fewer than three common fixed points, the bound is immediate. Otherwise take a fixed fractional linear coordinate $w$ sending three common fixed points to $0,1,\infty$. In this coordinate each semilinear map acts just by $\sigma$, since its linear fractional part fixes those three points. Thus every rational lift has $w\in\mathbb P^1(\mathbb Q)$.

We already counted low coordinates for which the coefficient vector is not rational by the conjugate test. For each remaining one form the primitive normal vector to the hyperplane $t=\sum a_j(z)s_j$. Its maximum norm is
$$
 H([1:a_1(z):\ldots:a_n(z)])\asymp_f H(w)^d.
$$
Indeed clearing the common pole divisor gives a base-point-free linear system of degree $d$ with the constant section included. Height functoriality and the fixed change of coordinate give the comparison.

For a primitive integral normal of maximum norm $M$, choose a coefficient of modulus $M$ and solve for that coordinate. The others satisfy a surjective linear congruence modulo $M$ by primitivity. When $M\le B$ there are $O_f(B^n/M)$ vectors in the enlarged box by counting residue classes. For low $z$ we have $M\ll_f(2B)^{d\gamma}$, so take $\gamma<1/d$. Summing costs $O_f(B^n)$ since $\sum_{w\in\mathbb P^1(\mathbb Q)} H(w)^{-d}<\infty$ for $d>2$. This proves the claimed improvement. The failure of this last series at degree two agrees with the lower bound in [SHARP.md](SHARP.md).
