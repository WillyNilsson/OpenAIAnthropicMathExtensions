# The optimal single logarithm over the rationals

Research note, 15 December 2026. ChatGPT performed the work under Willy Nilsson's direction. This is a proposed written deduction. The quadric estimate below is classical in nature. The intended contribution is what it implies **together with** the other genera.

## Proposed theorem

Let $f:X\to\mathbb P^n_{\mathbb Q}$ be a fixed dominant generically finite morphism of degree at least two with integral source. Under the uniform Mordell and integral-point hypotheses in [SERRE.md](SERRE.md), for $B\ge2$,
$$
 \#\{x\in f(X(\mathbb Q)):H(x)\le B\}\ll_f B^n\log(2B).
$$
For each $n\ge2$ the logarithm is needed in this generality. The line-genus assertions concern the geometrically integral case. Otherwise all rational points lie above the excluded proper closed target, as explained in [PROJECTIVE.md](PROJECTIVE.md). For covers of degree at least three, or double covers whose general line has positive geometric genus, the proposed upper bound already holds with any fixed positive power of the logarithm. This is a statement for each fixed cover. The constants need not be uniform in its height or degree. Finite unions preserve the estimate. A proper closed subset adds $O(B^n)$ by the grid bound.

Shrink to the finite étale locus, charging its complement to the last estimate. For $n=1$, normalize the source. In genus zero a rational point identifies the curve with the line, where functoriality of height gives $O_f(B^{2/d})$ points for degree $d$. In genus one the Mordell–Weil lattice and canonical height comparison give a fixed power of $\log(2B)$, and in higher genus there are only finitely many points. We now take $n\ge2$. The only remaining case after [SERRE.md](SERRE.md) is a quadratic extension with rational general line section (geometric genus zero).

## The quadratic model

Work first with a geometrically integral cover as in [PROJECTIVE.md](PROJECTIVE.md). Write the extension by adjoining a square root of a rational function. Taking the squarefree product of the homogeneous prime factors of odd valuation gives a form $F$ of even degree, including a nonzero constant factor. Indeed one can start with numerator and denominator homogeneous of the same degree, multiply them, and remove squares. Off a fixed proper closed set a rational lift therefore implies $F(x)$ is a rational square for a primitive representative $x$. A general geometric line meets the reduced branch divisor transversely away from its singular locus. The restricted double cover has $\deg F$ simple branch points. Riemann–Hurwitz and genus zero give $\deg F=2$. Scale by a square to make $F$ integral. Then $F(x)=y^2$ with integral $|y|\ll_f B$.

Thus it suffices to bound the integer zeros of a fixed rational quadratic form in $n+2$ variables of rank at least three, in a box of radius $O_f(B)$. Here the rank follows from squarefreeness of $F$. If every rational zero is in the radical, the grid estimate suffices. Otherwise split off a rational hyperbolic plane through a nonradical rational zero. Clearing fixed denominators in the change of variables, enlarging the box by a fixed factor and absorbing a constant into one coordinate, we can count
$$
 uv=Q(z),\qquad z\in\mathbb Z^n,\qquad |u|,|v|,\|z\|_\infty\le X\asymp_f B,
$$
where $Q$ is a fixed nonzero integral diagonal quadratic form. Arrange that its first coefficient is nonzero. We count all representatives for this upper bound.

## A divisor estimate in a short interval

Set $\rho(m)=\#\{z\bmod m:Q(z)=0\bmod m\}$ and $R(m)=\rho(m)/m^{n-1}$. We claim
$$
 \sum_{m\le T}R(m)\ll_Q T\log(2T). \tag{1}
$$
In rank one, $Q=a z_1^2$. If $m=b^2 c$ with $c$ squarefree, then $R(m)\le |a|b$ by prime powers. Summing $b\lfloor T/b^2\rfloor$ suffices.

In higher rank fix two nonzero coefficients $a,b$. Freeze the other variables modulo $p^h$ and count $a x^2+b y^2=w$ modulo $p^h$. For $p\nmid 2ab$, in the split case the form is a product of two independent coordinates up to a unit. Partition by valuation of the first factor to get at most $(h+1)p^h$ solutions. In the nonsplit case the valuation of the form is twice the smaller coordinate valuation when below $h$. For nonzero $w$ of valuation $2j<h$, divide out $p^{2j}$. The resulting unit norm equation has $p+1$ solutions modulo $p$, each with $p$ lifts at each next step by smoothness. Restoring the two coordinates gives $(1+1/p)p^h$ possibilities. For $w=0$ both coordinates must be divisible by $p^{\lceil h/2\rceil}$, giving at most $p^h$.

For a fixed bad prime the bound is $O_{Q,p}((h+1)p^h)$. Here is one way to see the uniformity in $w$. Partition by $j$ the smaller of the coordinate valuations. If $2j\ge h$ the total count is at most $p^h$. Otherwise divide by $p^{2j}$. One coordinate is a unit. Once the other is fixed, the number of possibilities for this unit modulo $p^{h-2j}$ is bounded by $4p^{\max(v_p(a),v_p(b))}$ by division by the coefficient and the unit square-root bound, including the case of small modulus. The unused lifts contribute $p^{2j}$. Summing gives the assertion.

Consequently $R(m)\ll_Q\tau(m)$ in higher rank by multiplicativity, with only finitely many bad factors. This proves (1).

The $u=0$ term contributes $O_Q(X^n)$ since $Q(z)=0$ costs one variable. For $|u|=m\ge1$ a residue vector counted by $\rho(m)$ gives $O((X/m)^{n-1})$ choices for the last $n-1$ coordinates. For the first coordinate, $|Q(z)|\le mX$ cuts out at most two intervals of total length $O_Q(\sqrt{mX})$, uniformly in those other coordinates. This follows by taking square roots of the endpoints of an interval of length $O_Q(mX)$ after intersecting it with the nonnegative axis. There are $O_Q(\sqrt{X/m})$ choices in the required residue class. The coordinate $v$ is forced. By (1) and partial summation the total is
$$
 \ll_Q X^n+X^{n-1/2}\sum_{m\le X} R(m)m^{-1/2}
 \ll_Q X^n\log(2X).
$$
This concludes the upper bound. Only the nonquadric cases use the December inputs.

## Why one logarithm is necessary

Take the double cover $y^2=x_0x_1$ of projective space, with $y$ of weight one. Its projection is everywhere defined, integral and of degree two. Choose positive squarefree $a\le B/4$, coprime positive $r,s\le\sqrt{B/a}$, and $x_0=ar^2,x_1=as^2$. There are $\gg B/a$ coprime pairs by the elementary coprime density estimate. Choose $1\le x_2\le B$ coprime to $a$ and each remaining coordinate between $1$ and $B$. This gives primitive positive vectors with unique parameters. Their number is
$$
 \gg_n B^n\sum_{a\le B/4}\mu^2(a)\varphi(a)/a^2\gg_n B^n\log B .
$$
For the last inequality the multiplicative function $h(a)=\mu^2(a)\varphi(a)/a$ has positive mean. Indeed $h=1*g$ for Dirichlet convolution, with $g(p)=-1/p$, $g(p^2)=-1+1/p$ and $g(p^k)=0$ for $k\ge3$. The series $\sum |g(m)|/m$ converges and $\prod_p(1+g(p)/p+g(p^2)/p^2)>0$. Sum the convolution by dominated convergence and use partial summation. This proves sharpness for every $n\ge2$.
