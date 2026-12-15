# Computing lattice descriptions for torus observations

Willy Nilsson directed the research. ChatGPT derived and wrote this reduction. This is a written argument assuming the stated upstream subspace bound. There is no new Lean verification, runtime guarantee or priority claim here.

## Input and output

Let $d\ge 0$ and let $K$ be a number field containing the finitely many algebraic input constants. Given

$$
F(m)=\sum_{i=1}^{s} c_i\chi_i(m),\qquad
\chi_i(m)=\prod_{j=1}^d \alpha_{ij}^{m_j},
\qquad m\in\mathbb Z^d,
$$

where $c_i\in K$ and $\alpha_{ij}\in K^\times$, one can compute a finite union of lattice cosets $b+L$ equal to the full zero set. Each $L\le\mathbb Z^d$ is specified by an integer basis, possibly empty. This includes the pullback of a Laurent polynomial along any translate of a homomorphism from $\mathbb Z^d$ to a split torus. Constructible conditions give Boolean combinations of cosets, hence Presburger formulas. A complement need not be a finite union of cosets.

## Arithmetic input and normalization

Use the Alpöge, anonymous collaborator and Claude [project 11 statement](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean) in the unofficial mirror, blob `f33cb35a6f853c1ac5295e49091df712d1c7a8d8`. The relevant proposition is `EffectiveSubspace.ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound`. We use $n=0$, so the exponent in that proposition is $r+1$. The argument below invokes it as a mathematical hypothesis. The [archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and [verification record](https://math.mit.edu/~drew/alpoge-anon-claude/) are separate from this deduction.

Write $D=[K:\mathbb Q]$. Use the ordinary absolute value at an archimedean place with multiplicity $e_v=1$ or $2$, and $|a|_v=(N\mathfrak p_v)^{-\operatorname{ord}_v(a)}$, $e_v=1$ at a finite place. For a nonzero vector $x$, put

$$
H_K(x)=\prod_v\|x\|_v^{e_v},\quad
\|x\|_v=\max_i |x_i|_v,\quad h(x)=D^{-1}\log H_K(x).
$$

Thus the source's `relativeLogHeight` is the product $H_K$ and its `affineHeight` on a nonzero vector is the projectively invariant $h$. Its `formHeight` prefixes a coefficient vector with $1$.

## Reduction on the number of terms

Discard zero coefficients and combine identical characters. Zero terms give the entire domain, one term gives the empty set, and two terms give a single multiplicative equation as treated below. For $s=r+1\ge3$, divide by the negative of the last term. The equation becomes $\sum_{i=1}^r x_i=1$ with $x_i=-(c_i/c_s)(\chi_i/\chi_s)(m)$. Choose $T$ containing the finite primes supporting the coefficients and bases in these expressions. Every $x_i$ is an $S$-unit for $S=T\cup S_\infty$.

Use the $R=r+1$ forms consisting of the coordinates and their sum. Each has form height zero. At each $v\in S$, replace a coordinate of maximum modulus by the sum in the coordinate frame. This gives independent forms $L_{v,i}$ since the replacement coefficient is one. On a solution the sum evaluates to $1$, so

$$
\prod_{v\in S}\prod_{i=1}^r
\left(\frac{|L_{v,i}(x)|_v}{\|x\|_v}\right)^{e_v}
=\prod_{v\in S}
\left(\frac{\prod_i|x_i|_v}{\|x\|_v^{r+1}}\right)^{e_v}
=H_K(x)^{-(r+1)}.
$$

The last step uses the product formula for each $x_i$ and unit norms outside $S$. This is precisely the required inequality, with equality. The frames may depend on the solution since the bound is uniform over the choices.

Take any computed integer $B$ strictly above

$$
\operatorname{singleBound}(r,r+1,D,0)
\left(1+\log|\operatorname{disc} K|+\sum_{v\in T}\log N\mathfrak p_v\right)
$$

using the function defined in the pinned file. Integer upper estimates for the logarithms suffice.

1. If $h(x)\le B$, enumerate a finite superset of the projective $K$-points of height at most $B$. For any representative $w$ with nonzero sum, the only possible $x$ is $w/\sum_iw_i$. Discard tuples having a zero coordinate and intersect the solutions of the $r$ multiplicative equations prescribing the remaining tuple.
2. If $h(x)>B$, the source supplies $y\in K^r\setminus\{0\}$ with $y\cdot x=0$ and $h(y)\le4^r(r+1)^2$. Enumerate a finite projective superset for $y$. For each candidate choose $j$ with $y_j\ne0$ and solve both equations
   $$
   \sum_i y_ix_i=0,\qquad \sum_{i\ne j}(1-y_i/y_j)x_i=1.
   $$
   Each has at most $r$ terms including any constant. Intersect their solution sets and take the union over candidates. These two equations together imply the original equation even when the candidate was extraneous.

The height enumerations need no comparison oracle for exact logarithmic heights. Normalize one nonzero coordinate to $1$. Each remaining coordinate has absolute logarithmic height at most the projective bound $C$ and degree at most $D$. Its primitive irreducible integer polynomial has coefficients bounded by $2^D\exp(DC)$ by the Mahler measure formula and elementary symmetric functions. Enumerate with any larger integer cutoff, then take the roots in $K$. Supersets are safe in both steps. Induction terminates since the term count drops on each recursive call. In particular no nondegeneracy promise on subsums is needed.

## Multiplicative equations and intersections

To solve $\prod_j a_j^{m_j}=b$ for nonzero algebraic numbers, compute the relation lattice of $(a_1,\ldots,a_d,b)$ and impose last exponent $-1$. Here is one termination argument. Collect the finite prime supports and archimedean places and form the real matrix of log absolute values of these generators. Its integer image is discrete by the $S$-unit theorem. Its kernel on integer vectors consists of products that are roots of unity, by Kronecker's theorem. Consequently the real matrix rank plus the rank of the exact multiplicative relation lattice equals $d+1$. Enumerate exact relations and certify nonzero real minors by successively refined interval bounds in parallel. Stop once the two lower bounds on rank sum to $d+1$. Saturate the span of the found integer relations using Smith normal form. The resulting lattice gives exactly the root-of-unity products. On its basis, compute each product and its finite order by exact arithmetic, then take the kernel of this finite group map by enumeration modulo a common multiple of the orders. This recovers the full relation lattice, including torsion constraints.

Integer linear systems compute the requested slice and projection and the intersection of any two cosets. Empty intersections are discarded. Hence every recursive step has finite effective output.

## Scope and related work

Laurent's [1984 theorem](https://doi.org/10.1007/BF01388597) is the classical geometric context for the coset conclusion. Van den Dries and Günaydın study [fields with a small multiplicative group](https://web.bogazici.edu.tr/ayhan.gunaydin/Real.pdf), including the Mann property, axiomatization and induced group structure. Goel's [December 2026 preprint, Theorem 1A](https://hexagonmath.org/pdf/2612.01979v1#page=5) announces an effective result for general semiabelian varieties over number fields. Its torus case overlaps the conclusion here. The proof above uses the specified subspace estimate directly and makes no use of that preprint's proof. It covers algebraic characters of arbitrary finite rank with finitely many fixed generators. Clock-dependent coefficients outside the character class and additive coordinates require separate arguments.
