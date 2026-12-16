# Rare positive observations near a curved zero set

**Research draft, 16 December 2026.** Willy Nilsson directs this research. Claude Fable identified the exponential versus polynomial gap, supplied the short finiteness proof and suggested a curved example and square-root counting. Codex proposed the lattice proof of a selected-scale lower bound. GPT-6.3 Astra [reviewed and extended it](astra-curves.txt), including the averaging idea, a finite-type counterexample, and a stronger proposed asymptotic. The argument below integrates the lower bound and gives an explicit integer recurrence. No priority claim, human review or Lean certification.

## 1. What can be decided just from the size gap?

Take a nondegenerate integer recurrence as in [Recovery §1](Recovery.md) with spectral radius $R>1$ and nonpositive leading expression $F$ on the whole orbit closure. Suppose
$$
 u_n=n^p R^n F(\xi^n)+r_n,\qquad
 |r_n|\le C n^b(\rho R)^n,\qquad 0<\rho<1.
$$
This is an assumption on **every remaining term**, including lower powers in the polynomial coefficients of the dominant roots. If $u_n\ge0$ then $0\le u_n\le |r_n|$. But [Recovery §3](Recovery.md) gives $|u_n|=R^{n+o(n)}$, impossible for large $n$. Thus the clipped set is finite for *any* shape of the zero set. The same applies after splitting a degenerate recurrence into residue classes and recomputing the surviving terms on each branch that satisfies the hypotheses.

The noncancellation input is classical. Compare [Ouaknine and Worrell, Ultimate Positivity, Theorem 4.1 and Proposition 4.2](https://arxiv.org/pdf/1309.1914#page=8) for simple sequences. The conclusion here also follows by applying that argument to the leading simple exponential sum, with a common polynomial prefactor. The ineffective proof gives decidability for each fixed finite predicate, since its elements can be named by numerals. It does **not** by itself list the elements or give a uniform algorithm to find the last one. If the zeros on the algebraic phase torus are isolated, one can instead combine algebraic separation from those finitely many points by linear forms in logarithms with a power lower bound for $-F$ in terms of distance to the zeros. Exact hits of a fixed nontorsion coordinate at an algebraic target have bounded index by logarithmic height. The effective version needs the quantitative constants and this extra local bound.

When $r_n$ is of size $n^{p-1}R^n$, this reasoning stops. A nonnegative value then requires $F(\xi^n)\ge -O(1/n)$. Even with a single zero this need not single out best approximations. For example in [Thin.md](Thin.md) every sufficiently large convergent denominator $q$ and multiples $n=jq$ with $1\le j\le c q^{1/3}$ for sufficiently small absolute $c>0$ give positive observations. Indeed $n\|n\alpha\|^2\le j^3/q$, with $\|\cdot\|$ distance to the nearest integer. When $j>1$ the smaller denominator $q$ already has strictly smaller error. In particular these are not all best approximations.

For a zero coset $a+H$ on a compact phase torus, distance to that coset is distance to the target in the quotient with the quotient metric. This reduces the **proximity** problem. The first lower-order coefficient may vary along $H$, as may the transverse vanishing order at intersections. In general the quotient alone need not decide whether a near hit is accepted. Even if the next coefficient vanishes on the zero set, one cannot just discard it. The model $-n y^2+y$ has value $1/(4n)$ at $y=1/(2n)$.

## 2. A lower bound in shrinking neighborhoods

Let $\alpha\in\mathbb R^D$, $D\ge2$, with $1,\alpha_1,\ldots,\alpha_D$ linearly independent over $\mathbb Q$. Distances on the torus are Euclidean modulo the integer lattice. Let $\Sigma$ be a compact smooth embedded hypersurface patch with smooth boundary, nowhere zero Gaussian curvature, and surface area $S$. An embedded curved arc of length $S$ in dimension two is the motivating case.

**Proposed theorem.** There is an unbounded sequence of dyadic integers $N$ such that for every fixed $c>0$,
$$
 \liminf
 \frac{\#\{N\le n<2N:\operatorname{dist}(n\alpha,\Sigma)<cN^{-1/D}\}}
 {N^{1-1/D}}\ \ge\ 2cS.                                         \tag{1}
$$
The limit inferior is along the selected sequence only. No Diophantine exponent is assumed. The dimension matters. For a curve in dimension two the radius is $c/\sqrt N$. The higher-dimensional statement at $N^{-1/D}$ by itself does not give the same polynomial-gap result there.

### A proof using two short vectors

For positive real $X$ form the determinant-one lattice in dimension $D+1$
$$
 \Lambda_X=\{(n/X,X^{1/D}(n\alpha-p)): n\in\mathbb Z,\ p\in\mathbb Z^D\}.
$$
Its dual consists of $(X(k-m\cdot\alpha),m/X^{1/D})$ with $k\in\mathbb Z,\ m\in\mathbb Z^D$. In particular the spatial integer frequency of a bounded nonzero dual vector must tend to infinity as $X$ grows. Otherwise a fixed nonzero $m$ would have $m\cdot\alpha$ integral, or the vector would be zero.

Use either of two sequences of scales.

* If the shortest vector is bounded away from zero along an unbounded sequence, round those scales down to powers of two. This changes lengths by bounded factors. The dual lattices are then uniformly separated, for instance by Mahler compactness and continuity of duality. Equivalently a very short primitive dual vector would give a perpendicular rank-$D$ lattice of very small covolume and hence a short primal vector by packing.
* Otherwise the shortest length tends to zero. At arbitrarily large scales two independent shortest vectors tie. Indeed on a compact interval of scales only finitely many labels compete. In the absence of a tie of independent directions the primitive shortest label is locally constant up to sign. No fixed nonzero label can stay shortest forever because its spatial component eventually diverges. Round these switching scales down to powers of two. We still have two independent vectors $v_1,v_2$ with lengths $o(1)$.

Write $B=N^{1/D}$ at the selected scales. In the second case let $W_N$ be the spatial projection of the orthogonal complement of $\operatorname{span}(v_1,v_2)$. This has dimension at most $D-1$. Enlarge it to a hyperplane if needed and pass to a subsequence converging to a hyperplane $W$. Every frequency annihilating the two vectors has its spatial component in $W_N$. Moreover each spatial integer frequency $m$ then occurs at most once. A purely temporal nonzero difference would annihilate both vectors, impossible since small nonzero lattice vectors have nonzero time coordinate.

**The counting function.** Work in the interior of a smooth coordinate patch $\gamma(s)$ of the surface with smooth unit normal $\nu(s)$, and take a nonnegative smooth weight at most one, compactly supported in
$$
 1<t<2,\qquad s\text{ in the patch},\qquad -c<r<c .
$$
Use this weight on the scaled tube $(t,B\gamma(s)+r\nu(s))$ and zero outside. Its integral divided by $B^{D-1}$ tends to the integral of the weight with respect to time, surface area and normal distance, since the normalized Jacobian tends smoothly to the area density. We may sum such weights on finitely many disjoint compact subpatches with positive margins. Torus lifts on a chart do not introduce multiplicity, since the original tube radii tend to zero and the selected subpatches are separated.

In the first case, convolve the weight in ambient scaled coordinates with a smooth probability density supported in a sufficiently small fixed ball. In the second case, convolve it instead with the probability distribution of $a v_1+b v_2$ for independent uniform $a,b\in[-1/2,1/2]$. Both operations keep the function between zero and one and within the target tube and time interval, by the margins. The latter support displacement is $o(1)$. The second convolution kills **exactly the unwanted frequencies** in the lattice sum. Indeed each dual pairing with a $v_i$ is an integer, and the integral of its character over one unit interval vanishes unless that integer is zero. This uses no fundamental-domain assumption on the selected pair.

Apply [Poisson summation on a lattice](https://people.math.harvard.edu/~elkies/M272.19/sep16.pdf). For a dual vector $(a,m/B)$ the unaveraged Fourier coefficient divided by $B^{D-1}$ is an integral with phase
$$
 -2\pi\bigl(at + m\cdot(\gamma(s)+(r/B)\nu(s))\bigr).
$$
The amplitude and all fixed-order derivatives are uniformly bounded. The zero frequency has just the volume limit described above.

**First case.** For bounded nonzero dual frequencies, $|m|\to\infty$. The surface integral tends to zero uniformly in their directions. One direct proof is to pass to a limiting direction, remove neighborhoods of arbitrarily small area of the points whose normal is parallel to it, and integrate by parts on the remainder. The exceptional points are locally isolated by nonsingular curvature and have area zero. The $O(1/B)$ perturbation in the phase gradient is harmless. Uniform separation bounds the number of bounded frequencies. The smooth ambient convolution gives arbitrarily fast decay in the full frequency, so the discarded tail is uniformly small.

**Second case.** Use subpatches where the normal stays a positive angle from $W$. Every surviving nonzero frequency has $m\ne0$ and direction in $W_N$. The tangential derivative of the phase in $s$ then has size at least a constant times $|m|$ uniformly for large $N$. Repeated integration by parts gives $O_A((1+|m|)^{-A})$ for each fixed $A$, independently of the temporal frequency. To see the uniformity, divide the spatial phase by $|m|$ and differentiate in a finite partition of charts along coordinates with derivative bounded away from zero. All its derivatives on those charts are bounded. For each fixed nonzero $m$, the time frequency has magnitude at least $N\|m\cdot\alpha\|\to\infty$, so its contribution tends to zero by integration in $t$. There is at most one surviving frequency per $m$. Summation by domination with $A>D$ proves convergence to the volume term on these patches.

Finally the surface normals belonging to $W$ have surface measure zero because the Gauss map is locally invertible. Exhaust the interior away from that null set by separated compact subpatches, and take smooth weights filling out the time and radial intervals. The ambient smoothing radius in the first case can be fixed separately for each choice of margins. Positivity gives (1). The choice of scales preceded all the weights and $c$. This proves the claimed simultaneity.

### How much more might be true?

[Astra §§4–7](astra-curves.txt) propose equality in (1) along specially chosen scales in dimension two by controlling exceptional near-tangencies. That is a stronger and less checked argument. The lower bound above needs no upper control at tangencies. It suffices for the application below.

## 3. Application to an integer recurrence

Suppose $D=2$ and near a curved regular arc $\Gamma\subseteq\{f=0\}$ one has
$$
 u_n=R^n\bigl(g(n\alpha)-n f(n\alpha)^2+o(1)\bigr),\quad R>1,
$$
with $f$ locally Lipschitz and $g$ continuous and positive somewhere on that arc. Shorten it to a positive-length subarc with $g\ge g_0>0$ in a neighborhood. If $|f(x)|\le K\operatorname{dist}(x,\Gamma)$ there, choose $c$ with $2K^2c^2<g_0/2$. For the hits in (1), $n f(n\alpha)^2<g_0/2$. Thus **infinitely many dyadic blocks contain at least a constant times $\sqrt N$ positive observations**, even bounded below by a fixed positive multiple of $R^n$. There are also that many distinct positive values up to a constant factor, since the values at these hits are between two positive constants times $R^n$ and a fixed separation in $n$ makes the intervals disjoint. The same conclusion holds when a smooth nonpositive leading function has zero gradient on the arc and bounded second derivatives, by Taylor's inequality.

For an exact example put
$$
 v_n=13^n\operatorname{Re}(3+4i)^n+
        5^n\operatorname{Re}(5+12i)^n-65^n,\qquad
 u_n=4225^n-nv_n^2 ,
$$
where the real part is taken **after** exponentiation. These are integer recurrences by conjugate expansion and closure under products and polynomial weights. For phases defined by $e^{2\pi i\alpha_1}=(3+4i)/5$ and $e^{2\pi i\alpha_2}=(5+12i)/13$, one has $v_n=65^n f(n\alpha)$ with $f(x,y)=\cos(2\pi x)+\cos(2\pi y)-1$. The two phases are $(2+i)/(2-i)$ and $(3+2i)/(3-2i)$. Valuations at Gaussian primes above five and thirteen separately force both exponents of any multiplicative relation to vanish. Thus the required independence holds. At $(1/6,1/6)$ the gradient is nonzero and the Hessian is negative definite, so a curved regular arc exists. No estimate on continued fractions was used.

The [exact experiment](check_neutral.py) at indices $1$ through $8191$ finds 82 positive terms, including 58 at least half the exponential scale. The positive counts in the last four dyadic blocks were 8, 13, 22 and 21. These observations are a diagnostic only. The proof does not identify a last exceptional scale, prove a full-sequence density law or recover the hidden state from the clipped predicate.

## 4. Why a power saving alone is insufficient

For a width $N^{-1/2}$ in two dimensions, a normalized counting error $O(N^{-\delta})$ of unspecified exponent need not be smaller than the main term. There is also a concrete obstruction. The following example, developed with [Astra §9](astra-curves.txt), concerns **finite Diophantine type**, with no claim that the phases are algebraic.

Take $\xi=\sum_{j\ge1}2^{-16^j}$ and $\alpha=(\xi,\xi^2)$. The truncation $\xi_j=a_j/b_j$ has $b_j=2^{16^j}$ and error $O(b_j^{-16})$. Every nonzero integral polynomial $P$ of degree at most two and height $H\ge2$ satisfies $|P(\xi)|\gg H^{-C}$ for a fixed $C$. Choose the first $b_j\ge H$ and one of the next three truncations starting there which is not a root. Its evaluation is at least $b_i^{-2}$ in magnitude, the change to $\xi$ is $O(Hb_i^{-16})$, and $b_i\ll H^{16^3}$. Thus the vector is totally irrational and $\|m\cdot\alpha\|\gg |m|^{-C}$. This implies ordinary box discrepancy with a power saving. For instance smooth each box at scale $\epsilon$, using upper and lower approximations by convolution of slightly enlarged or eroded boxes with a smooth probability kernel. The boundary volume costs $O(\epsilon)$. Geometric sums at nonzero frequencies cost $O(|m|^C/N)$ after normalization. Summing with the kernel's rapid decay costs $O(1/(N\epsilon^{C+2}))$. Choose $\epsilon$ a sufficiently small negative power of $N$.

Yet for $q=b_j^2$, the vector lies within $O(q^{-8})$ of the rational grid of denominator $q$. The circle $x^2+y^2=1/9$ stays at distance $\gg q^{-2}$ from that grid since $9(a^2+b^2)-q^2$ is a nonzero integer for powers of two $q$. Take an interior arc in a chart. At the dyadic scale $N=q^5$ each point through time $2N$ lies within $O(q^{-3})$ of the grid, so even the entire prefix avoids the arc's $c/\sqrt N$ tube for large $j$. For an arc through the origin at the same scales all multiples of $q$ in the block hit, giving order at least $q^4$ hits. This refutes a general all-block conclusion from finite type. It leaves the all-block question for algebraic phases unresolved.
