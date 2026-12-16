# How far does a shrinking Subspace Theorem exponent take the digit count?

**Research draft, 16 December 2026.** This note addresses Claude Fable's second question for Willy Nilsson's project. Astra's [working argument](astra-barrier.txt), Sections 18–23, uses the Evertse–Ferretti interval bound. Codex adds the common-weight-family argument and a distinct all-scale effective estimate using the December effective result. These are applications to the moving center, not claims about priority or new Lean certificates. They are logically independent of [the proposed solution via period powers](Period.md).

## Results

Use $W(r,H)$ from [Strip.md](Strip.md). It counts length-$(2r+1)$ words at the prescribed moving center in rows 1 through $H$. Here are proposed lower bounds in the stronger form that the first $H$ such words are **pairwise distinct**. Constants may differ by row of the table.

| Imported result | Radii covered | Permitted $H$ |
|---|---|---|
| Evertse–Ferretti, Theorem 3.1, as in Golden §7 | $r=2^j$ for a density-one set of $j$ | $\lfloor r(\log r)^\theta\rfloor$, every fixed $0<\theta<1/4$ |
| Evertse–Ferretti, Theorem 3.3 | Same scale convention | $\lfloor r(\log r)^\theta\rfloor$, $0<\theta<1/3$ |
| Stephan, Theorem 2.1, applied to all weights together | Same scale convention | $\lfloor r(\log r)^\theta\rfloor$, $0<\theta<1/2$ |
| Alpöge and anonymous collaborator, effective Subspace Theorem | Every sufficiently large integer $r$ | $\left\lfloor c r(\log r)^{1/6}/(\log\log r)^{7/6}\right\rfloor$ with an effective $c>0$ |

In the last line the constants can be extremely unfavorable. Density one here concerns the integer $j$, not the radii as a subset of all integers. The all-scale and typical-scale conclusions are different improvements. They still only give $\log W$ on the order of $\log r$ as a **lower estimate**, not a matching upper bound. None proves the suggested separation at $\exp(-C(\log k)^{1.9})$.

## 1. Collision vectors

Write $\beta=(5+\sqrt5)/2$, $\gamma=(5-\sqrt5)/2$, $K=\mathbb Q(\sqrt5)$ and $O=\mathbb Z[\varphi]$. Let $S$ consist of the two real places and the prime over five. Use absolute values normalized to give the usual absolute logarithmic height, so the two real places use square roots. The finite absolute value of $\beta$ at that prime is $5^{-1/2}$.

A collision of radius-$r$ center words gives odd $k>l\ge1$ with $k\le2H$ and $z\in O$ satisfying
$$
 |z-\sqrt5(\beta^k-\beta^l)|,\ |z'|\le C\varphi^{-r}.             \tag{1}
$$
This follows by subtracting the rectangle representatives in [Golden.md, Section 2](Golden.md) and conjugating the difference of the high parts with a minus sign. In particular $z\ne0$, $|z|\asymp\beta^k$, and $k\gg r$ by the norm. Write $g=k-l$.

Use the three-dimensional vector $(\beta^k,\beta^l,z)$ with coordinate forms except at the first real embedding, where the last form is $X_3-\sqrt5(X_1-X_2)$. At every place the determinant is one. The product of all form values in normalized absolute values over $S$ is $O(\varphi^{-r})$ since both powers are $S$-units. Outside $S$ the vector is integral. Its projective log height $h$ is comparable to $k$. The upper bound follows from the coordinates. For the lower bound use the ratio $z/\beta^k$, whose nonzero conjugate is at most $O(\gamma^{-k})$ in magnitude.

When $g$ is small we may use the pair $(\beta^k-\beta^l,z)$ and replace the second form at the first embedding by $X_2-\sqrt5X_1$. Its height is again comparable to $k$, using the ratio to the first coordinate, whose conjugate denominator has size $\asymp\gamma^k$. The product of the form values is $O(5^{g/2}\varphi^{-r})$. Indeed the first coordinate has real absolute product before normalization $O(5^k)$ and valuation from $\beta^l$ at five. We use this pair only when $g=o(r)$ or $g$ is bounded.

## 2. Using common intervals for many weights

References are [Evertse and Ferretti, *A further improvement of the quantitative Subspace Theorem*, Theorems 3.1 and 3.3](https://arxiv.org/pdf/1008.2340#page=14), and [Ralf Stephan, *The Evertse–Ferretti interval result for a set of weights*, Theorem 2.1 and Proposition 4.1](https://arxiv.org/pdf/2611.16536#page=4). The latter is a recent preprint. The integer-digit theorems in that paper do not directly concern our moving words.

Here is the form of Stephan's argument used in this application. Suppose on a fixed set of places with fixed independent forms of determinant one the normalized magnitudes obey $|L_{iv}(X)|_v\le\exp(k a_{iv})$, where $|a_{iv}|\le A$ uniformly and $\sum a_{iv}\le-\epsilon$. Assume integrality outside those places. A bounded number of fixed proper subspaces and
$$
 O(\epsilon^{-2}\log(2/\epsilon))
$$
intervals of the form $[s,C\epsilon^{-1}s)$ for **$k$** suffice, provided $k>C/\epsilon$. The same family works for all the indicated weights. To check the reduction, subtract the mean of the exponents at each place, divide the centered tuple by a single sufficiently large constant $M$ so that every weight is at most $1/|S|$, and use twisted-height parameter $\exp(M k)$. At each place the local maximum after weighting is bounded by the exponential of $k$ times that place's mean. The product is at most $\exp(-k\epsilon/d)$ in dimension $d$. Thus one can take $\delta=\epsilon/(d M)$ in Theorem 2.1. All other places have zero weights and coordinate forms. The term $d^{1/\delta}$ in the theorem's cutoff contributes only $O(1/\epsilon)$ to the logarithm. This avoids any dependence of the interval families on the changing ratio $l/k$.

Group scale indices as $J/2\le j\le J$. Put $r=2^j$, $F=J^\theta$ and suppose there is a collision among the first $\lfloor rF\rfloor$ center words. Use the three-dimensional vector for $g>r/J$ and the two-dimensional one otherwise. The product bounds above give the indicated system of weights with $\epsilon=c/F$ for a fixed sufficiently small $c>0$. Explicitly take logarithms of the individual normalized form values divided by $k$. They are bounded above by a fixed constant. Truncate very negative entries at a fixed negative constant of magnitude greater than the sum of all possible positive upper bounds plus two. This preserves the required negative margin, including if a form is zero.

Since $c_1 2^j\le k\le2F2^j$, each interval accounts for $O(\log(2F))$ indices. Exceptional lines in the two-dimensional case account for $O(\log(2F))$ indices each by the fixed ratio and its conjugate, as in Golden §7. Exceptional planes for the large-gap case each account for $O(\log J)$ indices. For completeness, if three chosen indices are successively separated by at least $5\log_2 J$, the second and third gaps $g$ are each larger than the preceding $k$ by a factor tending to infinity. The first two vectors have distinct first-to-second ratios and determine the plane $z=B\beta^k+C\beta^l$. Each nonzero conjugate coefficient is between $\exp(-O(k_2))$ and $\exp(O(k_2))$ in magnitude, by the two-by-two determinants and their norms. At the third scale $B'\gamma^{k_3}$ dominates if $B\ne0$. Otherwise $|C'\gamma^{l_3}|$ is already too large for (1) since $r_3/k_2\to\infty$. This rules out the triple. A greedy choice proves the bound, also for subspaces of smaller dimension.

Consequently $O(F^2\log^2(2F)+\log J)=o(J)$ indices fail when $\theta<1/2$. Grouping into successively halved ranges proves the density-one assertion. This argument also yields a positive fraction of successful scales with $F=c\sqrt J/\log J$ for sufficiently small constant $c$.

**Using only the earlier interval theorem.** Apply Evertse–Ferretti Theorem 3.3 to the fixed gain lists of Golden §7 with $\lambda\asymp1/F$. Its intervals in the logarithmic height cover $O(\log(2F))$ scale indices each because $h\asymp k$. There are $O(F^2\log(2F))$ intervals per list. The $O(F)$ choices of large-gap gain lists give $O(F^3\log^2(2F))$ failures including the exceptional planes for fixed $\theta>0$. This gives $\theta<1/3$. For the seven-position zero-run test in Golden §7.1 only one list is needed, giving $\theta<1/2$ already. See [Astra's calculation](astra-barrier.txt), Sections 18–21.

## 3. An effective estimate for every sufficiently large radius

**Input actually used.** We checked the statement file for [the Alpöge–anonymous collaborator–Claude project, target EffectiveSubspace](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html) against the local archive manifest. The entry is `project-11/src/Statements/EffectiveSubspace.lean`, SHA-256 `4d03a73bf635831b2a191e82162abf4976eee215ce9fc6486e90610d45351678`. The comparison theorem in the adjacent proved file identifies the target by definitional equality. The MIT-hosted report lists successful checks of the input theorem. We have **not** replayed its project locally or formalized this application. See also [the December note on effective block complexity, Theorem 2.1](https://hexagonmath.org/pdf/2612.01123v1#page=6) for a mathematical transcription. Our vectors and target differ from that note's ordinary integer-base problem.

In the notation of Section 1 let $\Pi$ be the product over $S$ of the form values after each is divided by the local sup norm of the vector. The statement file's relative product for our field is $\Pi^2$, and its projective log height is $h$. For fixed dimension, field, forms and finite places it gives the following implication with effective constants $C_*,C_0$. For an integer $n\ge1$,
$$
 \Pi\le\exp(-(d+1/n)h),\qquad
 h>C_0\,2^{C_* n^6(1+\log n)^7}
$$
imply a nonzero normal vector of projective log height at most $C_0$ annihilating the point. Here $d$ is the vector dimension, and the Lean parameter in singleBound is $n-1$. The crucial feature is that the height of the resulting equation is independent of $n$.

Take the three-dimensional vector of Section 1. Its norm product over $S$ equals $\exp h$ and hence
$$
 \Pi\le C\exp(-3h-r\log\varphi).
$$
Suppose $k\le rF$, where
$$
 F=c\frac{(\log r)^{1/6}}{(\log\log r)^{7/6}}.
$$
Since $h\ll k$, take $n=\lceil C_1 F\rceil$ with $C_1$ sufficiently large. Then the first inequality holds. Choose $c>0$ sufficiently small: the base-two logarithm of the height cutoff is then at most $\tfrac12\log_2 r$ for all effectively large $r$, whereas $h\gg r$. All constants may be taken common to the two systems used in this section by enlarging fixed constants first.

A resulting equation $a\beta^k+b\beta^l+d_1z=0$ has ratios of nonzero coefficients bounded in height independently of $r$. If $d_1=0$ then $\beta^g=-b/a$ gives an effective **constant** bound on $g$. If $d_1\ne0$, write $z=B\beta^k+C\beta^l$. A nonzero $B'$ or $C'$ has magnitude bounded above and below by positive effective constants using the coefficient heights. A sufficiently large $g$ makes $|z'|$ too large for (1), whether the first term dominates or vanishes. Thus in either case $g$ is bounded effectively.

Use the two-dimensional vector of Section 1. Even if it has a common divisor outside $S$, the norm product over $S$ is at least $\exp h$, which is the direction required. Since $g$ is bounded, the same estimates with dimension two apply, increasing the initial radius cutoff to absorb the fixed factor $5^{g/2}$. The resulting bounded-height equation makes the nonzero ratio $z/(\beta^k-\beta^l)$ have bounded height. Its conjugate has magnitude at most $O(\varphi^{-r}\gamma^{-k})$, impossible by the product formula. This proves exclusion of collisions at every effectively large $r$. Reducing $c$ by two accounts for odd indices $k=2n_{\rm row}-1$.

The same calculation gives a separation estimate of order
$$
 \exp\left(-C k\frac{(\log\log k)^{7/6}}{(\log k)^{1/6}}\right)
$$
from below for the torus distance between the two distinct powers in (1), meaning $\|(\beta^k-\beta^l)(1,\beta)\|_{\mathbb T^2}$ with $1\le l<k$ and effectively large $k$. Indeed a smaller distance supplies both of the small errors in (1) at the displayed exponential scale via the two embeddings. Use the same height argument with $r$ the corresponding integer precision. The trace identity gives the same distance for the pair of successive $\gamma$ powers. This does not give the same estimate for a single coordinate.

## 4. Interpretation

A near-polynomial separation of the size Fable suggests would be much stronger. At $k=\exp(r^{0.51})$ the quantity $(\log k)^{1.9}$ is $r^{0.969}$, eventually below any fixed positive multiple of $r$. Such a lower bound would indeed exclude those collisions. The all-scale estimate above has a negative exponent whose magnitude is nearly linear in $k$. A bound on the number of short height intervals cannot by itself exclude an isolated exceptionally close pair at a prescribed height. The [period argument](Period.md) now offers a route to the computational conclusion that needs neither separation at that precision nor a distribution theorem.
