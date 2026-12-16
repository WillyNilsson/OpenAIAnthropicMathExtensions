# Moving blocks in the golden-ratio digits of powers of five

**Research note for scrutiny, 15 December 2026.** Willy Nilsson directs the project. Claude Fable suggested the quadratic coordinate and the change to golden-ratio digits. Codex derived the coding, the finite residue comparison and the proposed block and area theorems below. The fifth Astra reading covers the initial Sections 1–5. Section 6 separates Astra's additional seven-position result from the examples that followed. Section 7 has not had a second reading. The area proof adapts an existing argument for ordinary integer bases, credited in Section 4. No independent certification, claim of priority or proof of density is intended.

[Bounded-offset follow-up](Offsets.md). Every admissible word occurs infinitely often within a computable, word-dependent distance of the center. The follow-up treats prescribed residues, a quantitative bound, and the difference between disagreement and entropy. Exact-center density remains open.

[Quantitative update](Growth.md). Later results give stronger estimates on dyadic scales and an effective bound on every sufficiently large radius. The separate [period argument](Period.md) addresses the degree problem without requiring density.

## 1. Two different questions about one digit array

Put $\varphi=(1+\sqrt5)/2$, $\beta=(5+\sqrt5)/2$, $\gamma=(5-\sqrt5)/2$ and $a=\log_\varphi5=3.344\ldots$. Let $d(n,p)$ be the digit multiplying $\varphi^p$ in the greedy expansion of $5^n$, with digits in $\{0,1\}$ and no adjacent ones. Positions are signed, increasing toward the more significant end. Use zeros beyond the expansion. We use only the separated-digit rule and geometric convergence. See [F. M. Dekking, The structure of base phi expansions](https://arxiv.org/abs/2305.08349) for background on natural numbers in this base.

* **Open density problem.** Is the pair of successive powers $(\gamma^k,\gamma^{k+1})$ dense modulo one in the two-dimensional torus? This is equivalent to seeing every admissible finite word of odd length centered at $p=2n-1$ somewhere in the array. Even density of the single coordinate is left open here. Pair density entails single-coordinate density. We do not assert the converse.
* **Open local multiplicity problem.** [Condition (1) of Returns.md](Returns.md) at the specified mesh has an equivalent digit test, up to a polynomial factor in the count. One repeated word suffices if it has enough different remainders from the more significant digits. No coverage of every word is assumed.
* **Proposed unconditional results.** Two different positions in the interior, even in different powers, cannot agree on a block of length proportional to the row bound, once that bound is large. Across a fixed positive-width band about the moving center there are at least $c_\epsilon M^{2-\epsilon}$ ones for every $\epsilon>0$. The same order of lower bound holds for disagreements with a translated array, uniformly over translations that keep both bands in the interior. All are statements about the actual powers of five. These arguments invoke the classical Subspace Theorem and do not assume any project classification result.
* **On the exact line.** The number of ones within three places of the center through row $X$ is at least of order $(\log X)^{1+\theta}$ for any fixed $0<\theta<1/3$. A quantitative bound on distinct center words also follows. See Sections 6–7.

A band here has width proportional to $M$ over order $M$ rows. Bounds on such a band leave open what happens at one designated position per row.

## 2. Checking the change of coordinates

Let $O=\mathbb Z[\varphi]=\mathbb Z[\beta]$ and write $u'$ for conjugation. We have $\beta=2+\varphi=\sqrt5\,\varphi$, $\gamma=3-\varphi=\sqrt5/\varphi$, $\beta\gamma=5$ and $\varphi'=-1/\varphi$. Thus $\operatorname{Tr}(\beta^k)=5^{k/2}(\varphi^k+\varphi^{-k})$ even for odd $k$.

Use the linear isomorphism

$$
 \mathcal L(x,y)=(y-\beta x,\ y-\gamma x).
$$

It takes $\mathbb Z^2$ onto the lattice $\mathcal D=\{(u,u'):u\in O\}$ of covolume $\sqrt5$. For the matrix $A$ in [Returns.md](Returns.md), $\mathcal L A=\operatorname{diag}(\gamma,\beta)\mathcal L$. With $v=(1,\beta)^\top$ and $m=(m_1,m_2)^\top\in\mathbb Z^2$, put $\mu=m_2-\beta m_1$. Then

$$
 \mathcal L(Hv-m)=(-\mu,\sqrt5 H-\mu').
$$

Distances in these two coordinate systems compare up to fixed constants. For $H=\beta^K-\beta^L$, put $S=\sqrt5(\gamma^K-\gamma^L)$, so $S'=-\sqrt5 H$. The correct element near $-S$ is $\psi=-S-\mu$. We need $|\psi+S|,|\psi'|$ small. The residue to retain is **$-S-\psi$**, modulo $(\gamma^q-1)O$. A distance bound for the lift also uses the second embedding. More precisely the lift has coordinates

$$
 (\mu/(\gamma^q-1),\ \mu'/(\beta^q-1))\pmod{\mathcal D}.
$$

This proves the proposed algebraic translation with the norm constants, the class correction and, for the literal same-box version of (2), a separate requirement that both points fall in the given box. Nearness alone need not put points on the same side of a grid boundary.

### Exact positions of the digits

Write $S_k=\sqrt5\gamma^k$. Modulo $\mathcal D$ the point $\mathcal L(\beta^k v)=(0,-S_k')$ equals $(S_k,0)$. At **odd** times,

$$
 S_{2n-1}=5^n\varphi^{-(2n-1)} .
$$

At even times $S_{2n}=\sqrt5\,5^n\varphi^{-2n}$ instead. Use odd times to avoid this factor. For any positive $T$ write $T=P+R$ with $P$ the part in powers $\varphi^j$ for $j\ge0$. The point $(T,0)$ is represented by $(R,-P')$. In particular, at odd times the digit at index zero is $d(n,2n-1)$. The positions are counted from the units digit of $5^n$, not from its leading digit.

For completeness here is the coding argument. It is related to classical arithmetic codings such as [Sidorov's Pisot toral automorphism construction](https://www.esi.ac.at/preprints/esi1054.pdf). Here the unit codes positions, while multiplication by five advances rows. For a fixed digit at zero the possible closed ranges of $(R,-P')$, allowing limits of digit strings on either side, are

$$
 \begin{array}{ll}
 0: &[0,1]\times[-1/\varphi,1],\\
 1: &[0,1/\varphi]\times[-\varphi,-1/\varphi].
 \end{array}
$$

To see the subdivision explicitly, write $t=1/\varphi$. The possible sums starting at place 1 with base factor $z=t$ or $z=-t$ satisfy $I=zI\cup(z+z^2I)$ by splitting on initial 0 or 10. For $t$ this gives $[0,1]$, for $-t$ it gives $[-1,t]$, with the pieces touching only at endpoints. The identities follow by substitution and iteration of contractions. A preceding one forces the initial zero. Take the negative of the second sum and subtract the digit at zero. This yields the rectangles above. Fixing positions $[-r,r]$ cuts them into rectangles of side lengths comparable to $\varphi^{-r}$ in both directions. Each admissible word has a rectangle with nonempty interior. The interiors are disjoint.

The two original rectangles have total area $\sqrt5$. Interior overlap modulo $\mathcal D$ would require a nonzero $u\in O$ with $|u|<1$, $|u'|<\varphi^2$. Writing $u=b+c\varphi$ forces $|c|\le1$ and the only candidates are $\pm1/\varphi$ (the alternate candidates reach the boundary). Translation by $(1/\varphi,-\varphi)$ cannot give interior overlap, since the destination then has first coordinate greater than $1/\varphi$ and second coordinate below $-1/\varphi$. The negative translation is equivalent. Compactness and equality of area now give a fundamental region up to boundaries. A point on a boundary can have several codings, but an open rectangle interior forces its word.

The full forward orbit is dense if and only if its odd part is dense. Indeed the closures of the two parity classes are forward invariant under $A^2$. If their union is the torus, one has interior, and any open ball covers the torus under a sufficiently high power of $A^2$ since $\|A^{-j}\|\to0$. Applying $A$ once transfers density to the other parity. Also $(\gamma^k,\gamma^{k+1})\equiv-(\beta^k,\beta^{k+1})$ by the integral traces. The shrinking rectangles now prove the density equivalence in Section 1. It is a statement about pairs, stronger in its requirements than prescribing only one fractional coordinate.

### Which remainders must differ?

Take exactly $m=\lceil\beta^{20q^2}\rceil$ divisions per axis in Returns.md and $r=\lceil\log_\varphi m\rceil$. Use its full interval $I_q(C)$ of indices. For odd $k=2n-1$ let $P_k$ be the nonnegative-power part of $S_k$ in base $\varphi$. Define $B_C(q)$ to be the maximum, over a word at $[-r,r]$ and a residue of $k$ modulo $2q$, of the number of distinct

$$
 P_k\bmod(\gamma^q-1)O
$$

in that class with that word and $k\in I_q(C)$. These are residues of the high digits after the shift. Then, with absolute implied constants,

$$
 B_C(q)\ll M_C(q),\qquad M_C(q)\ll 1+q B_C(q).
$$

Indeed the lattice element subtracted from $(0,-S_k')$ to obtain the digit rectangle representative is $P_k-S_k$ in the first embedding. Switching to nearest integers in the original coordinates changes this by one of a bounded set of lattice elements, because both representative regions are bounded. On a fixed residue of $k$ modulo $2q$, $S_k$ is constant modulo the ideal. Each rectangle meets only boundedly many original boxes and conversely, using the uniformly comparable side lengths, the fixed linear map, disjoint interiors and boundedly many translates. This proves both inequalities restricted to odd indices after splitting by the at most $q$ odd residue classes. For an even index advance by one. The final index may be lost. One source box maps into boundedly many boxes, and the new rounded vector is $A m_k$ plus a bounded integer correction. The induced action of $A$ is invertible modulo $A^q-I$. Hence the remaining even count is controlled by the odd count as asserted.

This proves equivalence for a lower bound $\log M_C(q)\ge c q^\epsilon$ with a possible reduction of $c>0$ on a tail. For the individual small-lift test (2) one must still track the actual representative changes and the lift distance. A word alone does not certify it.

## 3. A barrier for early returns and long matches

Here is the arithmetic input used twice below. All limits are as the integer parameter $M$ tends to infinity. Write $K=\mathbb Q(\sqrt5)$ and use the places $S$ consisting of both real embeddings and the prime over 5. Absolute values are normalized as in [Evertse and Ferretti, equation (1.1)](https://arxiv.org/pdf/1008.2340#page=2). In particular a real place contributes the square root of the usual absolute value. For $d$ independent forms per place it suffices that the product of their absolute values, each divided by the local vector sup norm, is at most $H(X)^{-d-\delta}$ for some fixed $\delta>0$. Then the vectors lie in finitely many proper linear subspaces.

**Lemma.** Take a bounded number of $S$-units $T_i\in K$, each of logarithmic height $O(M)$, with $|T_i|,|T_i'|\ge1$. Let $T$ be a fixed $K$-linear combination of them. For any fixed $\eta>0$ the inequalities

$$
 |T-z|,\ |z'|\le e^{-\eta M},\qquad z\in O
 \tag{9}
$$

imply $T=z=0$ once $M$ is sufficiently large, uniformly at fixed height bound and coefficients.

**Proof.** Suppose there is an infinite countersequence. Select a smallest-dimensional $K$-linear subspace containing infinitely many vectors $(T_i)_i$ of the sequence, restrict to it and take independent coordinate projections $u_1,\ldots,u_d$ as coordinates on the subspace. Thus no fixed proper linear subspace contains infinitely many of the resulting $u$. In particular $T$ is a fixed linear form in $u$.

At either real embedding a nonzero fixed linear form in $u$ cannot be exponentially small infinitely often. Otherwise replace one coordinate form by that form, retaining independence, at that place alone. Use coordinate forms elsewhere. Their unnormalized-by-vector product over $S$ is exponentially small by the product formula for units and the lower bound one on the replaced coordinate. The projective height is at most $\exp(O(M))$, and the sup norms outside $S$ are one. Thus (1.1) applies with some fixed positive exponent, contradicting minimality. At the conjugate place the coefficients are evaluated under that embedding. When $d=1$ the assertion follows immediately from the lower bound on the sole coordinate.

Apply the same theorem to $(u,z)$, replacing the last coordinate at the first real place by $z-T$, keeping it as $z$ at all other places. The product is at most $e^{-\eta M}$ by (9), the product formula on each unit and integrality at the finite places. The height bound still holds by (9) at both embeddings and integrality. The sup norm outside $S$ is again one. A fixed dependence on an infinite subsequence must therefore express $z$ as a linear form in $u$. Smallness of $|z'|$ forces that form to vanish, then smallness of $|T|$ forces the same conclusion for $T$. This contradicts the countersequence. $\square$

**Consequence for the return search.** For any fixed number of signed powers and any fixed $D,\eta>0$, set $H=\sum_i e_i\beta^{k_i}$ with $0\le k_i\le DM$ and $e_i\in\{-1,1\}$. If $\|Hv\|_{\mathbb T^2}\le e^{-\eta M}$ for large $M$, then $H=0$. Apply (9) with $T=\sqrt5 H$, $z=m_2-\gamma m_1$ for the nearby integer vector. Both conjugates of $\beta$ expand. Fixed norm constants can be absorbed by decreasing $\eta$.

In particular, at the mesh of (1) any distinct-index collision must have $\max(K,L)/q^2\to\infty$ along successful moduli tending to infinity. Use $M=q^2$ and let $D$ be arbitrary. This also applies to the bounded signed sums in Sections 4 and 6 of Returns.md after the indicated multiplications, provided their tested precision is exponential in $q^2$ and the sum is nonzero. It leaves the much larger permitted search interval intact. Exact vector equality with an integer vector would already force $H=0$ because $\beta$ is irrational. A blanket noncancellation statement for signed powers is false, for instance $\gamma^2-5\gamma+5=0$ with repeated summands. The lemma excludes very close **nonzero** returns at the stated scales.

**Consequence for digits.** Call a site $(n,p)$ interior here if $0\le n\le D M$ and $|p|\le an$. For any fixed $\delta>0$, for all sufficiently large $M$ no two distinct such sites have identical words of radius $\lceil\delta M\rceil$. Indeed $T_i=5^{n_i}\varphi^{-p_i}$ have both embedding magnitudes at least one, are $S$-units and have logarithmic height $O_D(M)$. Matching the indicated words gives (9) for $T=T_1-T_2$, $z=P_1-P_2$ by the two geometric tails in Section 2. Equality $T_1=T_2$ forces equality of the indices by taking absolute norms and then cancelling. Thus even the words on the single line $p=2n-1$, $n\ge1$, have more than linearly many distinct blocks as a function of radius. For any fixed positive integer $D$, the first $\lfloor Dr\rfloor$ centers have different radius-$r$ words for all sufficiently large $r$. This falls far short of requiring every admissible word.

## 4. A nearly quadratic count in a moving band

**Sources and scope.** The starting analogy was [Jessica Liu's aiXiv paper on binary changes in powers of three](https://aixiv.online/pdf/2612.03224), which credits Claude agents. The line estimate and moment method below are adapted directly from [A near-quadratic bound for binary digit changes](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/) in the [Cinna Davis and OpenAI Codex project](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/). The latter is a working proof for integer bases. We give the argument in full for this real quadratic field. The changes are to use the two real places and one denominator place, to allow a varying difference of two shifted powers, and to localize to an interior square using Section 3. No correctness or Lean status is imported from either source.

**Proposed theorem.** Fix $0<\lambda<1$, $D\ge2$ and $\epsilon>0$. Consider any axis-parallel square of side $\lambda M$ in the continuous $(n,p)$ plane. Suppose throughout the square

$$
 \lambda M\le n\le DM,\qquad an-|p|\ge\lambda M .
$$

Then its integer sites include $\gg_{\lambda,D,\epsilon} M^{2-\epsilon}$ ones. Further, for any nonzero integer translation $(l,t)$ for which the translated square satisfies the same bounds, the number of original sites with

$$
 d(n,p)\ne d(n+l,p+t)
$$

has the same lower bound, uniformly in the translation. Constants may be ineffective. As an example the result applies inside every fixed band $|p-(2n-1)|\le \delta M$ with $\delta>0$ over $M\le n\le2M$, by using a smaller square. Translation by one position compares adjacent digits. A single position per row is outside the theorem.

### 4.1. A disjoint family of triangles

Write $b=1$ for the count of ones, or $b=1-5^l\varphi^{-t}$ for disagreements. In the latter case $b\ne0$ by the norm argument. At a site, $b5^n\varphi^{-p}$ is the shifted value or the difference of the two shifted values. Set

$$
 x=p-an,\qquad y=2an,\qquad c=1/16 .
$$

The image of the square contains an axis-parallel square $Q$ of side $H\asymp_\lambda M$ with distance $\gg_\lambda M$ from the boundary of the image, since the linear map is fixed and invertible. Use one such square. Coordinates in $Q$ are $O_D(M)$.

For $\xi\in O[1/5]$, let $v_\xi\ge0$ be least integral with $5^{v_\xi}\xi\in O$. Define

$$
 A_\xi=\log_\varphi(|b-\xi|/c),\qquad
 B_\xi=2a v_\xi,\qquad
 C_\xi=\log_\varphi(|\xi'|/c).
$$

Consider the region $x\ge A_\xi,\ y\ge B_\xi,\ x+y\le-C_\xi$, using $-\infty$ at zero. For finite parameters it is a right triangle of side $r=-A_\xi-B_\xi-C_\xi$ when $r>0$. Only finitely many meet $Q$. Denominators are bounded there and both real coordinates of the numerator are bounded for fixed data. The regions are disjoint. At a common point, two different labels would have

$$
 5^{-2\max(v_\xi,v_\zeta)} \le |(\xi-\zeta)(\xi'-\zeta')|
 \le 4c^2\varphi^{-y}\le4c^2\,5^{-2\max(v_\xi,v_\zeta)},
$$

an impossibility. The lower bound is the nonzero integral norm after clearing denominators.

**Uniform smallness.** For large $M$ neither exceptional label $0,b$ can meet $Q$, and the largest side $r_*$ of the triangles meeting $Q$ is $o(M)$ uniformly (take zero if none). Indeed suppose a point of $Q$ lies in a triangle with $r\ge\delta M$ for fixed $\delta>0$ or in an exceptional region. Move a distance $O(\rho M)$ so that all finite inequalities have slack at least $\rho M$, with $\rho>0$ sufficiently small compared with $\delta$ and the margin of $Q$. For a triangle the three nonnegative slacks sum to $r$, so one can fill any deficits from the excess and move each coordinate by at most $3\rho M$. With a missing inequality the same adjustment is possible directly. Round back to the image of an integer site, losing only bounded slack. That site remains inside the original square. Then $n\ge v_\xi$ and $z=5^n\varphi^{-p}\xi$ belongs to $O$, with

$$
 |b5^n\varphi^{-p}-z|,\ |z'|\le c\varphi^{-\rho M+O(1)} .
$$

Section 3 applies to the single unit or the difference of the two units. Neither can vanish. This proves uniform smallness, also for varying translations.

Let $F$ be the area of $Q$ left uncovered. It suffices to bound $F$ below. In fact if all digits in a fixed radius $h$ around a site vanish, or if both words there agree, the geometric tails give $z\in O$ with the two errors at most $C_0\varphi^{-h}$. Put $\xi=5^{-n}\varphi^p z$. Its region contains the image of the cell $[n,n+1)\times[p,p+1)$ for sufficiently large fixed $h$. Indeed at the site $y\ge B_\xi$ and $y$ cannot decrease in this cell, while the other two slacks exceed the bounded coordinate changes. All cells meeting $Q$ have their radius-$h$ neighborhoods in the original square for large $M$. A single mismatch can be charged by at most $2h+1$ cells, each of area $2a$ in the image. Thus $F$ is at most a fixed multiple of the requested count.

### 4.2. A local bound on sections of triangles

Fix $K_0\ge2$. On a vertical line $x=x_0$ consider any group of sections with $R/K_0\le r_i\le R$, length at least $r_i/4$ and total span $W=\max_i(-C_i-x_0)-\min_i B_i\le64R$. For all sufficiently large $R$, independently of $b,x_0,M$, we have

$$
 \sum_i r_i\le W+2R .
 \tag{10}
$$

There are at most $256K_0$ sections. Order them by increasing $B_i$. The gaps between consecutive $B_i$ are at least $R/(4K_0)$. We have

$$
 P=-\min A_i-\min B_i-\min C_i=W+x_0-\min A_i\le W+R .
$$

If (10) fails along a sequence $R\to\infty$, pass to a fixed number $s\ge2$ of labels and fixed indices attaining each minimum. Take the vector $D_*=(\xi_2-\xi_1,\ldots,\xi_s-\xi_1)$. At each of the three places in $S$ take differences from the label minimizing the corresponding parameter, omitting the zero difference. These are invertible systems of linear forms on the vector, fixed on the subsequence.

At the first real place each ordinary difference from the minimizing label is at most $2c\varphi^{A_i}$, at the second at most $2c\varphi^{C_i}$. At the finite place the denominator divides $5^{v_i}$ because the root label minimizes $B$. Here 5 ramifies, with a unique place and normalized $|5|_v=1/5$, so the bound is $\varphi^{B_i/2}$. With the real-place square roots the product of all form values is at most

$$
 \varphi^{(P-\sum_i r_i)/2}<\varphi^{-R/2}.
$$

The projective height is at most $\varphi^{(\max A_i+\max B_i+\max C_i)/2}\le\varphi^{W/2}$ by the same bounds on coordinates and integrality outside $S$. For $s=2$ the product formula already forbids this. Otherwise the product of the vector norms over $S$ is at least the height, so (1.1) of Evertse–Ferretti applies, for instance with exponent $1/65$. Along an infinite subsequence there would be a fixed nontrivial relation $\sum e_i \xi_i=0$ over $K$ with $\sum e_i=0$. The last nonzero coefficient has index $j\ge2$. Since $v_j>0$, the minimal denominator gives $|\xi_j|_v>5^{v_j-1}$, whereas every earlier absolute value is at most $5^{v_{j-1}}$. The growing denominator gap excludes cancellation even after multiplication by the fixed coefficients. This proves (10).

### 4.3. Counting over scales inside the square

Write $\mathcal I$ for the triangles contained in $Q$ and $\mathcal B$ for the others meeting it. Ignore zero-area contacts. The boundary triangles contribute area $O(Hr_*)=o(H^2)$, by the boundary strip. For $0<e\le1/100$ put $Z=\sum_{\mathcal I}r^{2-e}$. We also have

$$
 \sum_{\mathcal B} r^{2-e}=O_e(H r_*^{1-e})=o(H^{2-e}).
$$

Indeed the full triangles in a dyadic class $s/2<r\le s$ meeting the boundary fit in a strip of area $O(Hs)$ and have disjoint interiors. Sum the resulting geometric series.

**Small sides.** We need $\sum_{\mathcal I} r\le O(H+F)$. For bases at least one unit above the bottom of $Q$, take the horizontal strip of height one immediately below each base, of width $r$. It is uncovered. Another label there would have denominator exponent at most $v_i$ and, by comparing the two bounds at the same $x$ and heights differing by at most one, the upper bound in the disjointness argument is now at most $4c^2\varphi\,5^{-2v_i}$, still impossible. The same label cannot extend below its base. The strips are disjoint since distinct base levels differ by at least $2a>1$ and bases at a common height are disjoint. Bases less than one unit above the bottom account for at most $H$ in total.

**Main estimate.** Choose $K_0$ with $K_0^{-e}\le1/16$, and $R_0\ge1$ a fixed threshold for (10). For $R\ge R_0$, take vertical lines through $Q$. Remove the sections of all triangles of side $>R$, including those meeting the boundary. All removals and lengths in this step are clipped to $Q$. If the remaining length is $U$ and there were $N$ removed sections, there are at most $N+1$ remaining components on a line. Retain only sections from $\mathcal I$ with $R/K_0\le r\le R$ and length at least $r/4$. In each component, from bottom to top, group consecutive retained intervals greedily with span at most $64R$. Successive group starts within a component are more than $63R$ apart, because each interval has length at most $R$. By (10) the sum of the retained sides is at most $U+2R(U/(63R)+1+N)\le (17/16)U+2R(1+N)$.

Each contributing triangle is retained on a set of lines of width $3r/4$. Integrating, with sums on the right over all triangles meeting $Q$, gives

$$
 \frac34\sum_{\mathcal I:\ R/K_0\le r\le R}r^2
 \le\frac{17}{16}\left(F+\frac12\sum_{r\le R}r^2\right)
       +2RH+2R\sum_{r>R}r.
$$

If $r_*<R_0$ the small-side bound and boundary estimate already suffice. Otherwise integrate over $R_0\le R\le K_0r_*$ against $eR^{-1-e}\,dR$. Each internal $r\ge R_0$ receives at least $45/64$ times $r^{2-e}$ on the left. The loss at smaller $r$ is $O_e(H+F)$ by the small-side estimate. On the right each area term receives at most $(17/32)r^{2-e}$ and the last sum contributes at most $2e/(1-e)$ times the sum of $r^{2-e}$. The term $2RH$ contributes $O_e(H(K_0r_*)^{1-e})=o(H^{2-e})$. Thus

$$
 \left(\frac{45}{64}-\frac{17}{32}-\frac{2e}{1-e}\right) Z
 \le O_e(H+F)+o(H^{2-e}).
$$

The coefficient is positive. Since $H^2\le F+\tfrac12 H^e Z+o(H^2)$, it follows that $F\gg_e H^{2-e}$. Take $e=\min(\epsilon,1/100)$, remembering the fixed geometric parameters in all implicit constants. This concludes the argument. $\square$

## 5. What can and cannot be inferred

The argument gives an exponent arbitrarily close to two, with no fixed positive proportion claimed. The loss is significant. The scale threshold in (10) depends on a dimension growing with $1/\epsilon$. Moreover, deleting all observations on $p=2n-1$ removes only order $M$ cells from the band. Even the disagreement theorem leaves the density question and the class counts on that line unsettled. The immediate target is to control the high-digit remainders for repeated central words in Section 2. A count of ones alone does not distinguish these remainders.

[Finite diagnostics](check_golden.py) use exact arithmetic. They compare two routes to the lift, enumerate bounded windows, and check the disjointness of sampled triangle records. They cannot check the Subspace Theorem's asymptotic threshold or give a certificate of the proposed results.

## 6. Seven positions, and an obstruction at six

[Astra's fifth reading](astra-golden.txt) examined Sections 1–5. It supplies the following seven-position argument as well as a proposed local rigidity lemma and a narrower band estimate. The six-position examples and the quantitative bounds in Section 7 were developed by Codex afterwards.

Let $\alpha=\gamma^2$, $\alpha'=\beta^2$, $t=1/\varphi$, $T_n=5^n\varphi^{-(2n-1)}=P_n+R_n$. Here subscripts denote rows. The seven positions are $2n-4,\ldots,2n+2$. If all seven digits are zero then $0\le R_n\le t^3$ and $-t^4\le P_n'\le t^3$ by the geometric series. At two successive such rows the element $E=P_{n+1}-\alpha P_n=\alpha R_n-R_{n+1}\in O$ satisfies

$$
 -t^3\le E\le\alpha t^3,\qquad
 -t^4-\alpha't^3\le E'\le t^3+\alpha't^4.
$$

These intervals lie inside $[-0.237,0.452]$ and $[-3.237,2.147]$. For $E=b+c\varphi$, the difference of the embeddings forces $|c|\le1$. For $c=1$ the first interval is impossible, for $c=-1$ only $2-\varphi$ is possible and its conjugate is too large. Thus $E=0$. Reading backwards from the last row of a run of $L$ seven-zero rows,

$$
 |R_n|,\ |P_n'|\le C\alpha^{-L}
$$

at the **first** row $n$, since both multipliers exceed one and $\alpha'>\alpha$. By Section 3, runs in $M\le n<2M$ have length $o(M)$. Thus the total number of ones in these seven positions tends to infinity on each such interval. This does not isolate a particular one of the seven positions.

**Why the same argument stops at seven.** In the full torus there are uncountably many forward orbits strictly inside the six-zero rectangle for positions $[-2,3]$ at every time. This is a statement about the coding in Section 2 for arbitrary starting points. Choose any infinite binary stream $(e_j)_{j\ge0}$ with infinitely many ones and spacing at least three. In digit coordinates take

$$
 R_i=t\sum_{j\ge0}e_{i+j}\alpha^{-j-1},
 \qquad V_i=-\varphi\sum_{j\ge0}e_{i+j}(\alpha')^{-j-1}.
$$

The map $\operatorname{diag}(\alpha,\alpha')$ sends this point to the next modulo the lattice since the subtracted vector is $e_i(t,-\varphi)\in\mathcal D$. Moreover

$$
 0<R_i\le \frac{t}{\alpha(1-\alpha^{-3})}<t^2,\qquad
 -t^3<\frac{-\varphi}{\alpha'(1-(\alpha')^{-3})}\le V_i<0 .
$$

This lies strictly inside $(0,t^2)\times(-t^3,t^4)$, the six-zero rectangle. Distinct streams give distinct initial $V_0$ since $\alpha'>2$, and the representatives are interior. Each one in the stream gives an actual nonzero transition. Shifting digit positions by the unit gives the analogous obstruction at other six-position windows. This identifies a sharp limit on what the short transition calculation by itself forces. We have not placed the prescribed algebraic initial point on any of these orbits.

## 7. Quantitative results on the exact moving line

Here are two further consequences using [Evertse–Ferretti, Theorem 3.1, pp. 13–14](https://arxiv.org/pdf/1008.2340#page=13). These arguments concern the original powers. They are separate from the area estimate.

1. For every $0<\theta<1/3$, among the seven positions through row $X$ there are $\gg_\theta(\log X)^{1+\theta}$ ones. More precisely, for a density-one set of integers $j$, the rows $2^j\le n<2^{j+1}$ contain no seven-zero run longer than $2^j/j^\theta$.
2. For every $0<\theta<1/4$, for a density-one set of integers $j$, writing $r=2^j$, the first $\lfloor r j^\theta\rfloor$ words of radius $r$ at $p=2n-1$ are all distinct. Thus the number of different such words at these radii is at least of order $r(\log r)^\theta$. These are dyadic assertions about the scale index $j$, not density-one statements about row numbers.

### 7.1. A two-variable estimate

Use the places of Section 3. In the following calculations $h$ denotes the **logarithm** of projective height and $f=(\log 5)/2$. For a fixed invertible list of forms of determinant one at each place define the gain of a form to be
$\log(\|X\|_v/|L(X)|_v)$, using normalized absolute values. A zero value gives infinite gain. By Theorem 3.1, if the gains are bounded below by $h$ times a fixed list of nonnegative numbers summing to $d+\lambda$, in dimension $d=2$ or $3$, then for $h>C/\lambda$ the solutions lie in $O(\lambda^{-3}\log^2(2/\lambda))$ proper $K$-linear subspaces. Here $0<\lambda\le1$, coefficients are in $K$, the lists of forms below are fixed, and we take the negatives of these gain fractions as the theorem's exponents. The cutoff follows from its (3.9). All applications use vectors over $K$ itself.

Group scale indices as $J/2\le j\le J$ for large $J$. Put $\lambda=c_0 J^{-\theta}$, with a sufficiently small fixed $c_0>0$. First consider a seven-zero run longer than $2^j/j^\theta$ starting at $n$ within the given dyadic interval. Put $k=2n-1$, $T=\sqrt5\gamma^k$, $z=P_n$. Then $|T-z|,|z'|\le \exp(-c_1 k/J^\theta)$ by Section 6. Take the vector $(T,z)$. It is integral with unit first coordinate outside $S$ in the local sense. At the two real places its log sup norms are $b k+O(1)$ and $d_0 k+O(1)$ with $b=(\log\gamma)/2$, $d_0=(\log\beta)/2$ and $b+d_0=f$. Write $v$ for its log sup norm at the finite place. Thus

$$
 h=fk+v+O(1)\le fk+O(1),\qquad h\gg k .
$$

For the lower bound, $z\ne0$ and the conjugate of $z/T$ is nonzero of magnitude at most $O(\beta^{-k})$. The height of the projective pair is the height of this ratio, which by the product formula is at least the inverse square root of that magnitude.

Use forms $(X_1,X_2-X_1)$ at the first embedding, coordinate forms elsewhere. At the real places the second gains are at least $bk+c_2 k/J^\theta$ and $d_0k+c_2 k/J^\theta$. The finite gain on the first coordinate equals $v+f(k+1)=h+O(1)$. Thus the following gain fractions work:
$$
 (0,b/f+\lambda),\qquad(0,d_0/f+\lambda),\qquad(1-\lambda,0).
$$

All unused gains are nonnegative. The theorem covers these vectors by $O(J^{3\theta}\log^2 J)$ lines. A single line accounts for only $O(1)$ different indices $j$. Indeed on the line $z/T$ is fixed. At the earliest index its conjugate has absolute value at least $\exp(-C k)$ by the height bound. At later ones it has magnitude $O(\beta^{-k_{\rm later}})$, bounding $k_{\rm later}/k$. Hence only $o(J)$ indices fail. Applying this bound on successive halved ranges gives density one. On every successful dyadic interval there are $\gg j^\theta$ rows with a one in the seven positions, by splitting at those rows. Summing over $j$ in the last half of the full dyadic intervals below $X$ proves the first assertion.

### 7.2. A collision of words at a dyadic radius

Now fix $0<\theta<1/4$. For each failed scale $j$ choose a single collision in the stated initial segment. By Section 2 there are odd integers $k>l\ge1$ with $k\le2rJ^\theta$, a nonzero $T=\beta^k-\beta^l$, and $z\in O$ with
$$
 |z-\sqrt5 T|,\ |z'|\le C\varphi^{-r}.
$$
Indeed subtract the two representatives and conjugate the difference of their nonnegative-power parts with a minus sign. Put $g=k-l$. We have $k\gg r$ by the norm of the nonzero integer $z$ in the field. Define $b=(\log\beta)/2$, $d_0=(\log\gamma)/2$, interchanged from Section 7.1.

**Small gaps, $g\le r/J$.** Use $(T,z)$ with the real difference form now $X_2-\sqrt5 X_1$. The log archimedean norms are $bk+O(1),d_0k+O(1)$ since $|T'|\gg\gamma^k$. Outside $S$ the vector norms need only be at most one this time. To justify the height expression, the possible total log loss outside $S$ is at most $\log|N_{K/\mathbb Q}(\beta^g-1)|/2=O(g)$, since $\beta$ is a unit there. Writing $v$ for the log sup norm at the finite place gives $fk+v-O(1+g)\le h\le fk+v+O(1)\le fk+O(1)$ and $h\gg k$ by the ratio argument. At the place over 5, $\beta^g-1$ is a unit. The first gain there is $v+fl\ge h-fg-O(1)$. The deficit $fg+O(1)$ is $o(\lambda h)$, whereas the two real gains on the second forms have a surplus $\gg r$ over $bk,d_0k$. The same fractions as above work, choosing $c_0$ sufficiently small. These scales lie on $O(J^{3\theta}\log^2 J)$ lines. Now $r\ll k\le 2rJ^\theta$, so the bounded ratio of the values of $k$ on any one line can span only $O(\log J)$ indices. This gives $O(J^{3\theta}\log^3 J)$ indices in total.

**Large gaps, $g>r/J$.** Use $(\beta^k,\beta^l,z)$ and replace the third form at the first real embedding by $X_3-\sqrt5(X_1-X_2)$. The real log sup norms are $bk+O(1),d_0k+O(1)$. If $v$ is the log sup norm at the finite place put $h_0=fk+v$. Then $h=h_0+O(1)$, $v\ge-fl$ and $h_0\ge fg$. At the real places the second gains are at least $bg,d_0g$ and the third gains at least $bk+c_3 r,d_0k+c_3 r$. At the finite place the first two gains equal $h_0$ and $h_0-fg$. Set $u=\min(1,\lambda\lfloor fg/(\lambda h)\rfloor)$, using the actual height $h$. Use the gain fractions
$$
 (0,bu/f,b/f+2\lambda),\qquad
 (0,d_0u/f,d_0/f+2\lambda),\qquad
 (1-\lambda,\max(0,1-u-2\lambda),0).
$$

Here $u\le fg/h$ and $fg/h\le u+\lambda+O(1/h)$. All the displayed fractions are valid, and their sum is at least $3+\lambda$. Decrease one or more of them by the excess to get equality, by a fixed rule for each $u$. Only $O(1/\lambda)$ lists occur. The theorem therefore gives $O(J^{4\theta}\log^2 J)$ proper subspaces.

Each such subspace accounts for $O(\log J)$ chosen scales. To see it, suppose it contains three scales separated successively by at least $5\log_2 J$ indices. Then $g_2\gg k_1 J^{4-\theta}$ and $g_3\gg k_2 J^{4-\theta}$, with absolute implied constants. The first two vectors are independent because their first two coordinates have different ratios. Thus the subspace is their plane. On it $z=A_0\beta^k+B_0\beta^l$ with the coefficients determined by those two vectors. Each nonzero conjugate coefficient has magnitude between $\exp(-C k_2)$ and $\exp(C k_2)$, by the two-by-two determinant formulas and the integral norm lower bound for each nonzero determinant. They cannot both vanish. At the third scale $|A_0'\gamma^{k_3}+B_0'\gamma^{l_3}|$ cannot be as small as $C\varphi^{-r_3}$. If $A_0'\ne0$ the first term dominates because $g_3/k_2\to\infty$. Otherwise the second has magnitude at least $\exp(-C k_2)$ while $r_3/k_2\to\infty$. This excludes the triple. Greedy selection now gives the claimed $O(\log J)$ bound.

In total $O(J^{4\theta}\log^3 J)=o(J)$ scales in this range can fail. This proves the second assertion.

## 8. Reproducible finite evidence and handoff

Run `python -I -S -B research/two-power-degree/check_golden.py` from the repository root. The full greedy calculation reconstructs $5^n$ as an exact element of $O$ through $n=640$ and checks 10,880 comparisons of the two ways of computing the lift. The tests of triangle disjointness include positive and negative row shifts. In the band $256\le n<512$, $2n-128\le p<2n+128$ there were 18,288 ones among 65,536 positions.

A separate bounded-precision calculation with integer error bounds follows 65,536 odd indices. It finds **all 4,181 admissible words of length 17** by row 58,174. It also visits all 4,096 boxes of a uniform $64\times64$ grid in the original torus by row 32,017. The first 640 words are compared against full expansions. The script starts with a dyadic lower approximation to $\beta$, propagates both coordinates by the integer matrix and reduces modulo one. Since the initial errors start with $e_0=0$ and $|e_1|\le1/Q$, their magnitudes at index $j$ are at most $\beta^j/Q$, with $Q=2^{4\cdot65536+192}$. The final 96-bit truncation and the guarded digit comparisons leave a substantial margin. At a greedy endpoint in the initial rows the script uses the exact digit. These are finite statements only.

**Review priorities.** Check the dependence on the translated coefficient in Section 4, the boundary strips and the height exponents in Section 7. The reviewed first version and the additions are separated in [Astra's working report](astra-golden.txt). The case classification still depends on a much stronger conclusion than these counts provide. In particular no passage from fixed-width coverage to all widths, or from mere word repetition to the necessary residue separation, has been established.
