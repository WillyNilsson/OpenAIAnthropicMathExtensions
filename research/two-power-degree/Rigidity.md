# Repeated lengths force a primitive discrepancy

**Proposed proof, 16 December 2026.** A standalone arithmetic input to [the period certificate](Period.md). Willy Nilsson directs the project. GPT-6.3 Astra discovered the repeated-length argument for two expanding real embeddings in [reading 9](astra-rigidity.txt). Codex gives a two-sided proof below to include contracting and complex embeddings. [Reading 10](astra-audit.txt) tested the original quadratic proof, including a different one-sided simplification. A further Claude Fable reading identified the missing half-displacement step, now included in Section 3. Its local cell bound has a Lean proof under the stated transport and inverse bounds. The full discrepancy theorem remains a written draft without independent human review. See also the [projected variant for neutral conjugates](Neutral.md).

**Quadratic update.** For the concrete matrix with rows $(0,1)$ and $(-5,5)$, the [shorter Lean proof](Quadratic.md) establishes the necessary supply of full-period displacements independently of the ideal argument below. The stronger prime-ideal condition in (1), the mixed expanding and contracting case and the projected neutral version remain separate.

## 1. Statement

Let $\beta>1$ be a real algebraic integer of degree $d\ge2$ with strictly larger modulus than all its other conjugates. Assume every conjugate has modulus different from one. Let $K=\mathbb Q(\beta)$, let $O$ be its **full** ring of integers, and put
$$
 \chi=\prod_{\sigma:K\to\mathbb C}\max(1,|\sigma(\beta)|)>1 .
$$
Let $A$ be the integral companion matrix acting on the column $v=(1,\beta,\ldots,\beta^{d-1})^\top$ by $Av=\beta v$, with left shift of the first $d-1$ entries. Choose a nonzero integral left $\beta$-eigenvector to define $\lambda:\mathbb Z^d\to O$ satisfying $\lambda(Au)=\beta\lambda(u)$. Scaling a field eigenvector clears denominators. Conjugating this row gives a basis of left eigenvectors, so $\lambda$ is injective and the real linear map $\mathcal L$ to the real subspace of conjugate-symmetric embedding tuples is invertible. No equality $\lambda(\mathbb Z^d)=O$ is needed.

Write $\beta^k v=m_k+f_k$ with $m_k$ integral and $f_k$ in the centered half-open unit cube. Write $a_k=\lambda(m_k)$ and $g_k=\mathcal L f_k$. At the embedding $\sigma$, multiplication by the diagonal map $B$ has factor $\sigma(\beta)$, and $\|g_k\|_\infty\le F$ for a fixed $F$. For positive $q$ let $J_q$ be the product of the full prime-ideal powers in $(\beta^q-1)O$ at primes where the residue order of $\beta$ is exactly $q$.

**Primitive-discrepancy theorem.** Given any fixed $B_1>0$, for each sufficiently large positive integer $x$ put
$$
 R=\lceil \exp(\exp(x^{110}))\rceil .
$$
There are constants $C_*,C^*>0$ independent of $x$ and an integer $Q$, with $x^{10}<Q/2<Q\le C_*\sqrt R$, such that at least $Q/100$ integers $q\in(Q/2,Q]$ have the following property. For some indices $R\le l<k\le C^*R$,
$$
 \|f_k-f_l\|_\infty<\beta^{-B_1 x^2 Q},\qquad a_k-a_l\notin J_q .     \tag{1}
$$
The pair may vary with $q$. All constants below may depend on the algebraic data and $B_1$. This assertion requires neither a digit growth assumption nor an effective Subspace Theorem.

## 2. A large product of ideals

The argument of Section 2 in Period.md applies over $K$. In the norm of $\beta^n-1$, a conjugate of modulus below one contributes a log error $\log|1-\sigma(\beta)^n|$, exponentially small. A conjugate outside contributes $n\log|\sigma(\beta)|$ plus an exponentially small error. Möbius inversion therefore gives $\log N(\Phi_q(\beta)O)=\phi_{\rm E}(q)\log\chi+O(1)$.

For clarity about ramification, at a prime over $p$ not dividing $\beta$, nonprimitive contributions lie along the residue-order chain $d_0p^j$, $j\ge1$. At an odd unramified prime each valuation increment is one. At any of the finitely many remaining primes the valuation of $(1+u)^p-1$ strictly exceeds that of $u$ when the latter is positive. Once $v(u)>v(p)/(p-1)$ the increment equals $v(p)$, by the binomial formula. No conjugate is a root of unity, so the finitely many initial increments are bounded. The sum of log norms lost is $O_K(1+\log q)$, since the nonexceptional primes are over divisors of $q$ and the sum of residue degrees over each rational prime is at most $d$. Thus
$$
 \log N J_q=\phi_{\rm E}(q)\log\chi+O_K(1+\log q).
$$
The ideals $J_q$ have disjoint prime supports. For any subset of $(Q/2,Q]$ missing at most $Q/100$ integers, their product has norm at least $\chi^{Q^2/6}$ for large $Q$. This uses $9/(4\pi^2)-1/100>1/6$.

## 3. Observations on a bad range

Use the common interval $I=[R,C^*R]\cap\mathbb Z$ for all scales, choosing $C^*$ below. Call a range bad when fewer than $Q/100$ moduli satisfy (1). At a bad range put $\mathfrak J=\prod J_q$ over the failing moduli. For an integer $t$ let a $t$-cell be a half-open grid cell in the centered cube with $\lceil\beta^t\rceil$ equal divisions per axis. Write $N(t,H)$ for the number occupied by $f_k$ with $k$ in an index interval $H$.

Choose a fixed integer $C$ so large that if $L=Ct$, then
$$
 |\sigma(\beta)|^{-L}\le\beta^{-2t}\quad (|\sigma(\beta)|>1),
 \qquad
 |\sigma(\beta)|^{L}\le\beta^{-2t}\quad (|\sigma(\beta)|<1).
$$
Choose a much larger constant $K_0$, and set
$$
 Q=Q(t)=\lceil K_0\sqrt t\rceil,\qquad
 n=n(t)=\lceil B_1 x^2 Q\rceil+1 .
$$
Require $K_0^2/6>1000 C+100$. If this range is bad, every occupied $n$-cell $a$ determines **one** class $u_a$ of $a_k$ modulo $\mathfrak J$ throughout $I$. Indeed the diameter in sup norm is strictly below the threshold in (1). We use the word label for this $n$-cell, even if its class coincides with another's.

Write
$$
 c_i(h)=a_{i+h}-\beta^h a_i,\qquad
 \iota(c_i(h))=B^h g_i-g_{i+h},                                  \tag{2}
$$
where $\iota$ is the embedding tuple. At each embedding this has magnitude $O(\max(1,|\sigma(\beta)|)^h)$. For $h\le 200L$, the endpoint labels and $h$ determine $c_i(h)$ exactly. The difference of two choices belongs to $\mathfrak J$ and has absolute norm $O(\chi^h)$, too small to be nonzero.

**Middle position.** For $L\le h\le2L$ consider endpoints $i-h,i+h$. At a fixed $h$ a pair of labels accounts for $O(1)$ possible $t$-cells at $i$. To see the rounding issue, compare two occurrences centered at $i,j$ and put $\Delta g_a=g_{i+a}-g_{j+a}$. Equality of the **full** displacements gives $\Delta g_h=B^{2h}\Delta g_{-h}$. The transported difference $w=B^h\Delta g_{-h}=B^{-h}\Delta g_h$ is $O(\beta^{-2t})$ in each coordinate, using the left endpoint for contracting coordinates and the right one for expanding coordinates. At the middle, however,
$$
 \Delta g_0=w-\iota\big(c_{i-h}(h)-c_{j-h}(h)\big).
$$
The two **half**-displacements may differ. Their difference lies in a fixed finite set since it is an algebraic integer bounded in every embedding by $\|w\|_\infty+2F$. More explicitly, applying $\mathcal L^{-1}$ gives $f_i-f_j=\mathcal L^{-1}w-z$ with $z\in\mathbb Z^d$. For large $t$, each coordinate of $\mathcal L^{-1}w$ has magnitude less than one cell width. Relative to a fixed representative, each coordinate of $z$ is therefore in $\{-1,0,1\}$. With the same correction, two middle points can differ by at most one cell index per coordinate. Recording also the parity of each cell index bounds the number of cells by $6^d$. See the [Lean proof of this estimate](lean/Extensions/Middle.lean) for its explicit hypotheses.

Uniformly for any interval $H$ with padding of $2L$ on both sides inside $I$ this already bounds $N(t,H)$ by a constant times the square of the occupied label count on the padded interval. We need a saving on that square.

## 4. A repeated pair has rational representatives

Call an ordered pair of labels repeated if it occurs at two distinct positive distances $s,t'$ in $[2L,4L]$ anywhere in $I$. At each distance its displacement is unique. For a repeated pair $(a,b)$ take
$$
 \rho_a=\frac{c_{ab}(t')-c_{ab}(s)}{\beta^s-\beta^{t'}},
 \qquad
 \rho_b=\beta^s\rho_a+c_{ab}(s).
$$
The fractions have presentations $P/E$ in $K$ with $P,E\in O$, $E\ne0$, and $P\equiv E u_a$ (or $E u_b$) modulo $\mathfrak J$. For $\omega=\max(1,|\sigma(\beta)|)$ the denominator size is $O(\omega^{4L})$ and numerator size $O(\omega^{8L})$ at that embedding. **We do not invert $E$ in the finite quotient.**

If $a,b$ are assigned by any repeated pairs and occur at positions $i,i+h$, $0\le h\le 140L$, then
$$
 \rho_b=\beta^h\rho_a+c_i(h).                                    \tag{3}
$$
Indeed $P_bE_a-\beta^h P_aE_b-c_i(h)E_aE_b$ lies in $\mathfrak J$ and has norm $O(\chi^{h+12L})$, so vanishes. At $h=0$ this proves independence of the chosen presentation. More generally the same proof at $h=0$ identifies two fractions for the same label if each is obtained by propagating an assigned representative forward by at most $128L$ using (3)'s right side. Each new denominator keeps its bound, each new numerator is $O(\omega^{136L})$, and the cleared difference still has norm below $N\mathfrak J$. Only congruences after clearing denominators are used.

For every repeated pair, the **starting** representative is bounded by an absolute constant in each expanding coordinate. In the first fraction take $s<t'$; the denominator is bounded below by $|\sigma(\beta)|^{t'}(1-|\sigma(\beta)|^{-1})$. The **ending** representative is bounded in each contracting coordinate: use
$$
 \rho_b=\frac{c_{ab}(t')-\beta^{t'-s} c_{ab}(s)}{1-\beta^{t'-s}} .
$$
No real ordering of conjugates is needed. A contracting coordinate of the start or an expanding coordinate of the end need not be bounded.

## 5. Averaging over lengths

Say a position $i$ is rich if for some integer $h\in[L,2L]$ the endpoints $i-h,i+h$ lie in $I$ and form a repeated pair. First count the occupied $t$-cells at positions that are not rich, with all endpoints available. Choose one such representative per occupied $t$-cell. Each one contributes $L+1$ ordered pairs with specified distances. A given pair has only one possible distance among these contributions, and at that distance accounts for only $O(1)$ of our representatives by Section 3. Thus there are $O(V^2/L)$ such $t$-cells, where $V$ counts the available labels.

Partition a consecutive interval of possible middle positions into blocks of $128L$ integers, allowing a shorter last block. Within each block declare exceptional the rich positions that have no rich position at least $4L$ earlier or no rich position at least $4L$ later in that block. At most $8L$ positions per block are exceptional: they are in the first or last $4L$ positions measured from the first and last rich sites.

Every other rich position $i$ has an earlier rich site and a later rich site as described. Take the **right** endpoint $j$ of a witnessing pair for the earlier site and the **left** endpoint $k$ for the later one. Then $i-j,k-i\ge2L$, and $k-j\le128L$. At $j$ the representative is bounded in the contracting coordinates, at $k$ in the expanding ones. For the label $a$ at $i$, assign
$$
 \rho_a=\beta^{i-j}\rho_{\mathrm{label}(j)}+c_j(i-j).
$$
By the cleared comparison in Section 4 it depends only on the label, across all blocks. Equation (3) from $j$ to $k$ gives the same propagation through $i$ by the displacement identity. Consequently
$$
 \iota(\rho_a)+g_i
 =B^{i-j}(\iota(\rho_{\mathrm{label}(j)})+g_j)
 =B^{-(k-i)}(\iota(\rho_{\mathrm{label}(k)})+g_k).
$$
Use the first equality on contracting coordinates and the second on expanding coordinates. The sup norm is $O(\beta^{-2t})$. Thus one label accounts for only $O(1)$ possible middle $t$-cells of this type.

In summary, with an interval of middle positions $H$ and $H^+$ its enlargement by $2L$ on both sides inside $I$, the number of $t$-cells occupied at **nonexceptional** positions in $H$ is
$$
 \ll V+V^2/t,\qquad V=N(n(t),H^+).                              \tag{4}
$$
This uses richness computed on all of $I$, and exceptionality within the fixed block partition of $H$. There is no need to test either condition in the logical language.

## 6. Combining two bad scales

At the upper scale $t$ put $r=n(t)$ and $u=n(r)$. Suppose $t\ge x^{100}$ and both $Q(t)$ and $Q(r)$ are bad. Uniformly as $x$ grows,
$$
 \sqrt t\le r\le x^3\sqrt t,\qquad
 t^{1/4}\le u\le x^{9/2} t^{1/4}\le t^{0.30}.
$$
For an interval $H_0$ of starting center positions, let $H$ be its enlargement by $2Ct$ on both sides and $H^+$ its further enlargement by $2Cr$. All are taken inside $I$. Partition $H$ at the lower scale as in Section 5 with blocks of $128Cr$.

Choose one representative $i$ for every occupied upper $t$-cell in $H_0$. As $h$ runs from $Ct$ to $2Ct$, each endpoint $i-h,i+h$ ranges over an interval of length $Ct+1$. The number of exceptional lower sites in any such interval is at most $(Ct+1)/16+16Cr$. Thus at least half the distances have both endpoints nonexceptional for large $x$, since $r/t=o(1)$. By averaging over $h$ a **single** distance works for at least half the representatives. At this fixed distance the two $r$-cells determine the middle $t$-cell to bounded ambiguity by Section 3 at the upper scale. By (4) at the lower scale each endpoint has $O(V+V^2/r)$ choices with $V=N(u,H^+)$. Therefore
$$
 N(t,H_0)\ \ll\ (V+V^2/r)^2 .                                   \tag{5}
$$
This is where using multiple lengths changes the earlier counting argument. The number of possible lengths multiplies neither the right side of (4) nor that of (5).

## 7. Iteration and the initial lower bound

Choose $C^*=40C+20$, and now fix $K_0$ also large enough that
$$
 (K_0^2/6)\log\chi > (C^*+1)\log\beta .
$$
No constant chosen before $K_0$ depends on $K_0$. Take $t_0=R$ and $H_0$ from $(10C+3)R$ to $(10C+4)R$. Iterate $t_{i+1}=n(n(t_i))$ while $t_i\ge x^{100}$, enlarging the interval to the $H^+$ of Section 6 each time. The total padding on each side is at most $8CR$ for large $x$, since $t_{i+1}\le t_i^{0.30}$ and $n(t_i)\le t_i$. The common interval $I$ suffices. All modulus half-ranges used have lower endpoint greater than $x^{10}$ and upper endpoint at most $(K_0+1)\sqrt R$.

Suppose all these ranges are bad. Already the first range forces distinct $R$-cells on $H_0$. Indeed $n(R)\ll x^2\sqrt R=o(R)$. Any two indices in the same $R$-cell would have $a_i-a_j\in\mathfrak J$ by (1). But $a_i-a_j$ is nonzero by injectivity and the first coordinate of the rounded vectors. Its absolute norm is $O(\beta^{C^*R})$ because $\mathcal L v$ vanishes at all embeddings except the dominant one and the other coordinates come only from bounded rounding errors. Our choice of $K_0$ rules this out. This elementary argument works even when all other conjugates contract and the orbit approaches zero.

Let $w_i=\log N(t_i,H_i)$ and $\lambda_i=\log t_i-8\log x$. If the stopping index is $j$, the last radius satisfies $x^{25}\le t_j<x^{100}$, and $\lambda_{i+1}\le\lambda_i/4$. From (5) with $r\ge\sqrt{t_i}$ we get
$$
 w_i\le \max(2w_{i+1},4w_{i+1}-\log t_i)+O(1).
$$
Set $y_i=w_i/\lambda_i$. Then $y_0\ge0.9$ and for sufficiently large $x$, uniformly over the iteration,
$$
 y_i\le\max(y_{i+1}/2,\ y_{i+1}-1)+1/10.
$$
Hence $y_{i+1}\ge y_i+1/2$. Yet the elementary grid bound gives $y_j=O_d(x^{100})$. Since $t_{i+1}\ge t_i^{1/4}$, we have
$$
 j\ge \frac{\log\log R-\log(100\log x)}{\log 4}\gg x^{110}.
$$
This is a contradiction. At least one successful range exists, proving (1).

The very long but bounded interval is important. A positive entropy statement, a density theorem, and a count of all possible words at one fixed horizon would be different results. The present proof uses only a single close pair per successful modulus, with no uniform effective estimate of the last exceptional height from Diophantine approximation.

## 8. Lean handoff

The [incidence proofs](lean/Extensions/Incidence.lean) isolate three finite or numerical steps. In Section 5, use one representative per occupied non-rich cell. With $I$ the representatives, $H$ the distances, $A$ the endpoint labels and $D$ the fixed-pair fibre bound, `Extensions.Incidence.nonrich` gives $|I||H|\le |A|^2D$. In Section 6 give each representative and distance weight one exactly when both endpoints are nonexceptional and zero otherwise. The result `Extensions.Incidence.two_scale` uses that at least half the distances are usable at every representative, and gives $|I|\le2|A|^2D$. One can pad the endpoint alphabet with a dummy label for unused incidences. In Section 7, `Extensions.Incidence.obstruction` proves the iteration bound $9/10+j/2$ from the supplied start and normalized recurrence.

The [representative proof](lean/Extensions/Representatives.lean) now checks the cleared comparisons, the two presentations from a repeated pair, and propagation (3), including comparison of fractions obtained in different blocks. It also checks the estimate at the middle of a rich configuration at each individual embedding with the contraction alternative and endpoint bound supplied. This works with unequal distances on the two sides. There is no assumption that a denominator has an inverse modulo the bad ideal.

For the comparison with the constants in the text, take $B_\sigma=K\max(1,|\sigma(\beta)|)^{200L}$ with $K$ fixed large enough for each multiplier and displacement used here. Lean uses the looser bounds $2B_\sigma$ for a denominator, $4B_\sigma^2$ for a numerator, $6B_\sigma^3$ after one propagation, and $24B_\sigma^4$ for a cleared difference. Their last product is at most a fixed constant times $\chi^{800L}$. This fits below the ideal lower bound by the choice of $K_0$. The checked input called `Window.lower` is the strict product inequality for every nonzero member of the ideal. Its proof from the ideal norm, and the number-field construction of the actual moves and endpoint estimates, remain mathematical inputs.

For the general proof here, still needed are the primitive-ideal product estimate and label construction, the exceptional-site count, initial and final scale estimates, and instantiation of the finite lemmas with those data. Neither the full discrepancy theorem nor its neutral-coordinate variant has been checked end to end.
