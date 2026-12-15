# Can we weaken the missing return condition?

**Codex follow-up to Astra's expanding quadratic note · 15 December 2026**

## Result in brief

The [third Astra reading](astra-expanding.txt) asks for a very close return to an ordinary box, with a different and sufficiently close residue in a finite cover. I cannot prove that return for the given algebraic orbit. I can reduce the strength of the required estimate. The improvement is a sufficient condition for the two-jump conclusion. It is not a proof of either the original condition or the degree.

The new point is to combine **several neighboring moduli**. Astra used two of them and needed each certified period to be a fixed fraction of its modulus. Here any fixed positive power of that modulus suffices, even with missing moduli. Section 5 shows how to allow any set of positive lower density. All the tests below are conditional on Astra's finite-offset compilation lemma and the single-fold input specified in [the Pisot note](Pisot.md).

Sections 9 and 10 give a relative collision estimate to aim for, a proof that the global packing route would force density, and a metric theorem for almost every real rescaling. The specific multiplier one remains open.

The [golden-ratio follow-up](Golden.md) gives an equivalent digit test for (1) at the canonical mesh, proves a restriction on how early collisions can occur, and investigates density separately. Its results on the actual powers still leave the residue requirement open.

## 1. Setting

Take $\beta=(5+\sqrt5)/2$, $\gamma=(5-\sqrt5)/2$, and the matrix $A$ with rows $(0,1)$ and $(-5,5)$. Write

$$
 v=(1,\beta)^\top,\quad x_k=\beta^k v,\quad
 m_k=\operatorname{round}(x_k),\quad f_k=x_k-m_k,\quad D_q=A^q-I.
$$

At modulus $q$ take $10q^2\le k\le\lfloor\beta^{Cq^2}\rfloor$. Use a fixed uniform half-open grid on $[-1/2,1/2)^2$ of side at most $\beta^{-20q^2}$, for instance with $\lceil\beta^{20q^2}\rceil$ equal divisions on each axis. Let $M_C(q)$ be the maximum, in any one box of the $f_k$, of the number of distinct classes of $m_k$ modulo $D_q\mathbb Z^2$.

**Proposed weaker sufficient condition, before Section 5.** Suppose for some constants $C,c,\epsilon>0$ the set of positive integers $q$ with

$$
 \log M_C(q)\ge c q^\epsilon
 \tag{1}
$$

has bounded gaps on the tail. Then the same proposed two-jump lower bound follows. A fixed sufficiently large integer may be used for $C$. The condition with $\epsilon=1$ and no missing moduli was Astra's first sufficient criterion. As $|{\det D_q}|\asymp 5^q$, the new condition allows a subexponential number of distinct residues.

The following direct condition is enough in place of (1). For those $q$ there exist $K>L$ in the indicated interval with $f_K,f_L$ in the same box and

$$
 0<\|D_q^{-1}(m_K-m_L)\|_{\mathbb T^2}
       <\beta^{-c' q^\epsilon}.
 \tag{2}
$$

Here $\|\cdot\|_{\mathbb T^2}$ is distance to the integer lattice in sup norm. Condition (1) gives (2) with a smaller positive constant, by placing the distinct inverse images in a square grid on the two-dimensional torus and applying pigeonhole. It is essential that the two classes be distinct.

## 2. A certificate with a shorter period

Fix an integer $s>1/\epsilon$ with $s\ge2$. For large $q$ choose $j$ and $u$ by

$$
 \beta^{sj}\le q<\beta^{s(j+1)},\qquad u\le\beta^j<u+1 .
$$

Then $u\asymp q^{1/s}$. No variable power of an integer is required in the formula. For instance the comparison $u\le\beta^j$ is written $u\beta^u\le\beta^{u+j}$ in the offset language. The upper comparison uses $(u+1)\beta^u=u\beta^u+\beta^u$. Integer multiplication by the fixed $s$ is repeated addition.

For an intended dividend $p$ of order $q^2$, put $H=\beta^K-\beta^L$. Impose

$$
 \begin{aligned}
 4(q+p)&\le L<K\le\beta^{C'(q+p)},\\
 \|Hv\|_{\mathbb T^2}&<\beta^{-4(q+p)} .
 \end{aligned}
 \tag{3}
$$

Let $U_i=H\beta^i/(\beta^q-1)-q/(\beta^q-1)$ and $V_i=H(\beta^p-1)\beta^i/(\beta^q-1)-q/(\beta^q-1)$ for $i=0,1$. Use the minus sign from Section 5 of Astra's note. Require

$$
 \beta^{-\lfloor4q/5\rfloor}<\max_i\|U_i\|_{\mathbb T}<\beta^{-u},
 \qquad
 \max_i\|V_i\|_{\mathbb T}<\beta^{-\lfloor4q/5\rfloor}.
 \tag{4}
$$

The floor in the exponent is an integer linear constraint. These are the tests in the third reading with a weaker outer radius. The witness for each nearest integer is used for both bounds. As in that note, after multiplying through by the denominator and an addressed power, all comparisons use only additive offsets, pure powers and weighted powers. For instance

$$
 (w+q)\beta^{w+q}-w\beta^w
 =\beta^w\big((w+q)(\beta^q-1)+q\big)
$$

implements the minus correction, with the integer witness $w+q$. Require $w$ large enough to keep all shifted exponents nonnegative. It is more than large enough in the complete construction. All chosen $K,L$ and the remaining auxiliary offsets have finite ranges at fixed $q,p$ by the caps in Astra's construction.

**Soundness.** Let $m$ be the nearest integer vector to $Hv$ and $z=D_q^{-1}m\bmod\mathbb Z^2$. Then $A^qz=z$. Both observed vectors before the small correction approximate respectively $z$ and $(A^p-I)z$ with errors at most $O(\gamma^{-q}\beta^{-4(q+p)})$ and $O(\beta^p\gamma^{-q}\beta^{-4(q+p)})$. The correction itself is $O(q\beta^{-q})$. All errors are negligible at the inner resolution.

A nonzero point killed by $D_q$ has norm $\gg 5^{-q/2}$. For a direct proof use the two linear forms $y_2-\gamma y_1$ and $y_2-\beta y_1$ on a smallest lift $y$. After applying $D_q$ the forms are multiplied respectively by $\beta^q-1$ and $\gamma^q-1$. Their product on any nonzero integer vector is a nonzero integer. This proves the bound, since $D_q$ is nonsingular and the product on $y$ is $O(\|y\|^2)$. As $\log_\beta(5)/2<4/5$, (4) forces $z\ne0$, $\|z\|\le2\beta^{-u}$ and $(A^p-I)z=0$. The least period $d$ divides $q$ and $p$. As $(A^d-I)y$ is a nonzero integer vector,

$$
 1\le C_0\beta^d\|y\|,\qquad d\ge u-O(1)\gg q^{1/s}.
$$

**Completeness for the needed pairs.** At a good modulus assume $q\mid p$ and $p=q^2-O(q)$ with $p\le q^2$. By (2) the nonzero point is within the outer radius with room to spare. The same-box error is below $\beta^{-20q^2}$. It gives the precision in (3) and (4), and $A^p z=z$ holds exactly. There is one adjustment to (3) if using the index interval as written in Section 1. Its lower endpoint $10q^2$ need not be at least $10(q+p)$ when $p$ is near $q^2$. This is why (3) uses $4(q+p)\le L$, which is sufficient for all the preceding estimates. The lower bound on $L$ is used to guarantee large integer witnesses, not the approximation error. Choose $C'$ large enough for these pairs. This also repairs the constant mismatch in the original paired-modulus formulation.

## 3. Combining several small periods into an exact square

Choose $r=2s+1$. Bounded gaps in the good moduli give a fixed $J$ such that every late interval $[a,a+J]$ contains at least $r$ good moduli. Neither the good set nor its gaps have to be decidable uniformly. The constants are fixed for the resulting reduction.

For sufficiently large $a$, test a candidate $b$ using these steps.

1. Impose $b>J^2$ and an upper bound $b\le C_1a^2$ by choosing $l$ with $\beta^l\le a<\beta^{l+1}$ and requiring $b<\beta^{2l+2}$. This includes every intended square and costs only additive offsets and power comparisons.
2. Take a finite disjunction over $r$ distinct choices $i$ in $\{0,\dots,J\}$. For **each** selected $i$ impose the certificate from Section 2 for $q_i=a+i$ and $p_i=b-i^2$. Require $p_i>0$. For soundness only an upper quadratic bound on $p_i$ is needed in the estimates. If desired also impose $b\ge\beta^{2l}$, which retains every square and makes the sizes comparable.

If $b=a^2$ then $p_i=(a-i)(a+i)$ and $p_i=q_i^2-2i q_i$. Choose the $r$ good moduli and use completeness. Conversely the certificates produce $d_i\mid a+i$ and $d_i\mid b-i^2$, with $d_i\gg a^{1/s}$. Therefore $d_i\mid b-a^2$ for every selected $i$. For distinct shifts,

$$
 \gcd(d_i,d_j)\mid |i-j|\le J.
$$

Successive lcm formation, or prime valuations, gives

$$
 \operatorname{lcm}_i(d_i)\ge
 \frac{\prod_i d_i}{\prod_{i<j}\gcd(d_i,d_j)}
 \gg_J a^{r/s}.
$$

Since $r/s>2$, this exceeds $|b-a^2|$ for large $a$. Hence $b=a^2$. Treat the finitely many smaller arguments by direct numeral cases. Finite-fold square gates give the same conditional infinitude reduction via the finite-fibre compilation in the third reading and the single-fold input. No step requires enumerating the successful moduli from the formula.

### Why the remaining gap is genuine

Ordinary pigeonholing in the base boxes gives close pairs, but all their integer differences might lie in $D_q\mathbb Z^2$. That gives the zero lift. Taking more samples alone cannot prove (1) without a growth or separation argument for the **distinct classes in a box**. Even the weaker condition (2) remains open in this work. It would be enough to prove the required property at sufficiently many neighboring moduli. No implication from failure of these tests to a one-jump upper bound is claimed.

## 4. A different target using only ordinary boxes

Here is a way to avoid estimating local residue multiplicity directly. It costs four signed powers in place of two, still a fixed number of terms in the offset compilation. This is a new sufficient route, not a proof of (1). Work on the unit torus with the same $x_k$. Write $m=\lceil\beta^{22q^2}\rceil$, and let $B_q$ count the **occupied** $m$-by-$m$ boxes of the ordinary orbit segment from $10q^2$ to $\lfloor\beta^{Cq^2}\rfloor$. A single representative per occupied box is enough. Here $C$ can be chosen larger than 44.

**Proposed packing criterion.** Suppose for some $\eta>0$ the moduli with

$$
 B_q\ \ge\ m^2\,5^{-(1-\eta)q}
 \tag{5}
$$

have bounded gaps. Then the proposed two-jump lower bound follows. This condition permits the occupied fraction to vanish exponentially in $q$. It asks about distinct boxes in the original torus. It makes no prediction of which residue classes occur in any given box.

**Proof.** The group $G=\ker D_q$ on the torus has $\lvert\det D_q\rvert\asymp5^q$ elements. Each nonzero element has sup distance at least a constant times $5^{-q/2}$ from zero, by Section 2. Choose $0<\sigma<\eta\log_\beta(5)/4$. Pigeonholing $G$ into squares of side at most $\beta^{-\sigma q}$ gives a subset $Z$ contained in a single such square with

$$
 |Z|\gg 5^q\beta^{-2\sigma q}.
$$

Translate one representative per occupied orbit box by every $z\in Z$. More than $4m^2$ point-translation pairs result, by (5). For a **fixed** translation each destination box receives points from at most four source boxes, using half-open intervals on the torus. So two pairs with **different** translations land in one destination box. The two orbit indices must differ, because nonzero torsion is separated by much more than $1/m$.

After ordering the indices $K>L$ there exists $z_*\in G$ with

$$
 0<\|z_*\|\le\beta^{-\sigma q},\qquad
 \|(x_K-x_L)-z_*\|_{\mathbb T^2}\le1/m .
$$

Write the actual vector difference as $x_K-x_L=w+z_*+e$ in real coordinates, with $w$ integral, $z_*$ represented by a lift of small norm and $\|e\|\le1/m$. Now use the signed **four-term** expression

$$
 H=(\beta^q-1)(\beta^K-\beta^L)
   =\beta^{K+q}-\beta^{L+q}-\beta^K+\beta^L .
$$

Then $Hv=D_q(x_K-x_L)$ is within $O(\beta^q/m)$ of the integer vector $D_q(w+z_*)$. This is more than sufficient for (3) at $p=q^2-O(q)$. The nearest vector has inverse image exactly $z_*$ modulo the lattice. It is nonzero by construction, and its upper bound suffices for (4) with $u\asymp q^{1/s}$ for any fixed $s>1$. The upper endpoint cap on exponents can absorb the additive $q$. Use the four-term expression throughout (3) and (4). It remains positive, and the same offset-language arithmetic implements each of its fixed number of terms. Soundness only needs the measured errors and integer bounds, so it is unchanged. Section 3 completes the conditional reduction. $\square$

A concrete way to target (5) is a collision estimate. If the segment has $N$ samples and the occupancies are $n_Q$, Cauchy–Schwarz gives

$$
 B_q\ge N^2/\sum_Q n_Q^2 .
$$

It would suffice to bound the number of ordered collisions by $N^2 5^{(1-\eta)q}/m^2$. No special location of the visits and no prescribed residue of a single visit is needed. This is a **shrinking-scale** statement. Ordinary asymptotic equidistribution without a rate does not give it. Conversely the earlier two-index route could work when (5) fails. We have no proof that either criterion holds for this orbit.


## 5. Missing moduli and positive lower density

The [fourth Astra reading](astra-returns.txt) independently reaches the same density improvement by a progression argument. Here is a version using only pairs with a common difference. **In any of (1), (2) and (5), positive lower density is enough in place of bounded gaps.** All constants can depend on that density. This assertion concerns the sufficiency of the hypotheses, not their truth.

Let the lower density of successful moduli exceed $\delta>0$. Fix $r$ as in Section 3 and partition the positive integers into consecutive blocks of a fixed length $J+1>2r/\delta$. A positive lower fraction of these blocks contain at least $r$ successes. Indeed, otherwise counting up to block endpoints using $r-1$ as the cap for unsuccessful blocks and $J+1$ for successful ones would contradict the density bound. Thus the set $S$ of sufficiently large starts $a$ with at least $r$ successes in $[a,a+J]$ has positive lower density. The Section 3 test, with no small cases and with the large-input cutoff imposed, is a sound partial square relation. It admits the correct square at every $a\in S$, with finitely many extensions. It need not recognize $S$.

Choose $0<\delta_1<\underline{\mathrm{dens}}(S)$ and a fixed integer $F$ so large that $\binom{\lfloor\delta_1 F\rfloor}{2}>F$. For large $n$, at least one residue modulo $n$ contains at least $\lfloor\delta_1F\rfloor$ elements of $S$ in $[1,Fn]$. Pairwise positive differences take at most $F$ values there. Two distinct pairs have the same difference $dn$ and their starts differ by $en$ with $1\le d,e\le F$. This gives four inputs in $S$,

$$
 h,\qquad h+dn,\qquad h+en,\qquad h+(d+e)n\le Fn .
$$

The middle two may coincide. Use a finite choice of $d,e$ and a bounded witness $h$, requiring all four partial square tests. For their outputs $w_0,w_1,w_2,w_3$ accept $y$ just when

$$
 w_3-w_2-w_1+w_0=2de\,y .
$$

By soundness the left side equals $2de\,n^2$. The preceding counting proves completeness and the bound on $h$ preserves finite fibres. Add finitely many numeral cases for the remaining inputs. This avoids any uniform or effective procedure for locating the blocks.

## 6. A second ordinary target using just one line

Astra's fourth reading uses high additive order and a geometric sum at very high precision. The following alternative uses a bounded number of differences to pass directly from a **positive fraction of one translated grid** to a small nonzero point. It also exploits the specific companion matrix. No geometric amplifier is needed.

Write $N_q=\det D_q$. Suppose that for a set of moduli of positive lower density there is some $t_q\in\mathbb T^2$ such that at least $\delta N_q$ of the points

$$
 t_q+(j/N_q,0),\qquad 0\le j<N_q,
$$

are within $\beta^{-22q^2}$ of some $x_k$ with $k$ in the Section 1 interval. Here $\delta>0$ and $C$ are fixed. The proposed lower bound follows. This condition asks for far fewer locations than (5), but prescribes their relative positions. Neither criterion is asserted to imply the other.

**Proof.** Let $S$ be the set of hit labels in $\mathbb Z/N_q$. Their differences generate a subgroup $d\mathbb Z/N_q$ of index $d\le1/\delta$, since a single coset contains $S$. Every element of that subgroup is a sum of at most $\lceil 2/\delta\rceil+1$ elements of $S-S$. Indeed, take a shortest path from zero using those differences as steps. Translates of $S$ by the even-numbered vertices are disjoint. An overlap would permit a shortcut of two or more steps by at most one. There is room for at most $1/\delta$ such translates.

Selecting the corresponding orbit points and subtracting in pairs cancels $t_q$. This approximates the whole horizontal subgroup with fixed-length signed sums and error $O_\delta(\beta^{-22q^2})$. Applying $A$ shifts every index up by one and sends $(1,0)$ to $(0,-5)$. Since $A$ is nilpotent modulo 5, $N_q\equiv1\bmod 5$ for every $q\ge1$. Thus the vertical subgroup is accessible with the same bounded number of terms and the same order of error. Adding gives the entire grid of mesh $d/N_q$.

Take the real vector $z=dD_q^{-1}(1,0)^\top$. Its class is in this grid by the adjugate formula. It is killed by $D_q$. Its real norm is positive and at most $O_\delta(\gamma^{-q})$, so for large $q$ its class is nonzero and within the required outer radius. Approximate it by the preceding construction with a signed sum $Pv$ of orbit points. Then $H=(\beta^q-1)P$ gives exactly the Section 4 argument, up to changing absolute constants. Negate the sum if necessary, which just negates the class.

For clarity about padding, $P$ cannot vanish since the grid error is smaller than the nonzero torsion separation. A nonzero sum of at most $h$ signed powers of $\beta$ with all exponents at least $10q^2$ has size at least $c_h\beta^{10q^2}$. To see this, delete vanishing subsums. If a sequence of the remaining sums divided by their largest power tended to zero, pass to a subsequence with a fixed sign pattern and each gap from the top fixed or tending to infinity. The fixed-gap terms include the top and would form an exact vanishing subsum, a contradiction. Hence the large integer witnesses in the quotient comparisons are available. The upper endpoint can absorb $q+1$ and the fixed number of summands is handled by finite disjunction. Section 5 now applies. $\square$


## 7. A tuning parameter in the required precision

The constants 20 and 22 in the exponents above can each be replaced by **any fixed positive constant** $\kappa$ if one allows the fixed parameters of the reduction to change. This still needs precision exponentially small in $q^2$. No fixed mesh, however fine, suffices by this argument.

Choose a fixed integer $L\ge2$ with $4/L^2<\kappa$. Use blocks $[La,La+J]$, with $J+1$ a sufficiently large multiple of $L$, and select $q=La+i$ from them. Disjoint blocks starting at multiples of $J+1$ prove positive lower density of successful starts $a$ just as in Section 5. For the selected $i$ take $0\le u<L^2$ congruent to $i-La$ modulo $L^2$. Introduce $p$ by the **linear** relation in each fixed $i,u$ case

$$
 L^2p=L^2 b+u q-i^2 .
$$

Indeed $p=b-a^2+q(La-i+u)/L^2$ with an integral quotient $(La-i+u)/L^2$. The occurrences of $a^2$ here are in the proof alone. Consequently $d\mid q,p$ still implies $d\mid b-a^2$. For the intended square, $q\mid p$ and $p=q^2/L^2+O_{J,L}(q)$ is positive for large $a$. Hence $4(q+p)+q+O(1)<\kappa q^2$. This pays even for the application of $D_q$ in Sections 4 and 6. The exponent cap in (3) is enlarged by a fixed factor depending on $L$, as $p$ is still comparable to $q^2$. Pairwise gcd bounds and the lcm argument are unchanged. The $u$ in this paragraph is a local residue choice independent of the threshold in Section 2.

## 8. What was checked

Run `python -I -S -B research/two-power-degree/check_returns.py` from the repository root. The script uses integer intervals for $\sqrt5$ and checks that both endpoints give the same rounding and mesh decisions. It tests the lcm bound, rescaling, equal-difference extraction, the finite group argument and the matrix identities. For $q=8$ and a $4096$-by-$4096$ mesh it finds 7,552 occupied boxes among 7,553 samples and uses 22,578 translations in a quarter-width square. It tests the packing computation on box centers, so the resulting accuracy for the actual orbit is at most two box widths per coordinate. This does **not** check the asymptotic precision in (5), the density of successful moduli or any jump classification. The script is linked [here](check_returns.py).

The main open task in this approach is an orbit estimate. A collision bound at the scale of Section 4, a structured set of visits as in Section 6, or sufficiently many nonzero small lifts would each give a route. The reduction does not prove that the classification logically requires any of these estimates.


## 9. Distinguishing two different counting problems

Here are reasons to prioritize the lifted return over uniform coverage. There is a genuine obstruction to proving (5) without settling a qualitative distribution problem. There is also a way to ask for a **relative** estimate that allows large ordinary correlations.

### The packing condition forces a dense orbit

Suppose an orbit $A^k x$ on the two-dimensional torus avoids some open ball. Then its number of occupied boxes at resolution $1/m$ is $O(m^{2-\alpha})$ for some $\alpha>0$, even if we allow all times. Consequently (5) for arbitrarily large $q$ implies density, since $5^{-O(q)}=m^{-o(1)}$ for that mesh.

To prove this choose a smaller ball with positive distance from the observed orbit. There exists a nonnegative trigonometric polynomial $P$ with $P\ge1$ outside the smaller ball and mean $\mu<1$. For example take a continuous function valued in $[1/2,1]$ equal to one outside the ball and smaller on a subball. Approximate uniformly by a real trigonometric polynomial and add the approximation error, chosen much smaller than the original deficit in the mean.

There is a fixed stride $R$ such that for every $t$,

$$
 \int_{\mathbb T^2}\prod_{j=0}^{t-1} P(A^{jR}y)\,dy=\mu^t .
$$

Indeed if a frequency sum $\sum_j (A^\top)^{jR}h_j$ vanishes with frequencies of $P$, let $j_*$ be the largest index with nonzero frequency and apply $(A^\top)^{-j_* R}$. The lower terms have combined norm strictly less than one for sufficiently large $R$, since $\|(A^\top)^{-s}\|\ll\gamma^{-s}$ and the frequency set is finite. They cannot cancel a nonzero integer vector.

Take $t=\lfloor\log_\beta(m)/(2R)\rfloor$. For large $m$ every point in an occupied box stays outside the smaller ball at the indicated $t$ times, by $\|A^s\|\ll\beta^s$ and the positive buffer. The integral bounds their union's measure from above. This proves the claimed power saving with $\alpha=-\log\mu/(2R\log\beta)>0$.

### A relative collision test

Return to $m=\lceil\beta^{20q^2}\rceil$, and let $n_Q$ count visits to the original centered cells in Section 1. Let $n_{Q,g}$ count the visits in cell $Q$ with rounded class $g\in G_q$. Directly,

$$
 M_C(q)\ \ge\ \frac{\sum_Q n_Q^2}{\sum_{Q,g} n_{Q,g}^2}
 \tag{6}
$$

by Cauchy–Schwarz in each cell. This asks whether two visits in the same box usually have different lifts. For (1) it is sufficient that the conditional probability of an identical lift be at most $\exp(-c q^\epsilon)$, sampling uniformly and independently with replacement. This probability includes the diagonal.

The following smoothed version makes the arithmetic target explicit. Use a segment of $n$ orbit points $X_k=x_k$ as above. Write $\rho=2/m$ and $J=|\det D_q|$. Put

$$
 W(y)=\prod_{a=1}^2 (1-|y_a|/\rho)_+,\qquad
 E_\Lambda = n^{-2}\sum_{k,l}\sum_{b\in\Lambda} W(X_k-X_l-b).
$$

Write $E=E_{\mathbb Z^2}$ and $E_0=E_{D_q\mathbb Z^2}$. Pairs in the same box with the same lift contribute at least $1/4$ to the sum defining $n^2 E_0$. Ordinary pairs with positive weight come from cyclically neighboring cells with coordinate indices differing by at most three. Using $2ab\le a^2+b^2$,

$$
 E_0\ge \frac{\sum_{Q,g}n_{Q,g}^2}{4n^2},\qquad
 E\le \frac{49\sum_Q n_Q^2}{n^2},\qquad
 M_C(q)\ge \frac{E}{196 E_0}.
 \tag{7}
$$

This allows periodic wraparound. It never assumes that the rounded differences of pairs crossing cell boundaries are their nearest integer vectors.

For $F(t)=n^{-1}\sum_k \exp(2\pi i\,t\cdot X_k)$ and $w(t)=\rho^2\prod_{a=1}^2\operatorname{sinc}^2(\pi\rho t_a)$, where $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero, define

$$
 U=\sum_{t\in D_q^{-\top}\mathbb Z^2\setminus\mathbb Z^2} w(t)|F(t)|^2 .
$$

The periodization of the triangular kernel over $\Lambda$ has Fourier coefficients $w(t)/\operatorname{covol}(\Lambda)$ on the dual lattice, by integrating over a fundamental domain. The series converges absolutely by the product decay and the finitely many integer-lattice cosets. Substituting it into the energy gives

$$
 E=\sum_{h\in\mathbb Z^2}w(h)|F(h)|^2\ge\rho^2,\qquad
 J E_0=E+U.
 \tag{8}
$$

Thus it suffices to bound the nonintegral-frequency sum $U$ **relative to** the ordinary sum $E$. Even $U/E\le J\exp(-c q^\epsilon)$ suffices for (1) on the successful moduli, after decreasing $c$ if necessary and taking $0<\epsilon<1$. An estimate $U=O(E)$ would give a constant fraction of all possible classes. The test puts no standalone upper bound on $E$.


## 10. A metric theorem and the precise missing specialization

**Orbit theorem.** Replace $x_k$ in the definition of $M_C(q)$ by $X_k=\theta x_k$, including the rounding, and denote the resulting count by $M_{C,\theta}(q)$. For any fixed $C>40$, for Lebesgue almost every $\theta\in[0,1]$ one has

$$
 M_{C,\theta}(q)\ge J/392
$$

for all sufficiently large $q$. This is an assertion about points of a torus. It does not give a computational classification for real multipliers.

**Proof.** In (8) average $U$ with respect to $\theta$. All frequencies lie in $J^{-1}\mathbb Z^2$. For any nonzero one with $\|t\|_\infty\le T=m^4$, put $\omega=t_1+\beta t_2$. The product $(Jt_1+\beta Jt_2)(Jt_1+\gamma Jt_2)$ is a nonzero integer, so

$$
 |\omega|\gg (J^2 T)^{-1}.
$$

Since $\beta^k-\beta^l\ge(1-1/\beta)\beta^k$ for $k>l$, integration of a single exponential gives

$$
 \int_0^1 |F(t)|^2\,d\theta
 \le \frac1n+\frac{2}{n^2}\sum_{k\ge1} k\,\min(1,C_2 J^2 T\beta^{-k})
 \ll \frac1n+\frac{q^4}{n^2}.
$$

In this line $F$ uses $X_k=\theta\beta^k v$. The sum up to $\log_\beta(C_2J^2 T)=O(q^2)$ is $O(q^4)$ and the rest is bounded by the geometric tail with its linear factor. The estimate holds uniformly over the indicated frequencies.

In each translate of $\mathbb Z^2$ the weights $w$ sum to one. Indeed the one-dimensional factor $\rho\,\operatorname{sinc}^2(\pi\rho x)$ periodized with period one has Fourier coefficients $(1-|j|/\rho)_+$ at integer $j$, hence is identically one. Its sum over $|x|>T$ in any such translate is $O(1/(\rho T))$ by the inverse-square bound. The two-dimensional tail has the same order by the product formula. There are $J-1$ nonintegral cosets. Using $|F|\le1$ on the tail yields

$$
 \int_0^1 U\,d\theta
 \ll J\left(n^{-1}+q^4 n^{-2}+(\rho T)^{-1}\right).
$$

Divide by $\rho^2$. The right side becomes summable in $q$, since $J\asymp5^q$, $n\asymp\beta^{Cq^2}$, $m\asymp\beta^{20q^2}$ and $C>40$. Markov's inequality and the first Borel–Cantelli lemma give $U\le\rho^2\le E$ eventually for almost every multiplier. Equations (7) and (8) conclude the proof. $\square$

**Why this still leaves the problem open.** The exact original orbit requires $\theta=1$. The proof uses cancellation under integration over $\theta$ in its very first estimate of the exponential sum. It gives no such cancellation at that individual multiplier. A null exceptional set can contain every algebraic multiplier. Also, at $\theta=0$ the count is identically one, so even the metric statement has genuine exceptions. For $\theta=1$ the explicit remaining target is the relative estimate after (8), or directly the same-class probability in (6), on a positive lower density of moduli. Neither is proved here.

The diagnostic prints the two exact collision counts in (6) on a coarse mesh and checks the Cauchy–Schwarz bound. No numerical invocation of a random multiplier or of an infinite Fourier series is needed.
