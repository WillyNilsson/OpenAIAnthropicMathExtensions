# Quadratic certificate from the actual orbit

**16 December 2026.** Willy Nilsson directs this research. Claude Fable flagged the midpoint correction and the need to check the upper bound. GPT-6.3 Astra introduced the period logarithm and the use of repeated lengths. Codex developed the following shorter quadratic proof and implemented it in Lean, using the existing FixedQuery project and the vendored OpenAI family 242 proof. The exact declaration inventory and reproducibility instructions are in [lean](lean/README.md).

## 1. Which statements are proved?

Take $\beta=(5+\sqrt5)/2,\ \gamma=(5-\sqrt5)/2$. The original language is addition, order, numerals and membership in the single range
$$
 \{n(\beta^n+\gamma^n):n\ge0\}=\{0,5,30,150,700,\ldots\}.
$$
The following chain concerns exactly this $\beta$, with no input hypothesis on the distribution of its powers.

| Statement | Lean source |
|---|---|
| A sufficiently accurate set of orbit returns exists at an explicit finite horizon. | [Supply](lean/Extensions/Supply.lean) |
| The exact square test accepts precisely $b=x^2$, even with a prescribed positive precision exponent. | [Exact](lean/Extensions/Exact.lean) |
| Distances of explicitly specified real multiples of $(1,\beta)$ to integer pairs suffice. | [Readout](lean/Extensions/Readout.lean) |
| Fixed-depth search caps and integer comparisons with weighted powers give nonempty finite witness sets exactly on the graph of square. | [Fibres](lean/Extensions/Fibres.lean) |
| One fixed network of these offset tests has infinitely many complete solutions exactly for programs with infinite halting domain. | [Networks](lean/Extensions/Networks.lean) |
| From the original predicate, a fixed additive test recovers synchronized trace rows uniquely. | [Rows](lean/Extensions/Rows.lean) |
| All fixed queries in the original language are computable. Truth and compilation reduce to the infinitude oracle. | [Upper](Upper.md) |

**Where they do not yet meet.** The offset network uses integer variables as exponents and can compare finite expressions in $\beta^w,w\beta^w$. The original language does not expose these offsets. The remaining proof is to encode the whole network using the recovered trace rows, verify both directions and the finite-fibre guarantee, and construct the corresponding uniform sentence codes. The end-to-end lower bound for the original language remains a written proposal. No logical lower bound follows merely by counting the number of registered theorems.

## 2. Bypassing the primitive-ideal estimate

This is a different proof of the **supply needed by the quadratic test**. [Rigidity](Rigidity.md) asks for a stronger prime-ideal discrepancy and treats a larger class of fields. The new proof does not establish that stronger statement. It uses only an orbit length in a two-dimensional lattice quotient.

Let $A$ have rows $(0,1)$ and $(-5,5)$, $v=(1,\beta)$, $D_j=A^j-I$, $z_i=\beta^i v=m_i+f_i$ with $m_i\in\mathbb Z^2$ and $0\le (f_i)_k<1$. Integer parts are floors throughout this version. We have $A v=\beta v$. Write
$$
 d_j=X^j-1,\qquad P(a,n)=\prod_{j=1}^n d_{a+j},\qquad P(n)=P(0,n).
$$
All polynomial actions are by evaluation at $A$. Say a vector $u\in\mathbb Z^2$ is separated at modulus $q$ when
$$
 A^i u\not\equiv A^j u\pmod{D_q\mathbb Z^2}\quad(0\le i<j<q).
$$
On failure, some $d_r u$ lies in $D_q\mathbb Z^2$ with $1\le r\le q/2$. In the quotient, $A^q=I$, so the collision gives both periods $j-i$ and $q-j+i$. Equivalently, clear the two shifts by multiplication by nonnegative powers. Thus $P(K)u$ lies in $D_q\mathbb Z^2$ whenever $K<q\le2K$ and separation fails.

**Common multiple lemma.** If the same vector $Y$ belongs to every $D_q\mathbb Z^2$ for $a<q\le a+n+1$, then $P(n)Y$ belongs to $P(a,n+1)\mathbb Z^2$. The case $n=0$ is immediate. For the next step, apply induction to the two consecutive runs obtained by removing the last or the first factor. Multiply their common vector, respectively, by the omitted last factor and by the omitted first factor times the shift $X^{n+1}$, and subtract. Both terms belong to the whole product lattice. The identity
$$
 d_{a+n+2}-X^{n+1}d_{a+1}=d_{n+1}
$$
gives the new prefix factor. This is [Common.combine](lean/Extensions/Common.lean). It uses neither division in a finite ring nor coprimality.

Fix a set $S\subset(K,2K]$ with $100|S|<2K$. Call $u$ related to zero if it is integral and
$$
 P(K)^2\prod_{j\in S}d_j\,u\ \in P(K,K)\mathbb Z^2.                  \tag{1}
$$
Here and below intervals of moduli contain integers. The relation is closed under subtraction and integer polynomial actions. If $u$ fails separation at every modulus outside $S$ in the band, the common multiple lemma applied to $P(K)\prod_{j\in S}d_j\,u$ gives (1), with one extra harmless prefix factor.

**Size of a nonzero related vector.** For $b=\beta,\gamma$, the projection $c_b(x)=x_2+(b-5)x_1$ intertwines $A$ with multiplication by $b$. Both roots are in $[4/3,4]$ and their difference exceeds two. We have $|c_b(x)|\le5\|x\|_\infty$, and if both projections are smaller than $r$ in magnitude then $\|x\|_\infty<5r$. For $b>1$,
$$
 P(K,K)(b)\ge b^{K^2}P(K)(b),\qquad
 0<P(K)(b)\le b^{K(K+1)/2},\qquad
 0<\prod_{j\in S}d_j(b)\le b^{2K|S|}.
$$
The first follows term by term from $b^{K+j}-1\ge b^K(b^j-1)$. For $K\ge10$ and $3t\le K^2$, $K(K+1)/2+2K|S|+t\le K^2$. Consequently if $5|c_b(u)|<b^t$ for both roots, the lattice vector on the right of (1) before multiplication has both projections below $1/5$. It is zero by integrality. The positive multipliers then force $u=0$. See [Separation](lean/Extensions/Separation.lean).

## 3. Counting returns at two scales

Let $L_t(i)$ be the two dyadic bin indices of $f_i$ with $2^t$ divisions per coordinate. Let the shade of a bin be its two index parities. At equal shade, distance less than $2^{-t}$ implies equal bins. Use all observations in $[a,b]$ and let $V_t$ count distinct $t$-bins occupied at sites $i$ with $a\le i$ and $i+256t\le b$. A bad step $t\to r$ has $t\ge1,\ 2r\le t$ and a band with $K\ge10,\ K^2\ge1800t$ and a set $S$ as above for which
$$
 L_r(i)=L_r(j)\quad\Longrightarrow\quad m_i-m_j\ \text{is related to zero}.
$$
This follows if too few moduli separate any equal-label difference. Importantly the same relation works on the whole interval.

**How we resolve a fine bin.** For clarity the proof in [Pins](lean/Extensions/Pins.lean) uses integer polynomial multipliers instead of dividing by differences of powers. Two occurrences sharing a coarse label have $u=m_i-m_j$ related to zero. Suppose a polynomial $P$ and a related vector $w$ satisfy for both roots $\lambda$
$$
 |P(\lambda)|\le\lambda^{480t},\qquad
 |P(\lambda)c_\lambda(z_i-z_j)-c_\lambda(w)|\,6\cdot2^t
     < |P(\lambda)|.
$$
Then $P(A)u-w$ is related and its projections have magnitudes at most $11\lambda^{480t}$. The size estimate with exponent $600t$ forces equality to zero. The two projections of $f_i-f_j$ are therefore less than $1/(6\cdot 2^t)$ in magnitude, enough to resolve equal shades.

For any $48t\le h\le96t$, equal end labels at $i+h,j+h$ supply this test with $P=X^h$ and $w=m_{i+h}-m_{j+h}$. Indeed each fractional projection is bounded by five and $\lambda^h>1000\cdot 2^t$. Thus one shade and two coarse labels suffice, giving $V_t\le4V_r^2$ by taking $h=48t$.

**A later repeated pair.** Call a site rich if a label pair starting there, at a length at most $96t$, occurs again at a different length at most $96t$, all within $[a,b]$. Suppose $y=i+h$ is rich, with first label equal to that at $j$, and $L_r(y+s)=L_r(j+k)$ where $s\ne k$. Put
$$
 P=(X^k-X^s)X^h,\qquad
 w=m_{j+k}-m_{y+s}-A^k(m_j-m_y).
$$
Then $w$ is related and its projection approximates $P(\lambda)c_\lambda(z_i)$. The error is at most $20\lambda^k$. Use $\lambda^k\le4|\lambda^k-\lambda^s|$ and the same lower bound on $\lambda^h$. This gives the preceding test for a single point with $12$ replacing $6$ and $240t$ replacing $480t$. For two such points, even from different repeated pairs, cross-multiply their expressions and subtract. This gives exactly the desired two-point estimate. No denominator is inverted modulo an ideal.

Call $i$ usable at the current scale if it is not rich or if $i+48t$ is rich. Let $G_t$ count bins at usable sites with the same padding, for the current bad step. For each non-rich bin choose a non-rich representative. Record its shade and both coarse labels for each of the $t$ lengths in $[48t,49t)$. A repeated record forces the lengths equal by non-richness, then forces the fine bin equal by the end-label test. Bins with a rich site $48t$ later require only the starting label and shade by cross-multiplication. Thus
$$
 tG_t\le 4V_r^2+4tV_r .
$$

Suppose now that $t\to r$ and $r\to u$ are both bad. At the finer scale start at $i$ and use one of just two offsets, $48t$ and $48t+48r$. If the second endpoint is rich at the lower scale, the first is usable. Otherwise the second is usable itself. Both lie in the padded lower domain. Record a bit for the offset, the shade, the initial $r$-label and the usable endpoint $r$-label. Hence
$$
 V_t\le 8V_r G_r,\qquad
 rV_t\le128(V_u^4+rV_u^3).                                      \tag{2}
$$
The proof is [Counts.recurrence](lean/Extensions/Counts.lean). It avoids the exceptional-site averaging argument for this orbit.

## 4. A finite contradiction with integer exponents

For any positive integer $M$ put
$$
 w_0=256^4,\quad w_{i+1}=w_i^2,\quad
 t_i=10000M^2 w_i,\quad K_i=10000M w_i,\quad
 J=8t_0,\quad T=t_{2J}.
$$
Take $[a,b]=[T,258T]$. For every step $t_{i+1}\to t_i$, we have $t_i=M K_i$ and $K_i^2=10000t_{i+1}$. If all the steps through $i=2J$ were bad, the grid bound gives $V_{t_0}^4\le w_0^{J+4}$. Formula (2) gives inductively
$$
 V_{t_{2j}}^4\le w_{2j}^{J+4-j}\qquad (0\le j\le J).
$$
Indeed when $V_u^4$ is the larger term, $V_t w\le V_u^4$ since $r\ge256w$. When $rV_u^3$ is larger, $V_t\le256V_u^3$. Raising to the fourth power uses $256^4\le w$ and $3s+1\le4(s-1)$ for $s\ge5$. Here $u=t_{2j}$, $w=w_{2j}$, and $s$ is the current exponent. Thus $V_T\le w_{2J}\le T$.

The final extra bad step would make all $T$-bins at $T,\ldots,2T$ distinct. Equal bins would make the difference of the integer parts related, with both projections small enough for the size estimate at exponent $64T$. The first integer coordinate $\lfloor\beta^i\rfloor$ strictly increases. We obtain $V_T\ge T+1$, a contradiction. This is [Scales.obstruction](lean/Extensions/Scales.lean).

Consequently [Supply.supply](lean/Extensions/Supply.lean) gives $K\ge\max(1000,M)$ with $MK\le T$ and at least $2K/100$ moduli $K<q\le2K$ for each of which
$$
 T\le l<k\le258T,\quad
 \|(\beta^k-\beta^l)v-(m_k-m_l)\|_\infty<2^{-MK},\quad
 m_k-m_l\text{ is separated at }q .
$$
No distribution conjecture, prime-ideal input or missing logarithmic threshold is a premise of this Lean statement.

## 5. The square test and the concrete numerical margins

The orbit condition above is exactly the premise of [Amplify.amplify](lean/Extensions/Amplify.lean). Take $e=22$, $m=24$. A tuple of $e$ digits in $[0,q)$ acts on the separated vector by
$$
 F_{\mathbf i}(A)=\sum_{j=0}^{e-1}(A^q-I)^j A^{i_j}.
$$
Reducing modulo $D_q$ forces agreement of the first digits for congruent words modulo $D_q^e$. Cancel $D_q$ over the real vector space and repeat. Thus all $q^{22}$ words are distinct modulo $D_q^{22}$. Pack the fractional parts of the inverse images in a square grid with $q^{11}-1$ divisions per axis. The difference $U$ of two words gives a nonzero centered lift $z$ with $\|z\|_\infty q^{11}<2$. The corresponding signed scalar is
$$
 H=(F_{\mathbf i}(\beta)-F_{\mathbf j}(\beta))(\beta^k-\beta^l).
$$
The error $\|Hv-U\|_\infty$ is less than $2^{-MK}$ times $2((2(10^q+1))^{22}-1)\le2^{133q}$. For any requested nonnegative exponent multiplier $L$ and square input $x$ use
$$
 C=5354228880,\qquad M=1000+544C^{44}+x^2+2L .
$$
This gives error below $2^{-Lq}$ since $q\le2K$. The same choices give $q>x^2$ and $q^4>544C^{44}$.

Use the three nonautomatic polynomials $P$ of [Period §3](Period.md). In the current notation they are
$$
 d_p^{24},\qquad d_t^{24},\qquad
 \mathcal L(d_p)^2-\mathcal L(d_q)\mathcal L(d_t),
 \qquad \mathcal L(X)=\sum_{j=1}^{23}(-1)^{j+1}(C/j)X^j .
$$
For each require $P(A)U\in D_q^{24}\mathbb Z^2$. The earlier logarithm proof in the constructed quotient shows that $C^{44}(p^2-qt)z$ is integral. With $p,t\le16q^2$ and $\|z\|_\infty q^8<2$ this integer vector has norm less than one. Thus $p^2=qt$. Conversely $p=qx,t=qx^2$ passes all three tests. At three moduli $q=y+i$ with common $y$ and distinct $0\le i<1000$, impose $p=p_0+ix,t=t_0+ib$ for common $p_0,t_0$. Interpolation forces $b=x^2$. The number of available moduli guarantees three in one such block, and $p_0=yx,t_0=yx^2$ give completeness. These products only enter the proof of existence.

This proves [Exact.accept_iff](lean/Extensions/Exact.lean) for every $L,x,b$, with no supply hypothesis. Its bounded variant also records the horizon. This is a result about an exact lattice predicate. The next steps remove the lattice congruences from the test.

## 6. Replacing congruences with integer comparisons

Here $S=p+q+t$, $q\ge1000$ and $\epsilon=\beta^{-100q}$. There is one fixed integer $B$ such that $\|P(A)E\|_\infty\le\beta^{BS}\|E\|_\infty$ for all three polynomials, uniformly in the parameters. This follows by composition and the fixed degrees of the polynomials, as proved in [Growth](lean/Extensions/Growth.lean). On each eigenprojection $A^q-I$ expands by a factor at least $2000-1$ already for $q\ge48$. The projection estimates give $\|D_q E\|_\infty\ge\|E\|_\infty$. Also $\|D_q^n E\|_\infty\le\beta^{80q}\|E\|_\infty$ for $n\le24$.

First require $\|Hv-U\|_\infty\beta^{BS}<\epsilon$ for an integer pair $U$. For $n=22,24$ subtract from each measured coordinate the correction
$$
 \delta_n=\frac{160nq}{\beta^{160q}-1}<\epsilon.
$$
Write $\mathbf1=(1,1)$ and $Z_{P,n}=P(\beta)Hv/(\beta^q-1)^n$. The real tests are as follows.

* At each $P$, require $\|Z_{P,24}-w-\delta_{24}\mathbf1\|_\infty<3\epsilon$ for an integer pair $w$.
* Choose $\ell$ with $q\le\beta^\ell\le4q$, and bound $p,t$ by $\beta^{2\ell}$. Require $3\epsilon<\|Z_{1,22}-w-\delta_{22}\mathbf1\|_\infty<\beta^{-8\ell}$ using one and the same integer pair $w$.

The first test is equivalent to the corresponding congruence. Multiplying the small uncorrected residual by $D_q^{24}$ and using the first approximation leaves an integer difference of norm less than one. The converse follows by expansion. In the annulus test, applying $D_q^{-22}$ to the first approximation moves the reading by less than $\epsilon$. The corrected reading thus differs from the true lift by less than $2\epsilon$ in norm. The lower threshold excludes zero and the upper bound gives $\|z\|_\infty q^8<2$. Conversely a nonzero lift with $\|z\|_\infty q^{11}<2$ passes both bounds. For the lower margin, a lift below $10\epsilon$ would be sent by $D_q^{22}$ to an integer of norm below $1/2$. For the upper margin use $q\ge1000$. See [Measure](lean/Extensions/Measure.lean), [Annulus](lean/Extensions/Annulus.lean) and [Readout](lean/Extensions/Readout.lean).

Completeness uses $L=2(B(x+x^2+1)+100)$ in the **existence argument only**. Since $\beta\le4$, the resulting precision suffices for $p=qx,t=qx^2$. The test itself knows only $B$ and the three offsets $p,q,t$.

### A simpler correction by forward differences

The proof code uses a different flattening from the finite series in Period §4. Put $a=160q$, $G=\sum_{j=0}^{159}(\beta^q)^j$. For any integer $w$ define $F_0(w)=w\beta^w$ and $F_{r+1}(w)=F_r(w+a)-F_r(w)$. For an integer rounding witness $i$ put $w=i-na$. The identity in [Flatten.adjusted](lean/Extensions/Flatten.lean) is
$$
 \beta^w Y G^n-F_n(w)
 =\beta^w(\beta^a-1)^n
 \left(\frac{Y}{(\beta^q-1)^n}-i-\delta_n\right).
$$
The multiplier is positive. Both sides of the interval test therefore use exactly the same integer, and the left expression expands into a fixed number of powers and weighted powers at signed linear offsets. No unknown integer is multiplied by an independently chosen power. The shifts here may be negative. A unary implementation must allow rows on both sides of the anchor.

## 7. Finitely many complete records

The exact horizon above involves $x^2$ and $x^4$. It cannot simply be inserted into a square test. [Cap](lean/Extensions/Cap.lean) proves that a fixed number of iterations of $u\mapsto\lfloor\beta^u\rfloor$ starting at $x+c$ bounds it for fixed $c$ and all $x$. One iteration is given by the two comparisons
$$
 w\beta^w\le\beta^{w+u} < w\beta^w+\beta^w .
$$
Use this larger deterministic cap $T$ on $q$ and $258T$ on $k$. With $\ell$ at most $4T$ and each digit below $q$, all discrete choices other than the rounding integers range over finite sets. [Offsets.checks_unique](lean/Extensions/Offsets.lean) shows that the five integer pairs for a fixed choice are unique whenever they exist, by discreteness of $\mathbb Z^2$ and the strict upper error bounds. The records in [Fibres](lean/Extensions/Fibres.lean) include those ten signed integers at each of the three moduli. The bounds $16T^2$ used for storing intercepts follow from the comparisons and are unnecessary as extra nonlinear tests. The fixed lower cutoff on $q$ in the definition of a large modulus is a constant threshold since the fourth power is strictly increasing.

Thus the type of records is finite at every input and proposed output, and is inhabited exactly on the graph of square. The proof of this statement does not assume the desired identity for the proposed output.

## 8. Composition with single-fold arithmetic

[Networks](lean/Extensions/Networks.lean) uses the [existing fixed network synthesis](../frontier/decision/lean/FixedQuery/Single.lean) and the [pinned single-fold theorem](../frontier/decision/lean/OAI/NumberTheory/SingleFold/Main.lean). The represented enumerable set consists of pairs of a program code and one of its halting inputs. Network atoms impose constants, equality, addition or a guarded doubled square. For the last case the proof includes both a half-output satisfying an additive equality and a complete square record. The other atoms contribute only proofs of their respective constraints.

For each halting input there is exactly one wire assignment for the fixed program and a finite nonempty family of records on that assignment. For a nonhalting input there is none. Conversely every complete solution has a label that is a halting input. Finiteness of the full solution type is therefore equivalent to finiteness of the set of halting inputs. This is the formal statement of `Extensions.Networks.infinitude`. It grounds the result in the very same program enumeration as the upper proof. It makes no claim that these records are already assignments in the original language.

## 9. Remaining formalization boundary

The missing theorem should compile **one fixed finite family of offset constraints at a time**. The intended target is a computable family of codes in the existing [TraceCode syntax](lean/generate.py). It must implement the following steps of [Period §6](Period.md).

1. Expand the finite selections in the previous sections. In particular unfold digit functions of length 22, the fixed difference powers, and the choices of three offsets below 1000. Eliminate fixed powers of numerical cutoffs by order or an equivalent literal comparison. Write every signed integer as a canonical signed magnitude. Turn variable sums of exponent addresses into named linear constraints. Fix unused coordinates in every disjunction.
2. Construct the shared marker table at one anchor. Verify uniqueness of translated lists, both forward and backward guards, and the claimed uniform sign estimates. The synchronized trace row relation itself is already checked in [Rows](lean/Extensions/Rows.lean). The remaining task is to verify the marker representation of **differences** of indices, including the negative shifts in Section 6 above.
3. Prove totality for every genuine record, sound decoding for every accepted tuple and finite nonempty fibres. Apply the precision and spacing caps to the entire network. Every syntactic variable contributing to the outer tuple matters in the infinitude test.
4. Instantiate the program port uniformly. Convert unboundedness of the resulting tuples into one sentence at each program code, and prove that the map on codes is computable. Then connect it to the existing truth and compiler upper bounds.

No test in the present file can be used to replace Step 2 merely by treating numerical exponents as already observable. A proof of unrestricted multiplication on the underlying natural-number domain would conflict with the fixed-query theorem.

### Signed-address estimates for the remaining proof

The following details are **written work**, separate from the replay. They explain precisely how the intended compiler differs from the nonnegative-address presentation of Period §6.

First normalize the fixed network to comparisons of the form
$$
 E=\sum_j (c_j+d_j w_j)\beta^{w_j},\qquad -B_*\le w_j\le B_* .
$$
Here $c_j,d_j$ are fixed integers after clearing fixed rational denominators. Each signed address is named separately and constrained by additive equations. The finite differences in Section 6 are expanded all the way to their leaves. Products of unweighted powers just add addresses. In the threshold comparisons the weighted terms are compared directly with scaled unweighted terms. They are never multiplied by a second unrelated power. The test for rounding the original return is the same construction at order zero. The variable-input port $z$ is enforced by a successor chain of length $z$ from the common anchor. This changes the sentence code uniformly with $z$ without changing the table layout. The guarded doubled-square atom adds the literal lower bound three and the equation $y=b+b$. The loose quadratic bounds in the storage type of Section 7 are logical consequences of the input comparisons, so they do not have to be evaluated as part of the test.

Fix one table layout for all the named magnitudes and auxiliary sums, using the negative and positive copies in Period §6. Represent a signed displacement by one of two disjoint sign choices, with only one allowed for zero. Fix $B_*$ by equality to a fixed sufficiently large integer plus the sum of the actual nonnegative address magnitudes, before introducing the compiler's own precision padding. Put $R_c=H_0(B_*+1)$ for a fixed sufficiently large integer $H_0$. Multiplication by $H_0$ here is repeated addition. Reserve a marker pair for each required positive address, and also the padding addresses $R_c,2R_c,10R_c$. The layout has a fixed number of entries. A pair with internal gap $g+p$ recovers a displacement $p$ by comparing its first and second markers across rows with the fixed shift $g$. For $-p$ use the same test from the earlier row to the anchor. Every requested shifted row has its own marker readings, subject to the same coarse test. The guard is $a\le s\le a+k_1(a)$ above the anchor and $s\le a\le s+k_1(s)$ below it. The raw comparison is applied to the **whole signed expression**, regardless of the signs of its addresses.

For the concrete roots $\beta>3$ and $\gamma<2$, table uniqueness admits simple constants. After canceling identical entries of the same sign, let $k$ be the greatest unmatched exponent of two different lists. If the two greatest surviving exponents coincide, their signs differ. Otherwise the smaller list contributes a leading term of size at most $\beta^{k-1}$. In either case the remaining tails, excluding one leading term in each list, cost at most $2\beta^k/(\beta^g-1)$. For $g\ge4$ the discrepancy is at least $\beta^k/2$. Canceling common entries removes the same number on both sides, so $k$ is at least both original first exponents. The coarse bound with tolerance $1/100$ times the first trace forces the row index $s$ to be comparable to $\beta^{k_{\max}(s)}$. Indeed the leading positive power exceeds the rapid tail, and the conjugate parts of the traces are bounded by a fixed small fraction of that scale for all sufficiently late rows. After division by $\beta^s$, the error of replacing the row by the corresponding sum of pure powers is at most $O(s(\gamma/\beta)^s)$. The two tolerances and the guarded change of index together are therefore smaller than $\beta^k/2$ once the fixed floor on $k_1$ is large. This proves equality of the relative marker lists. The guarded comparisons use order and a fixed number of applications of the successor relation of Rows.

For a signed row displacement $w$ the normalized unweighted reading is exactly
$$
 \beta^{-a}T_{a+w}=\beta^w+(\gamma/\beta)^a\gamma^w .
$$
The weighted reading, after subtracting the translated signed table sum of traces, is exactly
$$
 \beta^w(w+\eta)+(\gamma/\beta)^a\gamma^w
       \left(a+w-\sum_i e_i\gamma^{k_i}\right),
 \quad \eta=a-\sum_i e_i\beta^{k_i},
$$
where $e_i\in\{-1,1\}$ are fixed. The sharper test at $a$ forces $|\eta|=O(\beta^{-2R_c})$ because $a\gg\beta^{k_1}$ and $k_1\ge10R_c$. Hence the normalized error in the whole comparison is
$$
 O\!\left(\beta^{B_*-2R_c}+(a+B_*)\gamma^{B_*}(\gamma/\beta)^a\right).
$$
The implicit constant depends on the fixed layout and the comparison. A signed-address proof must clear the negative powers. If $E\ne0$, then $\beta^{B_*}E$ is a nonzero algebraic integer whose conjugate is bounded by $C(B_*+1)\gamma^{2B_*}$. Therefore
$$
 |E|\ge\bigl[C(B_*+1)\beta^{B_*}\gamma^{2B_*}\bigr]^{-1}.
$$
The extra factor in this bound is important when some $w_j<0$. Choose $H_0$ and the constant part of $B_*$ so the error is below $\beta^{-R_c}/4$ and the nonzero lower bound exceeds $4\beta^{-R_c}$. After normalization, the actual threshold $T_{a-R_c}$ lies between $\beta^{-R_c}$ and $2\beta^{-R_c}$. The three outcomes are thus distinguished using only additive comparisons in the original values.

For existence take a positive list containing the required pairs, beginning at zero and of total width $J=O(R_c)$. Translate by $\lceil\beta^{3R_c}\rceil+j(J+g)$ for $0\le j\le\lceil10\beta^{2R_c}\rceil$. Two fractional parts of the corresponding sums fall within $\beta^{-2R_c}/5$ by partitioning the unit interval. Take the earlier list negatively and the later list positively. The nearest integer to their difference is a positive anchor satisfying the sharp test. The total span is less than the first exponent $k_1$, which grows like $\beta^{3R_c}$, so the gap caps and the terminal test at $a+k_1$ in Period §6 hold. Conversely those caps imply $k_1=O(\beta^{10R_c})$, then $k_{\max}$ is bounded by the fixed list length times $k_1$, and $a=O(\beta^{k_{\max}})$. For fixed offset data there are thus finitely many choices of all the actual rows. There is no need to guess an unbounded interval of auxiliary markers.

To complete the **formal** proof, these estimates must be linked to a finite syntax with an explicit interpreter. In particular the semantic theorem for the solution type in Section 8 does not automatically certify that the syntax names every witness, preserves nonemptiness and finiteness, or varies computably with the program numeral.

## 10. Finite diagnostics

The [period test script](check_period.py) includes 400 exact product divisibility checks, 220 failed orbit separations (55 using the shorter complementary period) and 60 signed difference identities in the quadratic field. For 34 moduli through 60, including six, taking a generator of the primitive ideal itself gives a full orbit modulo the period difference. Its primitive residue vanishes by construction. Thus the two supply criteria are genuinely different even though the stronger one suffices. These examples do not assert occurrence of those particular residues on the moving orbit.
