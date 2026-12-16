# Two jumps for a single quadratic trace sequence

**16 December 2026.** Willy Nilsson directs this research. Claude Fable flagged the midpoint correction and the need to check the upper bound. GPT-6.3 Astra introduced the period logarithm and the use of repeated lengths. Codex developed the shorter quadratic proof, compiled the network into closed sentences and implemented both directions in Lean, using the existing FixedQuery project and the vendored OpenAI family 242 proof. The exact declaration inventory and reproducibility instructions are in [lean](lean/README.md).

## 1. Which statements are proved?

Take $\beta=(5+\sqrt5)/2,\ \gamma=(5-\sqrt5)/2$. The language allows addition, order, definable numerals and membership in the single range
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
| A primitive recursive family of closed sentences expresses program infinitude, even without numerals. | [Descent](lean/Extensions/Descent.lean) |
| Truth and compilation both have degree $0''$. The lower bound holds for a single bounded fragment of closed sentences. | [Degree](lean/Extensions/Degree.lean) |

**What this resolves.** Section 9 completes the translation into the original language. One program number determines one closed question using just addition, order and membership in the displayed sequence. The answer is yes exactly when that program halts on infinitely many inputs. The translation even has fixed bounds on variable references and nested negations. A fixed formula with a varying numerical input remains computable. These are different computational tasks. The broader classification of recurrence ranges remains open and independent human review is outstanding.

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

## 9. From the network to closed sentences

**Theorem.** Work over the natural numbers with the usual ternary addition relation, weak order and a single predicate $P$ for the range of $W_n=nT_n$, where $T_n=\beta^n+\gamma^n$. There are a fixed natural number $w$ and a primitive recursive map sending a program number $z$ to a closed first-order sentence $\sigma_z$ in these three relations such that
$$
 (\mathbb N,+,\le,P)\models\sigma_z
 \quad\Longleftrightarrow\quad
 \{m:\text{program }z\text{ halts on }m\}\text{ is infinite}.
$$
Every reference to a variable uses one of the most recent $w$ binders. Every path from the root of a formula to an atom encounters at most $w$ negations. There are no literal constants. Quantifier depth and sentence length can grow with $z$.

In particular, even a solver required to answer correctly **only on that fixed fragment** has to compute the second jump. Conversely the second jump suffices for truth on all the coded formulas and for finding ordinary decision programs for each formula. These are Turing degree statements. The reduction from infinitude to truth is stronger in one direction, since only a single sentence is needed.

For a concrete reading, take a program which halts exactly on even inputs and another which halts only on its first million inputs. The first sentence is true and the second is false. Changing the program changes the sentence. No fixed formula in this structure can decide infinitude from a freely varying program number, since each fixed formula has a computable satisfaction predicate.

### 9.1 What the observer can actually read

[Rows](lean/Extensions/Rows.lean) gives an additive test for consecutive positive entries. For $x>0$ the conditions $P(x),P(y),x<y<8x$ select the next entry uniquely. With four consecutive positive entries $x,y,z,u$, the equation
$$
 5t+8z+15x=u+20y
$$
recovers $t=T_n$ when $x=W_n$. For example $5,30,150,700$ give $5t+1200+75=700+600$, so $t=5$. The exceptional row is $(W_0,T_0)=(0,2)$. The notation with small integers abbreviates addition and order. Zero is determined by $x+x=x$ and the successor is the next larger element with no intermediate element.

[Indexed](lean/Extensions/Indexed.lean) binds a hidden index by existentially choosing an actual list value. Strict increase makes this unambiguous. It does **not** make the numerical index observable. The next step is what allows us to compare differences between indices.

### 9.2 A common table of displacements

Write $v=(v_0,\ldots,v_{m-1})$ for all natural coordinates in a flattened network, including auxiliary choices. The radius is
$$
 R=C\left(1+\sum_i v_i\right)
$$
for a sufficiently large fixed natural $C$. [Paths](lean/Extensions/Paths.lean) and [Frames](lean/Extensions/Frames.lean) implement this expression as a fixed walk. The sentence never asks for the numerical sum of the hidden indices.

A table has $J=2(2m+1)$ columns with signs $-1$ on the first half, $+1$ on the second, and strictly increasing displacements $k_j$ separated by at least $g=100J+1$. Denote the first displacement by $k_0$. Write
$$
 D_s=W_s-\sum_j \epsilon_j T_{s+k_j}.
$$
A coarse table at $s$ satisfies the spacing conditions, $s,k_0\ge64$ and $32|D_s|<T_{s+k_0}$. Its anchor $a$ additionally satisfies
$$
 R\ge64,\qquad 10R\le k_0,\qquad |D_a|<T_{a-2R},\qquad
 k_j\le 2k_0,\qquad D_{a+k_0}<T_{a+k_0+10R}.
$$
These are the actual [caps](lean/Extensions/Anchors.lean) used in Lean. In particular the final test is one-sided. The gap within the designated pair $L_i,U_i$ of the first half is $g+v_i$.

Two facts make this construction work.

* **Recognition.** If the table at $a$ and another coarse table with displacements $l$ at $s$ pass $s\le a+k_0$ and $a\le s+l_0$, the displacements agree entry by entry. [Guarded.unique](lean/Extensions/Guarded.lean) proves this by separating the two signed sums of powers at the largest unmatched exponent and using the coarse inequalities. The backward test uses the candidate's own first column, so there is no assumption that the observer can already compare unknown displacements. For a sharp anchor every required translate within the guard exists.
* **Existence and finiteness.** [Anchors.exists_table](lean/Extensions/Anchors.lean) realizes every $v$ provided $R\ge64,m+1,g$ and $R\ge v_i$ for all $i$. Make one pattern of paired gaps and translate it by $(N+1+i)d$ for $0\le i\le N$, with $N=2^{6R}$ and $d=4R(m+1)$. Two sums of the corresponding powers have sufficiently close fractional parts. Use the earlier pattern negatively and the later one positively, and use the difference of the floors as the anchor. The bounds in the construction imply the caps. Conversely [finite_anchor](lean/Extensions/Anchors.lean) bounds the first displacement and then every column and the anchor for fixed $R$. These bounds apply to every accepted table, including ones produced by other constructions.

At rows $s,t$ carrying the same table, the identity
$$
 s+k_{U_i}=t+k_{L_i}+g
$$
holds exactly when $t=s+v_i$. The left and right sides can be compared by equality of the corresponding list entries after a fixed shift. Concatenating these steps and single successors realizes a nonnegative linear expression. For a signed address $w=p-q$ walk from $a$ by $p$ and from a proposed row $s$ by $q$ to the same endpoint. Then $s=a+w$. All intermediate positions are guarded. [TableCode](lean/Extensions/TableCode.lean) and [Addresses](lean/Extensions/Addresses.lean) implement these operations in the original syntax.

### 9.3 Exact signs from integer observations

[Forms](lean/Extensions/Forms.lean) distinguishes unweighted sums of powers from sums also containing $w\beta^w$. Unweighted expressions are closed under products by adding signed exponents. The weighted expressions use addition and negation. In particular the finite differences in Section 6 reduce to weighted leaves without ever requiring the product of unrelated weighted leaves.

For each signed address $w$, replace $\beta^w$ by $T_{a+w}$ and $w\beta^w$ by $D_{a+w}$. Let $E$ denote the real expression and $U$ its resulting integer reading. For each fixed expression there are constants allowing a common bound $M\ge1$ for the absolute addresses and both path lengths, linear in $1+\sum_i v_i$. There is an integer $c$ depending only on the expression. Choose $C$ large enough that $4M+c+2\le R$ for each comparison. [Signals](lean/Extensions/Signals.lean) and [Encoding](lean/Extensions/Encoding.lean) prove
$$
 |U/\beta^a-E|\beta^{2R}\le\beta^{3M+c}.
$$
Indeed $|a-\sum_j\epsilon_j\beta^{k_j}|\beta^{2R}<3$ and the normalized conjugate error at each shifted row is less than $\beta^{-2R}$. Thus the normalized error for a weighted leaf before the change of scale is at most $4\beta^{-2R}$. Changing from the shifted row to the anchor costs at most $\beta^M$.

Clearing negative powers gives $\beta^M E=i+j\beta$ with $i,j\in\mathbb Z$ and $|i+j\gamma|\le\beta^{3M+c}$. If $E\ne0$, its cleared norm $i^2+5ij+5j^2$ is a nonzero integer. Hence $|E|\beta^R\ge4$. Meanwhile the normalized error multiplied by $\beta^R$ is at most one, and $T_{a-R}\beta^R/\beta^a$ lies in $[1,2]$. It follows that
$$
 E>0\quad\Longleftrightarrow\quad U>T_{a-R}.
$$
In particular exact zero cannot pass the strict test. [Conjugates.Good.compare](lean/Extensions/Conjugates.lean) proves both directions. The original question uses integer additions and order alone to compare the readings, moving negative terms to the other side. None of the real quantities in this estimate are atoms.

### 9.4 Why the number of solutions is preserved

[Boxes](lean/Extensions/Boxes.lean) compiles the five pairs of rounding tests. [Records](lean/Extensions/Records.lean) uses three size and position entries, 44 digits, and two natural coordinates for each of ten signed integers. At least one coordinate of each signed pair must vanish, giving zero a unique representation. These 67 entries per record correspond to the finite record type of Section 7. [Observed](lean/Extensions/Observed.lean) verifies the comparisons, including the digit bounds and the arithmetic of the measured signal.

[Presentation](lean/Extensions/Presentation.lean) formalizes the following rule. A predicate on a tuple has a finite presentation here if it is the projection of a compiled test with finitely many extensions of each tuple. Conjunction pairs the witnesses. Disjunction sets all coordinates of the inactive branch to zero. A further projection requires a separate finiteness proof for the coordinates being forgotten. [Gates](lean/Extensions/Gates.lean) supplies it for each step, including the three sampling locations, exponential search cap, and doubled-square output. In particular the finite choice of three different offsets below 1000 introduces no coefficient multiplying two free variables in the final test. The complete finite network is covered by the same rule.

An infinite family of flattened tuples has unbounded anchor values, since the coarse estimates imply $k_j\le2a$ and hence $v_i\le2a$. In the reverse direction, finitely many tuples permit only finitely many radii and each radius permits only finitely many capped anchors. Without this last implication a single halting input might have passed the infinitude test by arbitrary extra padding. [Unbounded](lean/Extensions/Unbounded.lean) proves precisely this equivalence. The variables internal to each formula are existential witnesses, never counted separately.

### 9.5 Which sentence is produced?

Schematically the sentence says that above every list row there is an anchor with a valid table, a passing network test, and program port $z$. [Program](lean/Extensions/Program.lean) imposes this port by a successor chain of length $z$ from the anchor. The full network and its table layout are independent of $z$. The port chain grows by a fixed wrapper with each step, reusing the same relative slots. [Syntax.Form](lean/Extensions/Syntax.lean) checks every atom, binder and connective. Conjunction and existential binding do not increase the required negation bound. In the program chain all new negations lie inside fixed tests off the recursive branch. Finally a fixed number of outer existential binders closes all remaining slots, preserving truth because the construction is correct in every starting environment.

[Descent.inf_reduces](lean/Extensions/Descent.lean) proves the stated primitive recursive reduction, including a uniform syntax certificate. [Degree](lean/Extensions/Degree.lean) combines it with the independent upper bound for **the same sequence and coding**. Any oracle which compiles all formulas can decide sentences by running the resulting ordinary program at the zero environment. An oracle sufficient for infinitude can in turn construct all these programs. The promise version allows an alleged solver to fail arbitrarily outside the specified fragment. The output of the reduction is always inside it.

The proof establishes existence of a primitive recursive family using fixed mathematical choices. It supplies neither a practical formula printer nor a useful numerical value of $w$. It gives no bound independent of $z$ on sentence length. The result concerns this repeated quadratic and leaves the general classification open.

## 10. Finite diagnostics

The [period test script](check_period.py) includes 400 exact product divisibility checks, 220 failed orbit separations (55 using the shorter complementary period) and 60 signed difference identities in the quadratic field. For 34 moduli through 60, including six, taking a generator of the primitive ideal itself gives a full orbit modulo the period difference. Its primitive residue vanishes by construction. Thus the two supply criteria are genuinely different even though the stronger one suffices. These examples do not assert occurrence of those particular residues on the moving orbit.
