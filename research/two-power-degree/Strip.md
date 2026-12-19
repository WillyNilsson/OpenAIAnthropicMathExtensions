# How many patterns would suffice?

**Research draft, 16 December 2026.** Willy Nilsson directs this project. Claude Fable suggested enclosing a strip inside a longer center word and checking the mirror and fixed units. Codex and GPT-6.3 Astra independently reached the same stretched-exponential threshold. The proof here is Codex's argument using multiplication by a much larger number. [Astra's alternative](astra-strip.txt) adapts the two-endpoint method by charging the actual number of smaller words. The two arguments share arithmetic inputs. Neither establishes the required growth on the specific orbit.

[Follow-up](Period.md). A new proposed arithmetic argument gives the degree reduction by a different route, without assuming the pattern-growth hypothesis stated here. The growth estimate itself remains open.

## 1. Scope and result

Use the notation of [Golden.md](Golden.md), with $\varphi=(1+\sqrt5)/2$, $\beta=2+\varphi$, $\gamma=3-\varphi$ and $O=\mathbb Z[\varphi]$. In the greedy golden-ratio expansion of $5^n$, write $d(n,p)$ for the digit at the coefficient of $\varphi^p$. Define $W(r,H)$ to be the number of different radius-$r$ words at $p=2n-1$, $1\le n\le H$. Let $B(r,H,J)$ allow any integer offset $|j|\le J$ from this position. These counts ignore multiplicity.

**Proposed sufficient condition for the two-jump lower bound.** Suppose there exist $c>0$ and $1/2<\delta\le1$ such that
$$
 \log W(r,H(r))\ \ge\ c r^\delta                                  \tag{1}
$$
for all sufficiently large $r$. Here $H$ can be $\lfloor\exp(Dr)\rfloor$ with any fixed $D>0$, or even a fixed-height tower of exponentials in a polynomial in $r$. Then, under the finite-fibre compilation in [the expanding-state reading](astra-expanding.txt) and the [single-fold transfer](Pisot.md), we obtain the proposed lower bound for the repeated signed state of $\beta$. The matching upper bound and transfer to an unlabelled unary range are separate inputs, as in [Classification.md](Classification.md).

**In particular,** for any fixed $1\le b<2$, it suffices to find $\exp(c r)$ different radius-$r$ words somewhere in a strip of half-width $O(r^b)$, at such a horizon. One may take $b=1.99$. This implication makes the *allowed search region* wider. It supplies no estimate of the number of patterns in that region. A further variant below needs (1) only at a sequence of scales with controlled gaps.

The argument has two parts. Many different words force many different arithmetic remainders by applying [Offsets.md, Section 6](Offsets.md) at a coarser resolution. To use the coarser resolution, we certify $xy$ with $y$ much larger than $x$ and recover $x^2$ by subtraction. No multiplication of arbitrary variable offsets is available as a primitive.

## 2. What the strip observation does and does not give

For every finite range of rows,
$$
 W(r,H)\ \le\ B(r,H,J)\ \le\ (2J+1)W(r+J,H).                       \tag{2}
$$
The second inequality counts the at most $2J+1$ possible subwords of a single longer word. Thus the original positive exponential rate at an exponential horizon is equivalent to the corresponding assertion with $J=O(r)$. For the reverse implication at an arbitrary large radius $R$, choose $r=\lfloor R/(1+C)\rfloor$ when $J\le Cr$, and use monotonicity in radius and horizon. Integer roundings can be absorbed in $C$.

More generally if $\log B\ge c r^\sigma$ with $0<\sigma\le1$ and $J\le C r^b$ for $b\ge1$, take $r=\lfloor(R/(1+C))^{1/b}\rfloor$. The cost $\log(2J+1)=O(\log R)$ is negligible, so (1) follows with exponent $\sigma/b$ whenever $\sigma/b>1/2$. This includes the stated example.

A count of ones, even on a large fraction of all sites, is different from a count of **different words**. The all-pattern theorem with the available tower-sized offset also has the wrong dependence on $r$. For example, a band of polynomial width in $r$ that merely contains a positive proportion of ones could still be filled by a periodic array. None of the earlier band estimates supplies (1).

The effective circle result of [Bourgain, Lindenstrauss, Michel and Venkatesh](https://math.huji.ac.il/~elon/Publications/Effective_Furst.pdf) concerns independent integer multipliers on the circle. Our maps act on a two-dimensional torus. Neither an exact rate transfer nor a stronger rate for this particular algebraic initial point is assumed here.

## 3. Forcing many usable moduli

We separate the scales in the proof. Fix $0<\eta<2\delta-1$ and $\eta<1$. Choose a large integer $Q$, let $s=\lfloor Q^2/40\rfloor$ and let $r=\lfloor s\log\gamma/\log\varphi\rfloor$. Write $v=(1,\beta)^\top$ and take $A$ with rows $(0,1)$, $(-5,5)$. Put $m_k=\operatorname{round}(\beta^k v)$ and $f_k=\beta^k v-m_k$. For $Q/2<q\le Q$ use the mesh of $\lceil\beta^{q^{1+\eta}}\rceil$ equal divisions per axis of the centered unit square. Define $M(q)$ as the largest number of distinct classes of $m_k$ modulo $(A^q-I)\mathbb Z^2$ in one box of $f_k$, using
$$
 10q^2\le k\le U(q).
$$
Here $U(q)$ is a fixed finite-height iterated exponential upper cap chosen to include all $k\le2H(r)+s+1$ for every such $q$. The lower limit and mesh are analytical conditions on the source of witnesses, not restrictions to be tested by the compiler. See Section 5 for the actual caps.

Call a modulus good when $\log M(q)\ge q^\eta$. **Claim.** Whenever (1) holds at the indicated $r$ for sufficiently large $Q$, at least $Q/200$ moduli in $(Q/2,Q]$ are good.

Indeed, the displacement
$$
 C_k(s)=m_{k+s}-A^s m_k=A^s f_k-f_{k+s}
$$
determines the initial point to within $O(\gamma^{-s})$ in the following sense. Equal displacements imply $\|f_k-f_l\|_\infty\ll\gamma^{-s}$. By the digit rectangles this leaves only boundedly many radius-$r$ words at odd times $k=2n-1$. Removing $k<10Q^2$ loses $O(Q^2)$ possible words. Thus (1) gives at least $\exp(c_1Q^{2\delta})$ distinct displacements at permitted odd starts for some fixed $c_1>0$. Both endpoints are in the observation range of every modulus being used.

For clarity, the residue identification in Offsets.md is independent of the mesh. If $\mathcal Q$ contains at least $0.49Q$ moduli in this half interval, then
$$
 \log_5 N\left(\bigcap_{q\in\mathcal Q}(\gamma^q-1)O\right)
 \ge Q^2/32 .
$$
Here $N$ is absolute ideal norm. Adding moduli in increasing order costs at most the sum of the log norms of proper-divisor ideals in the overlap, by the gcd identity for $\gamma^i-1,\gamma^j-1$ and prime ideal valuations. The sum of the log norms before this loss is at least $(3/8-1/100)Q^2-O(Q)$, and the loss is at most $\frac12\sum_{j\ge2}j^{-2}Q^2+O(Q\log Q)$. The difference exceeds the displayed bound. Two different displacements cannot coincide modulo every such ideal, since the nonzero difference has norm at most $O((\gamma\beta)^s)=O(5^s)$ via the two embeddings, smaller than the ideal norm.

If the claim fails, use all the bad moduli as $\mathcal Q$. Record the two endpoint boxes at the single resolution $\lceil\beta^{Q^{1+\eta}}\rceil$. They cost $\exp(O(Q^{1+\eta}))$ possibilities. Each meets at most four boxes at each coarser resolution. The pair of endpoint residues for each bad modulus therefore has at most $16\exp(2q^\eta)$ possibilities, conditional on the two recorded boxes. The tuple of such pairs determines the displacement. Its count including the boxes is at most
$$
 \exp\left(O(Q^{1+\eta})+2\sum_{q\in\mathcal Q}q^\eta\right)
    =\exp(O(Q^{1+\eta})) .
$$
This contradicts $1+\eta<2\delta$. No statistical independence of residues is being assumed.

## 4. Multiplication with a much larger second argument

This step makes the coarser mesh legitimate. It differs from applying the old certificate at $p\asymp q^2$. Choose a positive integer $h>1/\eta$ and an integer $H_0>1/\eta$. Use sufficiently large arguments throughout, implementing lower cutoffs by constants.

### A short dividend test

Use the tests (3) and (4) of [Returns.md](Returns.md), with the upper bound on the two exponents replaced by the cap in Section 5 below. Retain the lower bound $4(q+p)\le L<K$ and the threshold $u\asymp q^{1/h}$ of that note, with $s$ there replaced by $h$. Call the test $R(q,p)$. Its two relevant properties are
$$
 \begin{split}
 R(q,p)&\ \Longrightarrow\
 \exists d\mid q,\quad d\mid p,\quad d\gg q^{1/h},\\
 q\ \text{good},\quad p=xq,\quad 1\le x\le q^{1/H_0}
 &\ \Longrightarrow\ R(q,p).
 \end{split}                                                     \tag{3}
$$

For the first assertion the proof is unchanged. For clarity, $H_*=\beta^K-\beta^L$ satisfies $\|H_* v\|_{\mathbb T^2}<\beta^{-4(q+p)}$. For its nearest vector $m$, the class $z=(A^q-I)^{-1}m$ is fixed by $A^q$. The two corrected quotient vectors in Returns.md approximate $z$ and $(A^p-I)z$ with sup error
$$
 O(q\beta^{-q}+\beta^p\gamma^{-q}\beta^{-4(q+p)}).
$$
Here the correction is **minus** $q/(\beta^q-1)$ in both coordinates. This error is negligible compared with $\beta^{-\lfloor4q/5\rfloor}$. A nonzero class fixed by $A^q$ has norm $\gg5^{-q/2}$ by the integral norm in the two embeddings. Since $\log_\beta(5)/2<4/5$, the tests force $z\ne0$, $\|z\|\le2\beta^{-u}$ and $(A^p-I)z=0$. The least period $d$ divides $p,q$. For a small lift $y$ of $z$, $(A^d-I)y$ is nonzero integral, so $1\ll\beta^d\|z\|$ and $d\ge u-O(1)$.

For completeness, at a good modulus, at least $\exp(q^\eta)$ distinct inverse images occur in a common cell. Pigeonholing on the two-dimensional torus gives a pair with nonzero difference of norm $O(\exp(-q^\eta/2))$. Their centered fractions differ by at most $\beta^{-q^{1+\eta}}$ in each coordinate. The strict choices of $h,H_0$ imply
$$
 q^\eta/q^{1/h}\to\infty,\quad
 4(q+p)\le4q(1+q^{1/H_0})<q^{1+\eta}<10q^2 .
$$
Thus the two indices implement the return and the large-witness condition. The small nonzero difference is the exact lift of the nearest difference of integer vectors. The inner bound follows from the same separation and the second quotient vanishes before errors because $q\mid p$. This checks (3). In particular $p$ grows only slightly faster than $q$ in the cases where we need completeness.

### A sound partial product

Fix $m_0=2h+1$ and a sufficiently large constant $J$. For integers $x,y,w$ require $1\le x\le y$ and choose $\ell$ with $\beta^\ell\le y<\beta^{\ell+1}$. Impose
$$
 1\le w<\beta^{2(\ell+1)}.
$$
Try a finite disjunction over $m_0$ distinct $i$ in $[0,J]$. For every chosen $i$ require
$$
 R(y+i,w+i x).
$$
All $i$ are constants of their disjuncts. The product $xy$ does not occur in the formula.

By (3) there are $d_i\mid y+i$ with $d_i\gg y^{1/h}$ and $d_i\mid w+i x$. Each divides $w-xy$. Pairwise gcds divide $|i-j|$ for distinct shifts, so
$$
 \operatorname{lcm}_i(d_i)\ge
 \frac{\prod_i d_i}{\prod_{i<j}\gcd(d_i,d_j)}
 \gg_{J,h} y^{(2h+1)/h}.
$$
This exceeds $|w-xy|=O(y^2)$ for large $y$. Thus every accepted value is the exact product. Conversely, if $y\ge x^{H_0}$ and $[y,y+J]$ contains at least $m_0$ good moduli, $w=xy$ passes by the second half of (3). The inequality $y\ge x^{H_0}$ is used **only for choosing witnesses**. Soundness requires no primitive test for it.

### Two products yield any square

In any successful interval $(Q/2,Q]$ of Section 3, at least $c_2 Q$ different $y$ have $[y,y+J]$ inside the interval with $m_0$ good moduli. Here $J$ is fixed sufficiently large in terms of $m_0$. To see this, partition the interval into blocks of length $J+1$, discarding the last partial block. Blocks with fewer than $m_0$ good moduli contribute at most $(m_0-1)Q/(J+1)$ successes, so choose $J+1>800m_0$. The successful blocks must contribute at least $Q/400$ successes for large $Q$. Take their starts.

For input $x$ choose $Q$ much larger than $x^{H_0}$ as described below. Group those starts by residue modulo $x$, partitioning each residue progression in the ambient interval into runs of a fixed $F$ consecutive members of the progression. At most $Q/F+O(x)$ such runs occur. For $F>2/c_2$ some run contains two successful starts $y$ and $y+kx$ with $1\le k<F$. Both are above $x^{H_0}$. Now the definition of a square value $b$ requires a finite choice of $k$, a bounded $y$, and two successful partial products with respective second arguments $y$ and $y+kx$, giving $w_0,w_1$. Impose
$$
 w_1=w_0+k b.
$$
Soundness gives $w_1-w_0=x(y+kx)-xy=kx^2$. Completeness follows from the selected starts. There is no need to identify the good moduli, compute the successful scale, or test whether the same shifts were used for the two products. All finitely many small inputs, including zero, use explicit numeral cases.

## 5. Time caps and sparse scales

This issue matters to the infinitude reduction: a single successful input must never have infinitely many auxiliary solutions.

* For a nonnegative offset $z$, testing $z\le\beta^t$ means testing $z\beta^z\le\beta^{z+t}$. The strict and reversed versions work the same way. Floors of powers are handled by a pair of inequalities. All exponents are addressed sums. Thus any **fixed** number of iterated floors $z_{i+1}=\lfloor\beta^{z_i}\rfloor$ starting at $z_0=q$ can supply the upper bound $U(q)$ in Section 3. Add a fixed number of levels to dominate the chosen horizon at $r=O(q^2)$, including the second endpoint. For a single exponential horizon $\exp(Dr)$ two levels already suffice. The numerical mesh is absent from the certificate.
* Given $x$, under (1) at all large radii take $Q=\lceil 4x^{H_0+1}\rceil$ in the existence proof. The actual constraint $y\le\beta^x$ keeps these witnesses for large $x$. Then $y+kx$, the product outputs, the tests, their indexed powers and all rounding witnesses have finite ranges. The compiler's auxiliary address tables have finite fibres by its own lemma. These facts give finite fibres over $x$ and hence over $(x,b)$.
* One may weaken the scale hypothesis. For instance suppose for all sufficiently large $t$ there is some $r_0\in[t,t^C]$ satisfying (1) for a fixed $C\ge1$. Choose $t=x^{2H_0+4}$ and the smallest $Q$ with $r(Q)\ge r_0$ in Section 3. Then $r(Q)=r_0+O(\sqrt{r_0})$, so monotonicity in the word radius transfers (1) with a smaller positive constant, using the same sample and a nondecreasing upper cap. Also $Q\gg x^{H_0+2}$ and $Q$ is polynomially bounded in $x$, so $y\le\beta^x$ still works. More generally the same proof allows gaps bounded by a fixed-height exponential tower if the cap on $y$ is increased by a fixed number of levels. The depths and constants are part of the formula. Allowing an unbounded depth has not been justified.

These arguments finish the proposed conditional reduction. No assertion here upgrades the existing compilation or single-fold input to a new independently verified theorem.

## 6. Which additional powers can the compiler see?

The input in [Lemma 4 of the expanding-state note](astra-expanding.txt) consists of addition and order on offsets and comparisons involving fixed finite sums with rational coefficients of $\beta^p$ and $p\beta^p$ at addressed offsets. Algebraic identities about the orbit have to be translated to this syntax.

### Fixed units and strips

In the integer lattice coordinates $U=3I-A$ acts by multiplication by $\varphi$ in the first embedding and by $\varphi'$ in the second. Its inverse is $2I-A$. For $v=(1,\beta)^\top$,
$$
 U^{-j}v=(-1)^j\varphi^j v .
$$
For each **fixed** $j\in\mathbb Z$, the coefficient belongs to $O$ and can be written $a+b\beta$ with fixed integers $a,b$. Hence the certificate can use a fixed number of shifted terms, even with different fixed shifts, by expanding each as two neighboring powers. Choose the overall sign and combine any cancellations, retaining only nonzero sums. The lower bound on witness size for fixed-length sums in Returns.md still applies. This does not allow unbounded integer coefficients as inputs. A strip growing with the parameter is used in (2) to count center words, not to evaluate a variable shift in the formula.

Applying one common fixed offset to the orbit changes maximal box multiplicities by at most a fixed factor. It is an invertible integral map commuting with $A$ and acts bijectively on each quotient. The new rounded vector equals $U^{-j}m_k$ plus a correction in a fixed finite set. Each box and its inverse image meet boundedly many boxes at the same resolution, counting periodic wraps. Apply this argument in both directions. A fixed finite union only adds a constant factor. Mixed sums are a separate search and need not be the image of one common shift.

### The mirror

For $k=2n-1$, put $S=5^n\varphi^{-k}$ and $S_-=5^n\varphi^k=-S'$, where a prime denotes conjugation. In $\mathbb R^2/\mathcal D$ of Golden.md, interchanging the axes sends $(S,0)$ to $(0,S)\equiv(S_-,0)$. More generally a site at $k-j$ corresponds to a site at $-k+j$ by this interchange followed by multiplication by $(-1)^j$. This follows by conjugating $5^n\varphi^{-k+j}$. It follows that **even for growing symmetric strips** the number of different mirror words is comparable to the original count. For each of the two signs a source word rectangle meets only boundedly many destination rectangles after the isometry, and conversely. The bounded overlap constants are independent of the strip width. This concerns individual words and the union of the two searches. It does not assert equality of the digit strings.

In integer coordinates the interchange is
$$
 B=\begin{pmatrix}-1&0\\-5&1\end{pmatrix},\qquad
 B^2=I,\qquad BAB=5I-A.
$$
This gives an exact isomorphism between the quotient by $A^q-I$ and the one by $(5I-A)^q-I$. With the corresponding change of dynamics this is the same residue problem, up to bounded changes of representatives. Applying $B$ while keeping the original quotient is a **different** question. In fact, for $q=2$ the two image lattices are different, as checked below. No automatic transfer to that mixed test follows.

A trace gives $\gamma^k\equiv-\beta^k\bmod1$, but quotient tests often need more than the fractional part of the numerator. The raw trace at state index $t+k$, after normalization, gives
$$
 \beta^{-t}\operatorname{Tr}(\beta^{t+k})=
 \beta^k+(\gamma/\beta)^t\gamma^k .
$$
It does not supply an addressed real term $\gamma^k$. For the particular case $K\equiv L\bmod q$, the two geometric quotients $(\beta^K-\beta^L)/(\beta^q-1)$ and $(\gamma^K-\gamma^L)/(\gamma^q-1)$ are conjugate algebraic integers. Their fractional parts are negatives modulo one, so even these mirror tests are correlated.

### An obstruction to a simple replacement

Astra's separation observation extends to ratios of sparse sums. Fix the number of terms and a finite coefficient alphabet in $\mathbb Q(\sqrt5)$. For every nonzero ratio $X$ of two nonvanishing such sums of powers of $\beta$ with nonnegative exponents, uniformly in those exponents,
$$
 \left|\log|X'|-\frac{\log\gamma}{\log\beta}\log|X|\right|\le C .       \tag{4}
$$
It suffices to prove this for a sum. If it failed on a sequence, pass to a subsequence of fixed coefficients and ordered exponents whose consecutive gaps are each fixed or tend to infinity. Combine each group joined by fixed gaps into a fixed coefficient times one power. Delete zero groups. For the greatest surviving exponent $P$, both embeddings have magnitudes comparable to $\beta^P,\gamma^P$ respectively because both bases expand and the next surviving group is arbitrarily far below. This contradicts failure. Subtraction gives the ratio assertion.

For $\beta^k\varphi^j$ the absolute discrepancy in (4) is $(1+\log_\beta\gamma)|j|\log\varphi$. For $\gamma^k$ it is $k(\log\beta-(\log\gamma)^2/\log\beta)$. Thus neither unbounded operation can be inserted as such an exact sparse quotient. This proof assumes fixed coefficients. It excludes neither a new method using weighted terms, nor an indirect definition using additional variables.

## 7. A diagnostic for the gap in the growth argument

Astra's counterexample in the accompanying note is helpful. In an abstract array replace the digits within $\sqrt n$ places of the center in row $n$ by the corresponding part of one fixed two-sided admissible word, using zeros at the joins. The word can contain every allowed finite string, separated by zeros. Only $O(M^{3/2})$ entries change through row $M$, so the earlier nearly quadratic macroscopic counts and disagreements survive, as does occurrence of every word within a word-dependent bounded offset. Yet for any horizon $W(r,H)=O(r^2)$ in the modified array, because all rows beyond $(r+2)^2$ have the same radius-$r$ center word. This array is not the algebraic orbit. It diagnoses why the counts by themselves cannot prove (1).

The live problem is a lower bound for distinct patterns of the actual powers. The value $1/2$ comes from paying for order $Q$ moduli to identify a displacement of length of order $Q^2$. No necessity theorem for that exponent is claimed.


## 8. Exact finite evidence and next checks

Run `python -I -S -B research/two-power-degree/check_strip.py` from the repository root. The [script](check_strip.py) uses the integer error bounds of [check_golden.py](check_golden.py). For $H=2^r$ rows and both signs of offsets through $J=r/2$, the counts were as follows.

| Radius $r$ | Rows | Center words | Strip words | Center words of radius $r+J$ |
|---:|---:|---:|---:|---:|
| 6 | 64 | 59 | 303 | 63 |
| 8 | 256 | 247 | 1,747 | 255 |
| 10 | 1,024 | 1,000 | 9,276 | 1,024 |
| 12 | 4,096 | 4,043 | 46,233 | 4,096 |
| 14 | 16,384 | 16,296 | 222,597 | 16,384 |
| 16 | 65,536 | 65,292 | 1,043,566 | 65,536 |

The last row illustrates why strip counts must be divided by the number of possible offsets. A single longer word can contribute 17 strip words here. Independently, the first 640 exact greedy expansions at radius and half-width eight gave 3,766 words on the positive strip, 3,809 on the mirror strip and 4,124 in their union, out of 4,181 admissible. Finite additional patterns are consistent with the constant-factor bound. The script checks the matrix and quotient identities, 280 geometric quotients, 30,618 arithmetic examples with proper hidden divisors allowed, and 4,052 square recoveries. It tests the lcm and subtraction steps using simulated periods. It does not construct astronomical orbit witnesses.

**Review priorities.** Check the coarser scale $q^{1+\eta}$ in (3), the quantifiers in the bounded-product construction and the distinction between shifted and mixed quotient systems. Also compare Astra's separate complexity contraction and three-point interpolation proof. No asymptotic growth estimate follows from the samples. The main open arithmetic target is (1) for the actual powers, or a mechanism that avoids needing this estimate.
