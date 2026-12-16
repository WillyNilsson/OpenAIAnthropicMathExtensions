# Two jumps for a repeated expanding quadratic

**Proposed theorem for independent scrutiny, 16 December 2026.** Willy Nilsson directs this research. Claude Fable proposed checking the cyclotomic barrier and sparse denominators. GPT-6.3 Astra contributed the truncated logarithm, the repeated-length argument and adversarial readings. Codex developed the primitive amplification, the two-sided argument and this integrated proof. This is a draft. The final unary lower bound remains a written proposal. For the quadratic, [the current proof path](Quadratic.md) verifies the return supply needed for the square test, its implementation by signed offset comparisons and the application to a fixed infinitude network. The [specialized upper bound](Upper.md) and the [registered lower-bound components](lean/README.md) have passed a fresh Lean replay. The [neutral extension](Neutral.md) uses forward shifts with internal quantifiers. No independent human peer review is claimed.

## 1. Statement and dependencies

Put $\varphi=(1+\sqrt5)/2$, $\beta=(5+\sqrt5)/2=2+\varphi$, $\gamma=(5-\sqrt5)/2=3-\varphi$. Consider the single predicate
$$
 P=\{n(\beta^n+\gamma^n):n\ge0\}=\{0,5,30,150,700,\ldots\}.
$$
The underlying sequence has characteristic polynomial $(X^2-5X+5)^2$. Work in the natural numbers with addition, order, zero, one and $P$. The user of the predicate has no access to the indices.

**Proposed conclusion.** The problem of whether a positive existential system in this language has infinitely many complete solution tuples is $\Pi^0_2$-complete. Its first-order sentence theory is at least as hard as the second jump. Combining this proposed lower bound with the [separately machine-checked upper bound](Upper.md), sentence truth has degree exactly $0''$, every fixed formula defines a recursive relation, and constructing the individual deciders requires exactly $0''$. The exact degree still depends on the lower argument below. The lower bound uses [OpenAI's single-fold representation theorem, family 242](https://github.com/openai/math/blob/main/lean/docs/242.md). It does not need the word-growth assumption in [Strip.md](Strip.md).

This is a proof about a common **encoding** of a finite arithmetic system. It does not define unrestricted multiplication on the ambient numbers. It does not prove that the powers are dense modulo one. A proposed extension to other algebraic numbers appears in Section 7.

### Proof map

For the specific quadratic, use [Quadratic.md](Quadratic.md) for the shorter Lean argument. It replaces the primitive-ideal hypothesis by full period of a displacement and changes the numerical test. The route below remains useful for the separate generalizations.

1. [Rigidity.md](Rigidity.md) gives many moduli with a single pair of very close visits having different primitive residues. This is the new step that dispenses with the growth hypothesis. It uses only an algebraic norm, propagation over multiple lengths and counting.
2. Sections 3–5 below convert each such pair into an exact test of $p^2=qt$, complete when $p=xq,\ t=x^2q$. Three such tests recover $x^2$.
3. Section 6 explains the finite witnesses, access to the state and the passage to infinitude. Section 8 addresses why the trinomial suggestion is a different problem. [Growth.md](Growth.md) gives separate estimates for the actual word counts.

The original AI working reports are [period powers](astra-barrier.txt), [rigidity](astra-rigidity.txt) and [the quadratic audit](astra-audit.txt). They are preserved with their own notation. The statements and qualifications in this integrated note take precedence. In particular use the block length and the tower caps here, and keep the roles of the lower and upper bounds separate.

## 2. What the period count proves

Use $I_q=(\gamma^q-1)O$. For every $Q\ge1$ the following equality of ideals and asymptotic both hold:
$$
 \bigcap_{q\le Q} I_q=\prod_{d\le Q}\Phi_d(\gamma)O,\qquad
 \log N\left(\bigcap_{q\le Q} I_q\right)=
 \frac{3\log5}{\pi^2}Q^2+O(Q\log Q).                               \tag{2}
$$
Here $N$ is absolute ideal norm and $\Phi_d$ is the cyclotomic polynomial. This confirms Fable's identity. It does not require the factors to be pairwise coprime.

For a prime ideal away from $\gamma$, let $d$ be the order of $\gamma$ in the residue field and $p$ the residue characteristic. Its valuation on $\gamma^n-1$ is zero for $d\nmid n$. At $n=dp^j u$ with $p\nmid u$ the valuation is that at $dp^j$ since the geometric sum is a unit. Divisor inversion shows that the cyclotomic contributions occur only at $d,dp,dp^2,\ldots$, as consecutive increments. Their sum through $Q$ is exactly the maximum valuation through $Q$. Primes over $\gamma$ contribute nothing. On the two real embeddings, expanding $\log(\alpha^j-1)$ for $\alpha=\gamma,\beta$ and applying Möbius inversion gives
$\log |N_{K/\mathbb Q}\Phi_d(\gamma)|=\phi_{\rm E}(d)\log5+O(1)$ uniformly, since $\sum_{j\ge1}|\log(1-\alpha^{-j})|<\infty$. The summatory totient estimate follows by summing $\phi_{\rm E}(d)=d\sum_{k\mid d}\mu(k)/k$ and using $\zeta(2)=\pi^2/6$.

**Primitive parts.** Let $J_q$ be the product of the full prime-ideal powers in $I_q$ whose residue order is exactly $q$. The $J_q$ are pairwise coprime. We need the uniform bound
$$
 \log_5 N J_q=\phi_{\rm E}(q)+O(1+\log q).                         \tag{3}
$$
Indeed at residue order $q$ the whole contribution is in $\Phi_q(\gamma)$. Every other positive valuation there has $q=dp^j$ with $j\ge1$. The prime over 5 does not occur. At odd $p\ne5$ the field is unramified, so for $v(X)\ge1$ the binomial expansion gives $v((1+X)^p-1)=v(X)+1$ in the integer normalization. At 2 the same holds once $v(X)>1$. Any initial exceptional increment is bounded, since the finite set of primes above 2 has fixed residue orders and the first increment reaches valuation at least two. Consequently the nonprimitive part has norm at most a fixed constant times $\prod_{p\mid q} p^2$. This proves (3). In particular, when all but at most $Q/100$ moduli in $(Q/2,Q]$ are retained, the product of their $J_q$ has log norm in base five at least $Q^2/6$ for large $Q$. Indeed $9/(4\pi^2)-1/100>1/6$.

**Cost of a full grid.** Use the matrix $A$ with rows $(0,1)$ and $(-5,5)$. On $\mathbb T^2$ the kernel of $A^q-I$ has $N I_q\asymp5^q$ points. The minimum distance between distinct points is $\asymp5^{-q/2}$. The lower bound follows by the integral norm in the coordinates $(y-\beta x,y-\gamma x)$, and the upper bound by pigeonholing the whole group. Resolving all those points therefore requires at least order $5^q$ labels. A full grid fine enough for this costs $q\log5+O(1)$ in log cardinality at optimal resolution. Equation (2) also bounds the capacity of the joint period quotient.

This is a real obstruction to a counting proof that **pays for all boxes** at that resolution and uses only these residues to distinguish arbitrary inputs of a given height. It is not a universal lower bound on the number of different digit words. Two important distinctions are the number of boxes actually occupied, and whether the possible residues are already determined by an endpoint observation. The argument below exploits both.

## 3. The quadratic test supplied by Astra

Fix $e=22$, $m=e+2$. In $O$ write $d=\gamma^q-1$, $P=\gamma^p-1$, $T=\gamma^t-1$ for positive integers $q,p,t$. For a return vector use $M\in O$ via $(x,y)\mapsto y-\beta x$. Put
$$
 C=\operatorname{lcm}(1,\ldots,m-1),\qquad
 L(X)=C\sum_{i=1}^{m-1}(-1)^{i+1}X^i/i .
$$
Require $N M\in d^mO$ for each of the following fixed polynomials $N$:
$$
 d^m,\quad P^m,\quad T^m,\qquad L(P)^2-L(d)L(T).               \tag{4}
$$
These congruences imply
$$
 C^{2e}(p^2-qt)M\in d^e O.                                      \tag{5}
$$
Conversely (4) holds for every $M$ when $p=xq,\ t=x^2 q$.

Here is the algebra. In the quotient by $\{a:aM\in d^mO\}$ each of $d,P,T$ has $m$th power zero separately. For any positive integer $u$,
$L((1+X)^u-1)\equiv uL(X)\pmod {X^m}$ over the integers, by the formal logarithm after clearing the fixed denominators. Thus $qL(P)=pL(d)$ and $qL(T)=tL(d)$. Multiply the last relation of (4) by $q^2$ to get $(p^2-qt)L(d)^2=0$ in this quotient. Write $L(d)=d(C+dV(d))$. Return to $O$, cancel $d^2$ and multiply by the square of $\sum_{j<e} C^{e-1-j}(-dV(d))^j$. This gives (5) without dividing by any variable in a quotient. For the converse use $P=(1+d)^x-1$ and $T=(1+d)^{x^2}-1$.

**A smaller test after formalization.** Earlier versions required every mixed degree-$m$ monomial as well. The [integer polynomial proof](lean/Extensions/Log.lean) and [ring implication](lean/Extensions/Period.lean) use only the three pure powers. Indeed $(1+X)L'(X)=C(1-(-X)^{m-1})$. Differentiate the proposed logarithm identity after subtracting its two sides, and multiply by $1+X$. The chain rule gives a multiple of $X^{m-1}$ since $(1+X)^u-1$ is divisible by $X$. Removing $1+X$ preserves this divisibility. The constant term of the original difference is zero, so over the integers its first $m$ coefficients vanish. Only then specialize to the quotient. Applying the identity to the two factorizations of $\gamma^{pq}$ needs just $P^m=d^m=0$, and similarly for $t$. The first power condition $d^m$ holds by definition of the quotient. Thus for $m=24$ the formal list drops from 325 monomials plus the logarithm to four polynomials including one automatic condition. This shortens the mathematical test. It gives no running-time guarantee for the outer compiler.

Let $D=A^q-I$. In vector notation $z=D^{-e}M\bmod\mathbb Z^2$ has the same additive order as $M$ modulo $d^eO$. If $0<\|z\|_\infty<2q^{-8}$ its order exceeds $q^8/2$. Impose $1\le p,t<\beta^{2(\ell+1)}$ for $\beta^\ell\le q<\beta^{\ell+1}$. The integer $C^{2e}(p^2-qt)$ has size $O_e(q^4)$, so (5) forces $p^2=qt$ at large $q$. The arguments require a sufficiently large fixed cutoff, which can be very large.

## 4. Implementing the tests with finite witnesses

Here and below we assume exactly the compiler of [Astra's expanding-state reading, Lemma 4](astra-expanding.txt). The variables are nonnegative offsets, using additive constraints and comparisons of fixed rational sums of $\beta^j$ and $j\beta^j$ at addressed offsets. In particular $w\beta^s$ for unrelated variables is unavailable.

Write $v=(1,\beta)^\top$. Use a positive fixed-format sparse sum $H$ of integer multiples of powers of $\beta$ as the return. The number of terms is fixed, their exponents are variables. For $S=q+p+t$ take a sufficiently large fixed $B_0$ and impose
$$
 \|Hv\|_{\mathbb T^2}<\beta^{-B_0 S}.
$$
Every exponent of $H$ is required to lie between $B_0 S$ and the fixed-height iterated exponential cap in the square input $x$ specified in Section 6. Let $M$ be the nearest integer vector, identified as before with an element of $O$. In (4) let $N(A)$ denote substitution of $D,A^p-I,A^t-I$. For each $N$ we want to detect that $D^{-m}N(A)M$ is an integer vector. Its class belongs to $\ker D^m$ since the matrices commute. A nonzero class of $\ker D^u$ is separated from zero by $\gg_u5^{-uq/2}$ by the same norm argument. Before rounding we can use
$$
 \frac{H N(\beta)v}{(\beta^q-1)^m},\qquad
 \frac{Hv}{(\beta^q-1)^e} .
$$
Here $N(\beta)$ denotes evaluation using the powers of $\beta$. The errors are at most $O_e(\exp(C_e S)\beta^{-B_0 S})$ for a fixed $C_e$, since $Av=\beta v$, $\|D^{-u}\|\ll_u\gamma^{-uq}$ and the degrees are fixed. Choose $B_0$ so these errors are $o(\beta^{-(e+4)q})$.

### Why the denominator correction is harmless here

For $u=e,m$ multiply numerator and denominator by
$$
 F(X)=\sum_{j=0}^{N_0-1}\binom{u+j-1}{j}X^{N_0-1-j},
 \qquad X=\beta^q,\quad N_0>2(e+4).
$$
For $B=(X-1)^u F(X)=\sum b_j\beta^{s_j}$ the leading exponent is $a q$ with $a=u+N_0-1$. The next $N_0-1$ coefficients vanish by the expansion of $(1-X^{-1})^{-u}$. Hence $\dot B/B=aq+O(q\beta^{-N_0q})$, where $\dot B=\sum b_j s_j\beta^{s_j}$. If the new numerator is $Y$, test
$$
 \left|\sum_j b_j (w+s_j)\beta^{w+s_j}-\beta^w Y\right|
 <\beta^{-h}\beta^w B .
$$
This compares $Y/B$ with $w+\dot B/B$. All terms are of the permitted kind when $w\ge h$. The main correction is integral. Use a sign disjunction for negative numerators and a separate equality test for a vanishing numerator in zero tests. The ordinary return uses denominator one. The integer witness for both bounds of an annulus must be the same in a coordinate. With the upper tolerance below $1/2$ each accepted integer is the nearest one for the corrected quantity.

For the vectors with $N$ in (4) use zero tolerance $\beta^{-(e+3)q}$, meaning distance strictly less than that positive number. For the second vector require the maximum of the two corrected distances strictly between $\beta^{-eq}$ and $\beta^{-8(\ell+1)}$. All errors above are negligible at the inner tolerances. Since $\log_\beta(5)/2<1$, the kernel separations prove (4) exactly and give $0<\|z\|<2q^{-8}$. This proves soundness.

For completeness it will suffice that $p=xq$, $t=x^2 q$, the ordinary return meets the precision with room to spare, and $z$ is nonzero with $\|z\|\ll q^{-11}$. Conditions (4) then hold exactly, and the separated nonzero point satisfies both approximate bounds. All nonzero integer witnesses can be taken larger than the needed shifts: nonzero $N(\beta)$ has size at least $\exp(-C'_e S)$ by the conjugate bound and integral norm. A nonzero fixed-length signed sum with least exponent $L$ has magnitude at least $c\beta^L$ for a fixed $c>0$. To see this, remove exact vanishing subsums and normalize by its largest power. A sequence tending to zero would have a subsequence with a fixed leading cluster of bounded gaps and all lower gaps to that cluster diverging, giving a vanishing subsum. Fixed coefficients and signs leave only finitely many formats. Increasing $B_0$ covers these requirements. Upper bounds on the exponents keep all witnesses finite for each fixed input.

## 5. From a single primitive discrepancy to a usable lift

This step avoids charging a positive number of bits for each unsuccessful modulus. Fix a large input $x$ for the square graph. Let $q$ lie in $(Q/2,Q]$, where $Q\gg x^{10}$. Write $\beta^k v=m_k+f_k$ using centered fractional coordinates. For a sufficiently large absolute constant $B_1$ call $q$ useful if there are $k>l$ in the common observation interval of Section 6 with
$$
 \|f_k-f_l\|_\infty<\beta^{-B_1 x^2 Q},
 \qquad M_0=m_k-m_l\notin J_q .                                   \tag{6}
$$
In the second condition use the identification with $O$. We only use (6) to prove existence, never as an additional primitive in the formula.

Choose a prime ideal $\mathfrak p$ of exact order $q$ with
$v_{\mathfrak p}(M_0)<v_{\mathfrak p}(d)$. Such a prime exists by the definition of $J_q$. For each of the $q^e$ tuples $0\le i_j<q$ define
$$
 F_{\mathbf i}(A)=\sum_{j=0}^{e-1}D^j A^{i_j}.
$$
Then **all $q^e$ vectors $F_{\mathbf i}(A)M_0$ are different modulo $D^e\mathbb Z^2$**. At the first position $j$ where two tuples differ, the coefficient $\gamma^{i_j}-\gamma^{i'_j}$ is a unit at $\mathfrak p$ by exact residue order. All higher terms have one more factor of $d$. Thus the difference has valuation exactly $jv_{\mathfrak p}(d)+v_{\mathfrak p}(M_0)<e v_{\mathfrak p}(d)$.

The corresponding $D^{-e}$ images give $q^{22}$ distinct torus points. Two of them have nonzero separation $O(q^{-11})$ by square packing. For those two tuples take
$$
 H=\pm(F_{\mathbf i}(\beta)-F_{\mathbf i'}(\beta))(\beta^k-\beta^l).
$$
The polynomial difference uses $\beta^q-1$ in place of $D$. It cannot vanish at $\beta$ since then it would vanish at $\gamma$, contrary to the valuation above. Choose the sign giving $H>0$. This is an allowed sparse expression since $e$ is fixed, every $D^j$ has a fixed binomial expansion and indices use only sums of offsets and fixed multiples. The number of terms does not grow with $q$. Only **two** tuples need to be guessed.

The rounding error for $Hv$ relative to the corresponding signed difference of transformed integer vectors is
$$
 \ll_e \beta^{e q}\beta^{-B_1 x^2 Q}.
$$
For $p=xq,t=x^2q$ we have $S\le 3x^2Q$. Choose $B_1>3B_0+3e+10$ to cover also the coarser explicit Lean norm bound in Section 9. The error is then small enough for Section 4, and the transformed integer vector is the actual nearest vector. The selected lift has exactly the required nonzero displacement. All exponents are in $[l,k+eq]$. Thus one useful pair suffices for the quadratic test at this modulus. The formula may simply allow every fixed-format signed sum used in Section 4 with the required support bounds. Only the existence argument needs the primitive factor or the particular construction of the two tuples.

### Interpolation

If at least $Q/100$ moduli are useful there are three in some interval of fixed length, for example by partition into blocks of 1,000 integers. Write them $y+i$ with three distinct $0\le i<1000$. This is a fixed finite disjunction. To test $b=x^2$, seek $y,p_0,t_0$ and require Section 4 at each
$$
 (q,p,t)=(y+i,\ p_0+i x,\ t_0+i b).
$$
Soundness gives three roots of the quadratic $(p_0+Xx)^2-(y+X)(t_0+Xb)$. It vanishes identically, forcing $b=x^2$. For completeness take $p_0=xy,t_0=x^2 y$ in the existence proof only. The size restrictions hold since $q\gg x^{10}$. The formula never multiplies two unknown offsets.

## 6. From a bounded pair to a single unary predicate

**Horizon.** In [the two-sided discrepancy theorem](Rigidity.md), the left eigenvector in the quadratic example can be taken as $( -\beta,1)$ for eigenvalue $\gamma$, exchanging the two embeddings and their prime ideals if necessary. This gives exactly (6) on a common interval $[R,C^*R]$ with $R=\lceil\exp(\exp(x^{110}))\rceil$. Conjugation preserves residue orders and the ideal conditions. The useful moduli satisfy $x^{10}<q\le C_*\sqrt R$. Thus $l\ge R>B_0(1+x+x^2)q$ and $k+eq\le (C^*+1)R$ for large $x$. Impose a cap of three iterated floors of powers of $\beta$ starting at $x$ on $y$, each $q$ and the sparse support indices. Three levels eventually dominate any fixed multiple of this $R$. For example $a\le\beta^b$ is expressed as $a\beta^a\le\beta^{a+b}$, and the strict upper comparison for $a+1$ gives the floor. No test in the formula uses the numerical threshold $x^2Q$ or the primitive ideal. The bounds on $p,t$ bound $p_0,t_0$. All remaining integer comparison witnesses have finite ranges at fixed support and indices. Handle the finitely many smaller inputs separately and use branch-local witnesses or set unused variables to zero.

**State recovery.** Write $T_n=\beta^n+\gamma^n$, $W_n=nT_n$. For $n\ge1$ the ratio $T_{n+1}/T_n$ increases from 3 to $\beta$, by the formula for a sum of two positive powers. Hence $3<W_{n+1}/W_n<8$ and $W_{n+2}/W_n>9$. Given positive predicate entries $X,Y$, the condition $X<Y<8X$ selects exactly consecutive entries. The trace recurrence gives
$$
 5T_n=W_{n+3}-8W_{n+2}+20W_{n+1}-15W_n .
$$
Thus the synchronized pair $(T_n,W_n)$, and each required fixed shift at sufficiently high indices, is available with unique extensions. These are positive existential operations.

**Offset compilation.** Use [Lemma 4 of the expanding-state note](astra-expanding.txt) with the following details made explicit. The compiler builds one dictionary for the entire arithmetic system. An offset $p$ is the difference of indices of two rows, never a free numerical coordinate identified with that difference.

* Collect all actual offset variables, including auxiliary exponents and integer-distance witnesses in the expanded comparisons. Fix $B$ **equal** to their sum plus a fixed sufficiently large constant, and $R_c=H_0(B+1)$ for a sufficiently large fixed integer $H_0$. Exclude the compiler's own padding from this sum. The precision cannot float.
* At a high row $s$ write a fixed-length table of marker rows at $s+k_i(s)$ with large fixed minimum spacing, a fixed sign list $c_i\in\{-1,1\}$ ending positively, and $k_1$ above a fixed large floor. Require $|W_s-\sum c_i T_{s+k_i(s)}|<\epsilon T_{s+k_1(s)}$ with fixed small rational $\epsilon$. The coarse comparison first gives $\beta^{k_{\max}(s)}\asymp s$. After division by $\beta^s$ the error from the other conjugate is $O(s(\gamma/\beta)^s)$. Two different such tables differ by $\gg\beta^{k_*}$ at their highest unmatched exponent, with $k_*$ at least both first exponents because both lists have the same size. This follows by dominance after cancellation of common signed entries. Rows above the anchor $a$ are restricted to $a\le s\le a+k_1(a)$ and rows below to $s\le a\le s+k_1(s)$. Taking the first-slot floor high, the exponent gaps large and $\epsilon$ small forces identical tables at all guarded rows. Guards and gaps use comparisons and fixed successor steps on trace rows.
* Give each required nonnegative offset $p$ a marker pair separated by $g+p$, with fixed gap $g$. Identify the second marker at $a$ with the first at $a+p$ shifted by $g$. Doing the same at row $a+q$ with the first at $a+r$ imposes $p+q=r$. A backward row at $a-p$ is linked by taking that pair's second marker there and the first at $a$ shifted by $g$. Require $k_1\ge10R_c$ and the sharper anchor residual $|W_a-\sum c_iT_{a+k_i}|<T_{a-2R_c}$. Only the designated guarded rows need tables. Marker values themselves do not recursively request tables.
* Divide comparisons by $\beta^a$. Trace rows now supply $\beta^p$, and subtracting the translated marker sum from $W_{a+p}$ supplies $(p+\eta)\beta^p$ up to the decaying conjugate error, with $\eta=a-\sum c_i\beta^{k_i}=O(\beta^{-2R_c})$. The anchor is at least a constant times $\beta^{10R_c}$. After clearing fixed denominators, any nonzero intended comparison has magnitude at least $1/(C'(B+1)\beta^B)$ by conjugation and the integral norm. Thus the raw threshold $T_{a-R_c}$ separates exact zero from the two signs for our fixed choice of $H_0$ and constant in $B$. The same procedure tests inequalities with integer exponents and order as used above.
* For existence construct a positive table starting at offset zero, of width $J=O(R_c)$ with all prescribed marker pairs. Translate it by each $M+j(J+g)$ with $M$ near $\beta^{3R_c}$ and $0\le j\le\lceil10\beta^{2R_c}\rceil$. Pigeonholing fractional parts of the corresponding sums of powers gives a difference within $\beta^{-2R_c}/5$ of an integer $a$. Use the earlier copy with negative signs and later copy with positive signs. The first exponent is at least $M$, and the total span is less than $M$ for sufficiently large $R_c$. The coarse tests also hold for the required guarded rows since their index changes are at most $k_1$.
* For finiteness require every consecutive gap at most $k_1$, using a guarded gap row and identifying markers. At $a+k_1$ require $W_{a+k_1}-\sum c_i T_{a+k_1+k_i}<T_{a+k_1+10R_c}$. The right side is a marker at $a+10R_c$. The coarse bounds already imply $k_{\max}=O(\log a)$, so after normalization at $a+k_1$ the left is $k_1+\eta+o(1)$. Thus $k_1=O(\beta^{10R_c})$, bounding the entire table and then $a$. The preceding construction satisfies the caps. A fixed tuple of actual rows decodes its offsets uniquely, and each offset solution has finitely many nonempty choices of actual rows.

**Infinitude and truth.** Square yields a multiplication gate by $(u+v)^2=u^2+v^2+2w$. Apply the single-fold input to the fixed c.e. relation $t\in W_e$ for halting domains of programs. Insert $e$ as a numeral in the *offset* arithmetic, retain $t$ as an offset, evaluate the polynomial by a finite circuit with nonnegative sides, and compile all gates together. Circuit evaluations are unique and the remaining extensions are finite and nonempty for each represented $t$. Distinct $t$ give distinct decoded full tuples. Free the entire vector of actual witnesses, with all inactive coordinates pinned. The resulting relation has infinitely many tuples exactly when $W_e$ is infinite. Thus infinitude is $0''$-hard by the usual infinitude problem. It is in $\Pi^0_2$ since membership in the unary predicate is computable by eventual growth and each presented full tuple can be checked. Asking whether tuples exceed every bound in at least one coordinate gives a first-order sentence, so truth is $0''$-hard. Nonemptiness likewise gives c.e.-complete positive existential satisfiability. These conclusions concern variable systems.

[Upper.md](Upper.md) checks the general theorem's hypotheses and supplies a separate Lean proof for this exact sequence. The matrix generating the trace has square divisible by 5, so a gap of scales is enough to separate all nonzero high sums. With this upper bound the proposed lower reduction would give the exact degree. An oracle that compiles every fixed formula into an ordinary decider can decide sentences, and hence needs at least this degree. No claim is made that the unrestricted graph of multiplication on the original natural numbers is definable.

## 7. Extension to other conjugates away from the unit circle

The following generalization uses the two-sided proof in [Rigidity.md](Rigidity.md). Write $\theta>1$ for a real algebraic integer of degree $d\ge2$ of strictly largest modulus among its conjugates, with no conjugate of modulus one. Consider the nonnegative range of $n\operatorname{Tr}_{K/\mathbb Q}(\theta^n)$ for $K=\mathbb Q(\theta)$. The same proposed two-jump result holds. A tail with a nonconstant polynomial weight at the dominant root can also supply the state as detailed below.

**Lattice and certificate.** Use the integer companion representation and $\lambda$ of Rigidity.md. For the arithmetic implication work in the ring $\mathbb Z[A]$ acting on $\mathbb Z^d$. For $M\in\mathbb Z^d$ the set of matrices carrying $M$ into $D^m\mathbb Z^d$ is an ideal there. The exact calculation in Section 3 applies modulo this ideal, and cancellation of $D^2$ in the vector congruence is valid since $D$ is nonsingular. This avoids treating the image lattice as the maximal order. In Section 5, distinctness in the maximal-order quotient implies distinctness in the matrix quotient since $\lambda(D^e\mathbb Z^d)\subseteq(\theta^q-1)^eO_K$.

Set $e=11d$, $m=e+2$. The packing distance in $d$ dimensions for $q^e$ images is $O_d(q^{-11})$. The kernel separation for $D^u$ is now $\gg_u\chi^{-u q/d}$ with $\chi$ as in Rigidity.md. Apply the integral norm to $\lambda(D^u y)$ for a small nonzero lift $y$, using the eigenvector map extended to real inputs. Each conjugate embedding has size at most $O_u(\|y\|\max(1,|\sigma(\theta)|)^{u q})$. Since $\chi^{1/d}<\theta$, the same tolerances with base $\theta$ have strict margins. The norm of $D^{-u}$ is bounded uniformly in $q$, including on contracting embeddings. All comparison numerators use the $d$ coordinates of $(1,\theta,\ldots,\theta^{d-1})$. Constants in the precision and index bounds may increase with $\theta,d$ but remain fixed. The same amplification and interpolation follow.

**Compiler and access.** In the table proof replace $\gamma/\beta$ by the maximum ratio of the other moduli to $\theta$. For any $\theta>1$, if leading unmatched exponents differ, the lower table's leading term is at most $\theta^{-1}$ times the higher one and the two further tails are $O(\theta^{-g})$ times the higher. If they agree with opposite signs the leading difference is twice the common power. Thus a sufficiently large fixed gap gives the required separation. For a comparison of size parameter $B$, the conjugate norm bound is now $(C(B+1)\theta^B)^{-(d-1)}$ after clearing denominators. A larger fixed precision multiplier suffices. All the compiler arguments concern the eventual positive tail.

More generally take an integer-valued sequence with minimal recurrence $f(X)^h$, where $f$ is the minimal polynomial of $\theta$, $h\ge2$, and the dominant polynomial has positive leading coefficient. A zero-root transient may also be discarded. The ratio tends to $\theta$, so on a sufficiently large tail a fixed rational upper ratio strictly between $\theta$ and $\theta^2$, together with strict increase, identifies the next term by a positive existential condition. Take the cutoff above all exceptional initial values. The first $dh$ shifts form a basis over $\mathbb Q$ of the rational recurrence solution space on that tail: dependence gives a smaller annihilator and the space has dimension $dh$. In particular both $\operatorname{Tr}(\theta^n)$ and $n\operatorname{Tr}(\theta^n)$ are fixed rational linear combinations of those shifts. Clearing denominators costs only additive constraints. This argument assumes an isolated tail of one sequence. It does not identify a hidden branch in an arbitrary union.

**Real quadratic consequence.** For a single sequence with minimal polynomial the square of a real irreducible quadratic and unequal root moduli, the larger modulus exceeds one by integrality of the nonzero norm. Neither root has modulus one. With positive dominant root the range is finite after clipping if its leading coefficient is negative, and the preceding proof applies otherwise. With negative dominant root exactly one parity is eventually positive. The clipped range on that tail is the range of its corresponding progression, with positive dominant root the square of the old one. The two squares are distinct and conjugate, so its minimal polynomial is again an irreducible quadratic squared. The other parity adds only finitely many values. Thus, with the same external inputs, this specific family is decidable for finite ranges and at two jumps for infinite ranges. Equal-modulus real quadratic roots are opposite and belong to the separate [integer-power case](Classification.md).

The original two-sided argument does not automatically extend to neutral conjugates, several dominant phases, or arbitrary clipped unions. [Neutral.md](Neutral.md) treats the first issue by changing both the observations and the arithmetic tests. Consequently this is **not** a classification of all order-four recurrences.
### A separate case with conjugates on the unit circle

[Astra's extension reading, Sections 14–15](astra-extension.txt) gives a different argument for a Salem number $\theta$. In this case the only contracting conjugate is $\theta^{-1}$ and every remaining conjugate other than $\theta$ has modulus one. Here is a direct proof of the required inputs, independent of the two-sided counting theorem. It does not cover the combination of several expanding conjugates and neutral ones.

First there are sufficiently many primitive ideals. For a neutral conjugate $\alpha$ the integral norm of $\theta^n-1$ gives $|1-\alpha^n|\ge\exp(-C n)$ since all the other embeddings have exponential upper bounds. Also
$$
 \sum_{n\le Q}|\log|1-\alpha^n||=o(Q^2).
$$
Indeed, for any fixed $a>0$, indices with $|1-\alpha^n|<e^{-aQ}$ are separated by $\gg_\theta aQ$ for large $Q$, by applying the individual estimate to their differences. They contribute $O_{\theta,a}(Q)$. The rest contribute at most $aQ^2+O(Q)$. Let $a$ decrease to zero. Möbius inversion still gives a total absolute log error $o(Q^2)$ in the cyclotomic estimate: for $n\le\varepsilon Q$ the extra multiplicity $\lfloor Q/n\rfloor$ costs at most $O_\theta(\varepsilon Q^2)$ by the individual bound, and for larger $n$ it is bounded by $1/\varepsilon$. The nonprimitive correction is unchanged. The product of primitive ideals over $(Q/2,Q]$ therefore has log norm $(9/(4\pi^2)+o(1))Q^2\log\theta$. Each term has log norm at most $q\log\theta+O(1)$. In particular more than $Q/100$ are nontrivial.

For a modulus in this range with nontrivial primitive part, take one neutral conjugate per complex pair and form the tuple $\zeta$ of those conjugates. In the compact closure of its integral powers let $b_0$ kill the finite component group. The positive powers of $\zeta^{b_0q}$ are dense in the identity component. Indeed taking the $b_0q$ power maps the closure onto that component, by surjectivity of powering on a connected torus. Thus choose $h=b_0(1+qj)$ so that $|1-\alpha^h|<\epsilon$ at every neutral conjugate.

The required $j$ is at most $\exp(Cq\epsilon^{-C})$ for some fixed $C$. Here are details of the time control. Use fixed integral character coordinates on the connected subtorus, available by an integral basis change on its defining character lattice. A tent of height one supported within the target neighborhood can be chosen with coordinate radius comparable to $\epsilon$, Lipschitz constant $O(1/\epsilon)$ and integral $\gg\epsilon^s$ in dimension $s$. Convolve with a product of Fejér kernels of order $N$. The sup error is $O_s(\log(N+1)/(N\epsilon))$ by integrating distance against each kernel, using its bound $O(\min(N,1/(N t^2)))$ for circular distance $t$. A fixed power of $1/\epsilon$ for $N$ makes the error below a quarter of the integral. The $O_s(N^s)$ Fourier coefficients are bounded by one. Every nonconstant frequency gives a nontrivial algebraic unit $\xi$ on the generator with conjugates at most $\exp(O_\theta(qN))$. The norm of $1-\xi$ implies $|1-\xi|\ge\exp(-O_\theta(qN))$. Summing the geometric average bound $2/(J|1-\xi|)$ over the frequencies proves a hit within the stated bound.

Take $Q=\lceil x^{12}\rceil$, $\epsilon=\theta^{-2B_1 x^2Q}$ and $l$ a sufficiently large constant times $B_1 x^2Q$. For $H_0=\theta^l(\theta^h-1)$ take $M_0$ to be the difference of the two vectors of $d$ consecutive traces starting at $l+h$ and $l$. The trace expansion gives $\|H_0 v-M_0\|\ll_\theta\theta^{-l}+\epsilon$. Left and right eigenvector orthogonality gives $\lambda(M_0)=\lambda(v)\theta^l(\theta^h-1)$. Here $\lambda(v)$ denotes the same algebraic row applied to $v$ over $K$, and it is nonzero. Its prime divisors have bounded residue orders away from $\theta$. At a primitive prime for large $q$, $\theta$ has order $q$ and $h\equiv b_0\not\equiv0\bmod q$. This proves the primitive discrepancy needed by Section 5 with adequate padding.

Finally the inverse matrix bound in Section 4 must be modified: over a neutral coordinate $|1-\alpha^q|^{-1}\le\exp(O_\theta(q))$, so fixed powers still have only exponential cost absorbed in $B_0$. The kernel separation proof uses upper bounds, which are immediate at these coordinates. Fixed-height towers cover all the stated exponents. The rest of the certificate and the state argument are unchanged. This extension has not had a further independent reading.

## 8. The trinomial question

Let $B_{a,b}=\gamma^a+\gamma^b-1$ with $1\le b<a\le Q$. The log norm of the **product** is $(\log5)Q^3/3+O(Q^2)$ by summing $a\log5+O(1)$. The corresponding estimate for the ideal intersection has not been proved here. Nor does a cubic count by itself imply an exponent $1/3$.

There is useful algebra on a kernel point $z$. With $U=A^a,V=A^b$ one has $(U+V)z=z$. But $(U^2+V^2-I)z=-2UVz$, and $UV$ acts invertibly on the kernel. Thus a test that doubles both exponents would force $2z=0$. There is also an obstruction to combining the new moduli with the old period test. If the certificate still requires $A^p z=z$ for some $p\le L$, the relevant annihilator is a divisor of the period ideal $I_p$. More precisely the simultaneous kernel corresponds to the **sum** of the two ideals, which contains $I_p$. Even taking all such mixed tests, the intersection of these sums contains $\bigcap_{p\le L}I_p$. Its log norm is therefore at most $O(L^2)$, regardless of the number of trinomials. This rules out the suggested cubic capacity when $L=O(Q)$ for tests restricted in this way.

The syntax also has a correction. For $b\le(1-\sigma)a$ with fixed $\sigma>0$ the residual can be made exponentially small to any fixed requested linear precision. Write $X=\beta^a$, $Y=1-\beta^b$. Multiply $X-Y$ by $\sum_{j=0}^{k-1} X^{k-1-j}Y^j$ to get $X^k-Y^k$. Its logarithmic correction differs from $ka$ by $O_k(a\beta^{-k(a-b)})$, by differentiation of the finite expression. Take $k$ fixed sufficiently large. This deals with the coefficient problem on that range, leaving the arithmetic issue intact.

[Astra's Propositions 8–9](astra-barrier.txt) give a more general obstruction for universal sparse polynomial identities. In Proposition 9 the exceptional lines must explicitly include a finite number of horizontal lines $b=b_0$ when the specialized remainder vanishes. The displayed form $ma-nb=h$ with $m>0$ alone would miss them. For instance $F(U,V)=V-\gamma$ vanishes for every $a$ at $b=1$. The proof already treats these exceptions separately and the $O_F(Q)$ count is unchanged. Those propositions do not exclude every existential use of trinomials or conditions on only part of a kernel.


## 9. Evidence, limitations and handoff

The [finite checks](check_period.py) run with `python -I -S -B research/two-power-degree/check_period.py` from the repository root. They cover 498 trace and successor recoveries, the ideal lcm through 160, 3,379 exhaustively enumerated small amplification images, 132 first-difference checks at exponent 22, 100 logarithm cases and 227 accepted finite implications. The propagation tests use rational orbits with prescribed integral lifts for both an expanding and a mixed expanding/contracting example, including 20,662 repeated-length comparisons with noninvertible denominators. They also exercise the three-point interpolation and the averaging estimates. These examples test the identities and difficult boundary cases. They do not sample the giant horizon, certify uniformity in the iteration or replace the proofs.

### Earlier certificate with a supplied return set

This intermediate theorem is still in the replay. The stronger [current proof](Quadratic.md) proves the necessary supply condition directly for the orbit version of the test. It does not assert that every full orbit has a primitive-prime witness.

The [replay](lean/README.md) now connects several formerly separate steps for the concrete quadratic. The input of [Extensions.Bridge.certificate_iff](lean/Extensions/Bridge.lean) is a set $S$ of moduli at most $Q$, with $Q\ge1000$ and $100|S|\ge Q$. For each $q\in S$ the following data are still supplied.

* $q\ge2,\ x^2\le q,\ q^4>544 C^{44}$ for $C=5354228880$, with a checked finite coefficient identity for every index below 23.
* An integer pair $M$ with a [residue witness](lean/Extensions/Certificate.lean). In a commutative ring a root $u$ of $X^2-5X+5$ satisfies $u^q=1$, the differences of its first $q$ powers are units for distinct exponents, and $M_2+(u-5)M_1\ne0$. Taking the quotient by the full power of a primitive prime ideal from (6) supplies these data in the written argument. This instantiation is still external to Lean.
* A pair $l<k$ giving $\|(\beta^k-\beta^l)v-M\|$ times the explicit loss $2((2(10^q+1))^{22}-1)$ strictly below a chosen $\tau(q)\le1$. This loss comes from the max-norm bound $\|A\|\le10$. It is at most $2\beta^{66q}$ since $2(10^q+1)\le40^q$ and $40<\beta^3$. For example take $\tau(q)=\beta^{-3B_0x^2q}$ for the completeness parameters. The stronger lower bound on $B_1$ above then suffices for large $x$.

From these data Lean selects three offsets in one interval of length 1000, builds distinct words modulo $D^{22}$, packs their actual inverse images with $q^{11}-1$ bins per coordinate and constructs the nonzero signed scalar and nearby integer vector. The integer vector passes the three nonautomatic lattice congruences. The near-zero residual has norm strictly below $2q^{-11}$. The sign can be normalized by simultaneous negation in the written test. All this leads to the exact certificate for the requested square.

Conversely, [Extensions.Bridge.sound](lean/Extensions/Bridge.lean) uses no density or return assumption. It starts from three **exact lattice readings**. It sees neither the seed nor an annihilating integer. The [lattice proof](lean/Extensions/Lattice.lean) constructs the ideal of polynomials sending $M$ into $D^{24}\mathbb Z^2$ under evaluation at $A$. The logarithm implication descends in this quotient. The [concrete proof](lean/Extensions/Quadratic.lean) checks nonsingularity of $D$ and removes the integer offset of the lift. The resulting integer vector is $C^{44}(p^2-qt)z$ for the small nonzero lift $z$. Its norm is less than one by $p,t\le16q^2$ and the explicit threshold above. Discreteness forces $p^2=qt$, and interpolation yields $x^2=b$. The bounds used here follow from the original size restriction since $\beta^2<16$.

### Current verification boundary

For the specific quadratic the [finite search](lean/Extensions/Fibres.lean) and [program network](lean/Extensions/Networks.lean) now work without a supplied set of returns. [Quadratic §9](Quadratic.md) gives the remaining bridge to the unary language. This includes the actual marker tables, their use at signed offsets, their finite fibres and the uniform production of sentence codes. The [verified upper bound](Upper.md) is a separate theorem. The stronger prime-ideal statement and the generalizations to other fields still have their original proof obligations.

The earlier sufficient word-count results remain interesting distribution questions. This proof instead changes what information the arithmetic requires. We have no proof of exact-line density, of exponential pattern growth or of an across-the-board classification of every linear recurrence.
