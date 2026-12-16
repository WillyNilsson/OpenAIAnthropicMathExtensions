# Can we leave the neutral coordinates coarse?

**Proposed theorem for scrutiny, 16 December 2026.** Willy Nilsson directs this research. Claude Fable asked whether the period certificate needs fine resolution in neutral coordinates. Codex developed the projected counting, simultaneous packing, adjacent-modulus selection and two-row tests below. GPT-6.3 Astra [reviewed the argument](astra-neutral.txt), simplified the congruence step and identified a uniformity obligation for the compiler. Selected algebraic and counting steps have Lean proofs with explicit hypotheses. This is not an end-to-end formalization or a human review.

## 1. Statement

Let $\beta>1$ be a real algebraic integer strictly larger in modulus than every other conjugate. Write $d=[\mathbb Q(\beta):\mathbb Q]$. Consider the nonnegative range
$$
 P_\beta=\{n\operatorname{Tr}(\beta^n):n\ge0\}\cap\mathbb N.
$$
Over additive natural numbers with order and numerals, the proposed Turing degree of first-order truth is $0''$. Every fixed formula has an ordinary decider and compiling them has the same degree as truth. The new lower argument includes the case of **several expanding conjugates and conjugates on the unit circle at once**. For integer bases use the [integer-base result](../frontier/decision/v8/fixed-query-v8.tex). Below $d\ge2$.

The lower proof uses the [arithmetic system compiler and single-fold input](Period.md) with one change in the logical language. The tests now permit internally quantified variables under negation. We do **not** deduce positive existential infinitude hardness from this new argument. The separate [general upper theorem, Theorem 1.2](../frontier/decision/v8/fixed-query-v8.tex) covers the recurrence since its repeating roots are all nontorsion. This is a written input here. The specialized [Lean upper proof](Upper.md) concerns only the earlier quadratic.

Use the notation of [Rigidity.md](Rigidity.md) for $v,A,\lambda,\mathcal L,B,f_i,g_i,a_i,\chi$ and the primitive ideals $J_q$. A coordinate is hyperbolic if its conjugate has modulus different from one. The others are neutral. A conjugate on the unit circle cannot be torsion since $\beta>1$.

## 2. A projected discrepancy theorem

Use the conclusion of Rigidity §1 with just the following replacement in (1),
$$
 \max_{\sigma\ {\rm hyperbolic}} |(g_k-g_l)_\sigma|
       <\beta^{-B_1 x^2 Q},\qquad a_k-a_l\notin J_q.                  \tag{1}
$$
In the neutral coordinates we have only the automatic bound $2F$. Here $B_1$ is any fixed positive constant. The same horizon $R$, common index interval and positive proportion of moduli work with adjusted fixed constants.

**Ideal size.** For a neutral conjugate $\alpha$ we have $\log|1-\alpha^n|\ge-O(n)$ by the nonzero integral norm. The sum of the absolute logarithms through $Q$ is $o(Q^2)$. Indeed for fixed small $b>0$, any two indices with $|1-\alpha^n|<e^{-bQ}$ differ by at least a constant times $bQ$ by applying that norm bound to their difference. There are $O_b(1)$ such indices. The other absolute logs are at most $bQ+O(1)$. Now let $b$ decrease. Möbius inversion weights each absolute log at most $\lfloor Q/n\rfloor$ times. For $n\le\epsilon Q$ the individual estimate costs $O(\epsilon Q^2)$ in total, and the remaining weight is at most $1/\epsilon$. Thus
$$
 \sum_{q\le Q}|\log N J_q-\phi_{\rm E}(q)\log\chi|=o(Q^2),
$$
including the $O(1+\log q)$ loss per modulus already proved in Rigidity §2. This suffices for **every** subset of the half-range missing at most $Q/100$ moduli. No pointwise bounded error at neutral conjugates is needed.

**Cells.** Count cells directly on the hyperbolic projection of $g_i$ in fixed real embedding coordinates. Use a mesh $\beta^{-t}/4$ on each real axis, with two axes per complex place. The complex diameter per coordinate is then less than $\beta^{-t}$. Neutral axes are omitted. The full vectors still stay in a fixed bounded set. At a bad scale each occupied projected label determines one residue class modulo the product ideal as before. No neutral information enters that implication. The displacement bound in Rigidity (2) uses $\max(1,|\sigma(\beta)|)$ and therefore remains valid at every place.

For two occurrences with the same endpoint labels and fixed half-length $h$, equality of the full displacement gives the transported difference $w=B^h\Delta g_{-h}=B^{-h}\Delta g_h$. On hyperbolic axes $w=O(\beta^{-2t})$, and on neutral axes $w=O(1)$. The half-displacement correction in Rigidity §3 is bounded at **all** embeddings, hence lies in a fixed finite set of algebraic integers. Relative to one reference occurrence, fixing that correction leaves projected diameter $O(\beta^{-2t})$. This gives boundedly many projected middle cells. The explicit $6^d$ constant for the previous full-coordinate grid is unnecessary here.

**Rich positions.** All denominator-cleared comparisons in Rigidity §4 are still valid. At a neutral place the *numerators and denominators* of the displayed fractions are bounded even though their quotient need not be. At a nonexceptional rich site use the earlier endpoint on contracting coordinates and the later endpoint on expanding coordinates, obtaining the same $O(\beta^{-2t})$ bound on the hyperbolic projection of $\iota(\rho_a)+g_i$. Thus one label accounts for boundedly many projected cells. The possible rotating term mentioned by Fable does not enter the count.

Rigidity §§5–7 now run with these projected cells. In particular at the initial scale two indices in the same projected cell give the forbidden congruence, and the norm estimate uses bounded rounding errors on **all** nondominant coordinates, including the neutral ones. The final crude grid bound only decreases. This proves (1) by the same iteration.

## 3. Simultaneous packing and the selection of moduli

Use $e=40d,\ m=e+2$. Let $D=A^q-I$. For a pair in (1), put $M_0=m_k-m_l$ and $E_0=(\beta^k-\beta^l)v-M_0$. For each of the $q^e$ tuples of digits $0\le i_j<q$ form
$$
 F_{\mathbf i}(A)=\sum_{j=0}^{e-1}D^j A^{i_j}.
$$
By [Period §5](Period.md) the points $D^{-e}F_{\mathbf i}(A)M_0\bmod\mathbb Z^d$ are distinct. At a prime of exact order $q$ witnessing (1), the first differing digit contributes a unit times the corresponding power of $\beta^q-1$. Later digits have strictly higher valuation. This works even if the image of the lattice is not the maximal order.

Alongside these torus points record the neutral components of $F_{\mathbf i}(B)\mathcal L E_0$ in real coordinates. They are bounded by a fixed constant since $|\alpha|=1$ and $|\alpha^q-1|\le2$. The combined dimension is at most $2d$. Partition the bounded box of representatives into fewer than $q^e$ boxes of side $O(q^{-20})$. Subtract two entries of a common box and choose a common sign to make
$$
 H=\pm(F_{\mathbf i}(\beta)-F_{\mathbf i'}(\beta))(\beta^k-\beta^l)>0,
 \qquad M=\pm(F_{\mathbf i}(A)-F_{\mathbf i'}(A))M_0 .
$$
The first factor cannot vanish by distinctness and the minimal polynomial. Put $X=Hv=M+E$. We have simultaneously
$$
 0<\|D^{-e}M\|_{\mathbb T^d}\ll q^{-20},\qquad
 |(\mathcal L E)_\sigma|\ll
 \begin{cases}
 q^{-20}&\text{neutral},\\
 \beta^{-B_1 x^2 Q+e q}&\text{hyperbolic}.
 \end{cases}                                                     \tag{2}
$$
Here and below the torus distance is the maximum of the component distances to integers. A fixed number of signed powers with support in $[l,k+eq]$ suffices for $H$.

Take a fixed integer $J=1000(d+3)^2$. Choose $\delta>0$ with $2\delta<|1-\alpha^s|$ for each neutral $\alpha$ and $1\le s<J$. Call $q$ good if $|1-\alpha^q|\ge\delta$ at all neutral places. There are at most $d$ bad moduli in **any** interval of $J$ consecutive integers, by subtracting two close powers. With no neutral places this condition is empty. The $Q/100$ successful moduli from (1) yield a block of $J$ consecutive integers containing at least $d+3$ good successful moduli. Otherwise partitioning the half-range into such blocks (with a final partial block) would give at most $(2d+2)(Q/(2J)+2)<Q/100$ successes for large $Q$.

The formula requests $d+3$ distinct offsets from one such block, via a fixed finite disjunction. Whatever the witnesses, at least three are good. The definition of goodness itself never has to appear in the formula.

## 4. A certificate using forward shifts

For positive $p,q,t$ put $S=p+q+t$, take $\beta^\ell\le q<\beta^{\ell+1}$, and impose $p,t<\beta^{2(\ell+1)}$ as in Period §3. Choose
$$
 h=9(\ell+1),\quad \tau=\beta^{-h}\asymp q^{-9},\quad
 C_0>e,\quad T=C_1 S .
$$
Here $C_0,C_1$ are fixed integers, $C_1$ sufficiently large. Choose a small rational $c>0$ with $4c(1+\|A\|_\infty)<1$. Use the fixed polynomials $N$ of Period (4) at the current $e,m$, replacing $d,P,T$ there by $A^q-I,A^p-I,A^t-I$. For each set
$$
 Z_N=D^{-m}N(A)X,\qquad Z=D^{-e}X .
$$
By $Av=\beta v$ each coordinate is a sparse real numerator divided by a fixed power of $\beta^q-1$. Test the following, with the negligible rounding correction of Section 5.

1. For $Y=X$ and for each $Y=Z_N$, require distance to $\mathbb Z^d$ below $\tau$ at **every** $A^jY$ with $0\le j\le T$.
2. Require distance below $\tau$ for $Z$ at time zero only.
3. Require distance above $c$ for $A^jZ$ at **some** $0\le j\le C_0q$.

For soundness allow true distances $<2\tau$ and $>c/2$, respectively. For completeness $<\tau/2$ and $>2c$ suffice.

**Why the congruences are exact.** Write $A^jY=M_j+E_j$ with nearest integer vector $M_j$. In the first test, $\|M_{j+1}-AM_j\|_\infty\le 2(1+\|A\|_\infty)\tau<1$. Thus $M_j=A^jM_0$. The initial errors are $O(\tau)$ on nonexpanding coordinates and $O(\tau|\sigma(\beta)|^{-T})$ on expanding ones. Use $M,E$ for the lift and error of $X$ and $U_N,E_N$ for those of $Z_N$. Then
$$
 D^m U_N-N(A) M=N(A)E-D^m E_N.
$$
The right side is $O(\tau)$ on nonexpanding coordinates and at most $O(\tau\exp(C_2 S)|\sigma(\beta)|^{-T})$ on expanding ones. Take $C_1$ large enough for each expanding conjugate. Applying the fixed inverse embedding matrix shows the integer left side is zero. This argument works even for a bad modulus.

**Why the lift is nonzero.** At a good modulus $D^{-e}$ is uniformly bounded in all embeddings. Hence $A^j(Z-D^{-e}M)=D^{-e}A^j E=O_\delta(\tau)$ for $0\le j\le C_0q$, taking $C_1\ge C_0$. The last two tests give a nonzero torus point $z=D^{-e}M\bmod\mathbb Z^d$ of size $O(q^{-9})$. Its additive order is $\gg q^9$. In the ring $\mathbb Z[A]$ modulo the ideal of elements sending $M$ into $D^m\mathbb Z^d$, the first test supplies the monomials and logarithmic equality of Period (4). The [checked logarithm implication](lean/Extensions/Period.lean) gives $C^{2e}(p^2-qt)D^2M\in D^m\mathbb Z^d$ with $C=\operatorname{lcm}(1,\ldots,m-1)$. Cancel $D^2$ over the rationals. Thus $C^{2e}(p^2-qt)$ annihilates $z$ and is $O(q^4)$, forcing $p^2=qt$.

**Escape lemma.** Every nonzero torus point killed by $D^e$ has distance $>3c$ from zero after some $0\le j\le C_0q$. Otherwise its small lifts propagate exactly by the same integer argument. The initial centered lift $b$ satisfies $|(\mathcal L b)_\sigma|\ll|\sigma(\beta)|^{-C_0q}$ on expanding axes and is bounded elsewhere. But $D^e b$ is a nonzero integer vector, so $\lambda(D^e b)$ has integral norm of magnitude at least one, whereas the product over embeddings is $O(\chi^{(e-C_0)q})$. This is impossible for large $q$.

**Completeness.** At good successful moduli take $p=xq,t=x^2 q$ and use (2). The converse in Period §3 gives the exact congruences. At nonexpanding embeddings $D^{-m}N(A)$ is bounded for good $q$. On expanding ones all growth in the tests through $T$ is at most exponential in $S\le3x^2Q$. Choose $B_1$ sufficiently large after the preceding constants. This proves both smallness tests with the required margins. The escape lemma for (2) gives the third. The lower cutoff on $q$ in the actual formula is a sufficiently large fixed numeral.

## 5. Expressing every shift with two bounded rows

The tests run through intervals of unbounded length. We need fixed first-order syntax. One cannot simply translate a list of $T$ individual comparisons. We give the additional compiler argument here.

**A scalar interval test.** Handle zero numerators by exact equality and otherwise use the absolute value. Apply the flattening operation in [Period §4](Period.md) to a coordinate of the unshifted vector, writing it as $Y/B$ with
$$
 B=\sum_i b_i\beta^{s_i}>0,\qquad
 \dot B=\sum_i b_i s_i\beta^{s_i},\qquad
 \dot B/B=a_0 q+\epsilon_q,\qquad
 |\epsilon_q|=O(q\beta^{-N_0q})=o(\tau).
$$
Here $a_0$ is a fixed integer and $N_0$ a sufficiently large fixed truncation. For $X$ use $B=1,\dot B=0$. All exponents of $Y,B$ are fixed finite sums of outer offsets. A shift by $j$ multiplies the scalar by $\beta^j$ since the unrounded vectors lie on the $\beta$ eigenline.

At two internally quantified offsets $w,u$ use
$$
 \Delta(w,u)=
 \frac{\beta^uY-\sum_i b_i(w+s_i)\beta^{w+s_i}}{\beta^w B}
 =\beta^{u-w}Y/B-w-a_0 q-\epsilon_q .
$$
For smallness over lengths $0\le j\le L$ forbid
$$
 h\le w\le W,\qquad w\le u\le w+L,\qquad
 \tau\le\Delta(w,u)\le1-\tau .                                   \tag{3}
$$
Use $L=T$ for the long tests and $L=0$ for the initial test on $Z$. An offending shift gives $w=\lfloor\beta^jY/B-a_0 q-\epsilon_q\rfloor$ and $u=w+j$. Conversely any offending pair gives $j=u-w$. The integer $a_0q$ does not change the distance. For escape demand an analogous pair with $c<\Delta(w,u)<1-c$ and $L=C_0q$ in at least one coordinate. The tolerances of Section 4 absorb $\epsilon_q$.

**Ceilings.** Let $K_{\max}$ be the maximum support exponent in the fixed sparse format for $H$. For every nonzero scalar impose
$$
 \beta^{C_3 S}<Y/B<\beta^{K_{\max}+C_4 S}
$$
for suitably large fixed constants with $C_4>C_3>0$. These are sparse power comparisons. The lower bound holds on the constructed witnesses by the minimum support restriction of Period §4, the fixed-format bound for nonzero sparse sums, and the algebraic norm bound for nonzero $N(\beta)$. All such constants are fixed before the return precision $B_1$ is chosen. The upper bound follows from the format. Set $W=\lfloor\beta^{K_{\max}+C_5 S}\rfloor$ with $C_5>C_4+C_1+C_0+1$. The floor can be imposed by the comparisons of Period §6. The needed floor witnesses are in $[h,W]$ for sufficiently large $q$. The support exponents are still capped by the same three iterated exponential floors in the square input. Each new quantity is bounded for any fixed outer offset solution.

**Uniformity lemma for the offset dictionary.** Use the dictionary of [Period §6](Period.md) for all *outer* offsets in the arithmetic system simultaneously. Include the $s_i$, the exponents in $Y$, $h,W,L$ and every required fixed sum. The two rows quantified inside (3) do not require new marker pairs. Fix the size $B_*$ by equality to a sufficiently large fixed multiple of one plus the sum of all actual outer offsets, including $W,T,C_0 q$ for every test. Thus every internal exponent needed for a candidate is bounded by $B_*$. Put $R_c=H_0(B_*+1)$ with the same fixed large multiplier convention. Precision padding does not enter the sum. At the anchor row $a$, use the coarse table, sharp residual, first-marker lower bound $k_1\ge10R_c$, consecutive-gap caps and upper cap of Period §6. The following three properties hold for **every** accepted outer dictionary.

1. For each required forward offset $r\le B_*$, the row at $a+r$ admits the same translated table. The sharp estimate gives $\eta=a-\sum c_i\beta^{k_i}=O(\beta^{-2R_c})$. The residual at the new row after normalizing by $\beta^{a+r}$ is $r+\eta+O(a\rho^a)$ for some fixed $\rho<1$ since $a\gg\beta^{k_1}$ and $k_{\max}=O(\log a)$ for the marker list. This is inside the coarse tolerance, of order $\beta^{k_1}$. The shifted row satisfies the forward guard $a\le a+r\le a+k_1$. Only the coarse tests are applied at such rows.
2. Any other admissible table at a guarded forward row has the same relative marker list. This is the separated-exponent comparison in Period §6. The highest unmatched exponent dominates both tails after exact cancellations, as well as both small coarse errors and the shift of the row index. Its exponent is at least both first exponents because both lists have the same size. This also applies if a putative internal choice is made before the offset inequalities have been enforced.
3. On the allowed range of $w,u$, all decoded comparison exponents are at most $B_*$. After clearing fixed denominators, the magnitude of any nonzero intended comparison is at least $(C'(B_*+1)\beta^{B_*})^{-(d-1)}$ by the conjugate norm. The anchor error is $O(\beta^{B_*-2R_c})$, and the errors of other conjugates are smaller still. The threshold at row $a-R_c$ therefore separates negative, zero and positive signs uniformly for all candidates. This argument bounds decoded exponents. It never bounds a hidden absolute marker index by $B_*$.

To implement a displacement by an outer offset $r$, identify the second marker of its pair at one guarded row with the first at another row shifted by the fixed gap $g$. They agree exactly when the rows differ by $r$. This supplies $w+s_i$, $u+$ each numerator exponent, $w+L$, and the backward shifts $w+s_i-h$ used after clearing the denominator against $\tau$. The latter are nonnegative because $w\ge h$. The bounds on rows use order in the recovered tail. No operation adds two arbitrary internal offsets. In particular **the difference $u-w$ is never requested as another coordinate**.

The internal test has the form of a negated existential quantifier over rows, their local tables, the links, and the bad comparison. Totality prevents a genuine bad pair from being lost. Uniqueness, the row bounds and uniform precision exclude false bad pairs. The [Lean guard lemmas](lean/Extensions/Guard.lean) check this logical implication given the representation assumptions and the floor-witness equivalence. Establishing those assumptions for the actual marker tables remains written mathematics.

## 6. Interpolation and final reduction

For a square input $x$ and proposed answer $b$, use a single choice of $y,p_0,t_0$. At each of the $d+3$ distinct offsets $i$ from Section 3, test
$$
 q=y+i,\qquad p=p_0+ix,\qquad t=t_0+ib .
$$
Only fixed multiples occur. At three good offsets we have $(p_0+ix)^2=(y+i)(t_0+ib)$, giving $b=x^2$ by [three-point interpolation](lean/Extensions/Period.lean). Conversely take $p_0=xy,t_0=x^2 y$ in the existence proof and use the good successful moduli. All size constraints hold on this choice. Small inputs are handled by a finite table. Restore all outer bounds and the finite-fibre padding of Period §6, excluding the locally bound variables of (3) from the free tuple.

For the single predicate, its listed values are eventually positive, strictly increasing and have ratio tending to $\beta$. A ratio cutoff strictly between $\beta$ and $\beta^2$ identifies successive tail readings. The rational space of the recurrence has the shifted readings as a basis, supplying the ordinary and weighted traces as in Period §7. This uses only strict dominance.

Use the square gates to implement multiplication by polarization. In the infinitude reduction of Period §6 use the same single-fold representation input and compile all gates in one dictionary. Each full arithmetic solution has finitely many nonempty **outer** realizations. Distinct offset tuples decode distinctly. All local forbidden-pair variables stay bound inside the test. Asking whether the resulting outer tuples are unbounded gives a first-order reduction of infinitude. Neither local smallness over all shifts nor this reduction is asserted to be positive existential. The [Astra reading](astra-neutral.txt) suggests additional routes around the external input. They are unnecessary for this claim and are not assumed here.

For a fixed-structure exact degree the remaining ingredients are the written general upper argument, the single-fold input and the lower construction above. The proof does not identify a general recovery rule for sequences whose leading term is positive only after a lower-order correction. The [curved-target result](Curves.md) concerns those sparse observations separately.

## 7. A transfer to hidden factors

This proposal combines with [the finite-color recovery theorem](Recovery.md) in a way that avoids having to test the visibility of the particular repeated factor. Consider a finite pool of monic integral recurrences with no repeated roots of unity. After splitting by a fixed stride and absorbing finite exceptions, suppose every unbounded branch is nondegenerate with spectral radius greater than one. Bounded periodic branches just contribute finite sets. Suppose at least one branch has a positive leading patch and its minimal polynomial contains the square of an irreducible factor with a real, strictly largest-in-modulus root $\lambda$, $|\lambda|>1$. This factor **need not supply the largest growth rate of the branch**.

Recover that branch's full signed state by Recovery §6. The rational linear span of its shifts comprises all rational solutions of its minimal recurrence by independence and dimension. It contains $n\operatorname{Tr}(\lambda^n)$. Project to its nonnegative values. If $\lambda>0$ this gives the predicate of Section 1. If $\lambda<0$ the positive tail comes precisely from the even indices, yielding $2j\operatorname{Tr}((\lambda^2)^j)$. The square generates the same field since no other conjugate is $-\lambda$. Remove the factor two by addition. Finite changes are immaterial for the fixed degree. Thus under the stated written inputs we get the same two-jump lower bound. The upper theorem applies to the whole finite family and hence its union. For a repeated integer root use the original integer-base result. This deduction does not claim decidability of finding all exceptions, and it does not treat the absence of a positive patch on every branch.

## 8. Concrete mixed example and diagnostics

Take $g(y)=y(y-3)(y-5)+1$. This monic cubic has no rational root and has a root in each of $(-1,0),(3,4),(4,5)$. Thus
$$
 X^3g(X+X^{-1})=X^6-8X^5+18X^4-15X^3+18X^2-8X+1
$$
has two expanding real roots, their reciprocals and a neutral pair. It is irreducible. Over the totally real cubic field the discriminant $y^2-4$ is negative at one real embedding and hence cannot be a square. Thus adjoining a root of $X^2-yX+1$ doubles the degree. Take the largest real root for $\beta$.

Run `python3 -I -S -B research/two-power-degree/check_neutral.py`. The [diagnostics](check_neutral.py) compute exact rational inverse lifts with $e=240$, $q=2,\ldots,12$, applied to six basis vectors and shifted by $eq/2$ before testing. They verify the kernel condition independently and test the escape threshold $3/1000$. All 66 points are nonzero. Across them there are 37,591 small initial shifts and the latest first escape occurs at shift 1,315. The script also compares 1,152 bounded-row tests with direct fractional-part tests using rational model readings and exact endpoint comparisons. This checks finite instances of the mechanisms. It does not evaluate the compiler at its enormous existence horizon.
