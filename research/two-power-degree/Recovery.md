# Recovering consecutive values of a recurrence from its nonnegative range

**Proposed finite-block theorem for review, 16 December 2026.** Willy Nilsson directs this research. Claude Fable suggested studying a rotating example. The [first Astra reading](astra-state-recovery.txt) proposed recovery for a more general pool. Codex found the following alternative for a single nondegenerate sequence while checking [the rotating example](Rotation.md). [Astra's later reading](astra-pool.txt) checked the shortcut and supplied the extension in Section 6. This proof uses a finite coloring of consecutive windows. Its number of colors is independent of the stride one will need. This is a written proposal without Lean verification or human peer review.

## 1. Statement

Let $u_n$ be an integer-valued linear recurrence with monic integral minimal polynomial of degree $d$ and no zero root. Over a splitting field write
$$
 u_n=\sum_{\lambda\in\Lambda}P_\lambda(n)\lambda^n,\qquad
 d=\sum_{\lambda\in\Lambda}(1+\deg P_\lambda).
$$
All displayed polynomials are nonzero. Assume quotients of distinct roots are never roots of unity. Multiplicities are unrestricted. Let $R=\max|\lambda|>1$, let $p$ be the largest polynomial degree at that modulus, and let $E$ be the set attaining both maxima. Put $\xi_\lambda=\lambda/R$ on $E$, let $a_\lambda$ be the leading coefficient there, and write
$$
 F(x)=\sum_{\lambda\in E}a_\lambda x_\lambda,\qquad
 G=\overline{\{\xi^n:n\ge0\}}.
$$
This is a compact subgroup of a torus, and $F$ is real on it. Assume **$F$ is positive somewhere on $G$**. In particular any single genuinely rotating leading pair has this property.

**Proposed theorem.** In additive natural numbers with order and numerals, the sole extra predicate
$$
 P=\{u_n:n\ge0,\ u_n\ge0\}
$$
recovers the signed state $(u_n,\ldots,u_{n+d-1})$ for *all* $n$. More precisely there are fixed integers $L,h,C,Y$ with the following recognition property. Take $L$ members of $P$ with
$$
 Y<y_0<y_1<\cdots<y_{L-1}<C y_0.
$$
Require the recurrence with characteristic polynomial
$$
 f_h(X)=\prod_{\lambda\in\Lambda}(X-\lambda^h)^{1+\deg P_\lambda}
       =\sum_{i=0}^d c_i X^i
$$
on every consecutive window of length $d+1$. Then **every** choice of representing indices $u_{n_j}=y_j$ satisfies $n_j=n_0+jh$. Conversely recognized starts have bounded gaps beyond a fixed initial segment. Neither the order of the original enumeration nor predicates for the other coordinates are given. All tests are fixed linear conditions since $f_h$ is monic integral by Galois invariance. The complete definition can be positive existential with finite auxiliary fibres when signed numbers are represented canonically. No procedure for computing the cutoff from an arbitrary presentation is claimed.

## 2. A finite rigidity lemma

Let $z$ be any complex number with $|z|=R>1$. Let $f$ be any order-$d$ recurrence polynomial with nonzero constant coefficient, whose distinct roots have no torsion quotient. There is a length depending only on $d,R$ such that a nonzero solution on a block of that length, taking values in
$$
 \{0\}\cup\{z^m:m\in\mathbb Z\},
$$
must agree throughout the block with a single geometric progression. Repeated roots and zero internal coefficients of $f$ are allowed.

To prove this, extend the block uniquely to a solution $w$ on the integers, using the two nonzero end coefficients. No $d$ consecutive entries can vanish. In a window starting at $s$ write
$$
 \sum_{i=0}^d c_i w_{s+i}=0.
$$
If the polynomial has internal zero coefficients one must take care. A window on which every weighted summand vanishes could occur even with some nonzero entries. Choose starts with $w_s\ne0$, so $c_0 w_s\ne0$. At each such start the two largest summands in modulus are nonzero and within a factor $d$ by the triangle inequality. Order their slot labels $i<j$, breaking ties deterministically. Record these labels and $w_{s+j}/w_{s+i}=z^a$. For given labels,
$$
 d^{-1}\le |c_j/c_i|\,R^a\le d.
$$
Thus the possible integer exponents lie in an interval of length $2\log_R d$. Its *location* may depend on the coefficients, but its number of integers is at most $1+\lfloor 2\log_R d\rfloor$.

To ensure usable starts for every color class, divide the starts into consecutive groups of $d$. In each group select the first start with nonzero entry and also record its offset in the group. The resulting number of colors is at most
$$
 B=d\binom{d+1}{2}(1+\lfloor 2\log_R d\rfloor).
$$
Let $W$ be a [finite van der Waerden number](https://faculty.sarkara.wwu.edu/VdW.pdf) for $B$ colors and progressions of length $\max(d,2)$. It suffices to take $L=d+dW$. There are $d$ equally spaced selected starts with the same labels and ratio $b$, since the offset agrees too. The solution $w_{s+j}-b w_{s+i}$ of the same recurrence vanishes on this progression of starts. On sampling at a positive integer stride, the distinct characteristic roots remain distinct, and the substitution in each polynomial coefficient is an invertible affine change of variable. Consequently $d$ consecutive zeros in the sampled sequence imply it is identically zero, and linear independence of the sampled polynomial exponentials implies the unsampled solution is zero as well.

Hence $w$ is annihilated both by $f$ and by $X^{j-i}-b$ acting on the shift. The latter polynomial has only simple roots, and at most one distinct root of $f$ can be among them. By Bézout's identity for polynomials the common nonzero solution is a single geometric progression with nonzero ratio. This proves the lemma.

## 3. From arbitrary readings to an arithmetic progression

Use the logarithmic separation argument of [Rotation, Section 3](Rotation.md), based on the [number-field Subspace Theorem](https://arxiv.org/pdf/1008.2340#page=2). For any two different roots, their vectors of logarithmic absolute values at all places differ. Otherwise the quotient would be an algebraic unit of absolute value one at every embedding, hence torsion by Kronecker. Fix the finite set of places containing the infinite places and all finite places needed for the roots. All polynomial factors have logarithmic height $O(\log n)$, after a common denominator is cleared.

It follows that
$$
 |u_n|=R^{n+o(n)}.
$$
Indeed, a vanishing relation on infinitely many indices would split into singleton relations by the distinct local logarithms. For a sequence with $|u_n|\le R^{(1-\epsilon)n}$ use the small-linear-form part of the same argument at the given embedding. The class of a maximal term is a singleton so its coefficient in the total cannot disappear. This gives the contradiction, with the usual local normalization on both sides. The elementary upper bound is polynomial times $R^n$.

Fix $L$ as above. For now fix any stride $h$ and comparison factor $C$. If there are arbitrarily large falsely recognized blocks choose indices for them, with $y_0\to\infty$ and $N=\max_j n_j$. Comparability and growth give $n_j/N\to1$ for every $j$. For each of the finitely many window equations, expand the readings into their root contributions. The normalized logarithmic vector for a summand now depends only on the root. The same separation argument, passing to a subsequence, splits every equation into an exact identity for each root separately. Zero coefficients are omitted. The polynomial factors are eventually nonzero.

Choose a root $z$ with $|z|=R$. For each $j$ take a subsequence on which $n_j-N$ is constant or tends to $-\infty$. Some slot attains $N$ throughout. Divide the $z$-identities by the leading coefficient of $P_z$ times $N^{\deg P_z}z^N$. The limiting vector
$$
 w_j=\lim z^{n_j-N}
$$
solves $f_h$ on the whole block and has at least one entry equal to one. The finite lemma applies. Thus no slot escaped, all the differences have stabilized, and the ratio of successive values is constant. Distinct integral powers of $z$ are distinct. Hence for a fixed integer $k\ne0$ the actual indices are $n_j=n_0+jk$ throughout this subsequence. Strict increase excludes $k=0$.

Now use **all** the split equations. For any root $\lambda$, divide by the leading coefficient of $P_\lambda$ times $n_0^{\deg P_\lambda}\lambda^{n_0}$ and pass to the limit. This works even for small conjugates because the identities are exact and the offsets fixed. We obtain $f_h(\lambda^k)=0$. Thus $\lambda^k=\pi(\lambda)^h$ for a permutation $\pi$ of the distinct roots, by nondegeneracy. Iterating around a cycle containing a root of modulus $R>1$ and taking absolute logarithms gives $|k|=h$.

## 4. Choosing the stride and excluding reversal

Choose an open patch in $G$ with $F$ bounded below by a positive constant there. On a smaller patch this holds for $x,\ x\xi^h,\ldots,x\xi^{(L-1)h}$ whenever $\xi^h$ lies sufficiently near the identity. Fix one positive return $h_0$ to that neighborhood. The coordinates of $\xi^{h_0}$ are pairwise distinct by nondegeneracy. Restrict $\xi^h$ to a smaller open neighborhood of this return with closure still inside the first neighborhood and still having distinct coordinates. Arbitrarily large such $h$ exist by compact rotation. In this smaller neighborhood the Vandermonde matrices on the inverse phases have uniformly bounded inverse. Thus there is $c>0$ such that for every $x\in G$,
$$
 \max_{0\le j<|E|}|F(x\xi^{-jh})|\ge c .
$$
Indeed the vector of coefficients $a_\lambda x_\lambda$ has fixed nonzero norm. Let $A$ bound $|F|$ on $G$.

For $k=-h$ normalize $u_{n_0-jh}$ by $n_0^p R^{n_0}$. Its value is $R^{-jh}(F(\xi^{n_0-jh})+o(1))$ for each fixed $j$. Among the first $|E|$ readings one has absolute normalized size at least $(c/2)R^{-(|E|-1)h}$ for large $n_0$. The next has size at most $(A+1)R^{-|E|h}$. Taking $h$ large in the selected neighborhood makes this incompatible with strictly increasing positive readings.

Choose the same $h$ sufficiently large that on the positive patch the true forward readings strictly increase, by the positive lower bound and finite upper bound for $F$. They obey the comparison condition for a sufficiently large fixed $C$. The starts have bounded gaps because finitely many inverse translates of the patch cover $G$. Section 3 now excludes arbitrarily large false blocks, proving existence of $Y$. The order of choices matters. The color bound fixes $L$ before the return neighborhood and stride are chosen.

## 5. Recovering the state and the scope of the result

The map from $d$ consecutive signed values to $d$ values at stride $h$ is rational linear by the integral recurrence. It is injective by the same sampled-root argument as in Section 2, hence rationally invertible. Clear denominators. A finite disjunction of ordinary forward shifts of the recovered states now covers every sufficiently large index by bounded gaps. Add the finitely many missing initial states by numerals. Conversely the range is the nonnegative projection of the first coordinate. Use canonical signed coordinates, for example disjoint sign cases and a magnitude with only one allowed sign for zero. For any fixed output state each possible shift back gives at most one initial state by invertibility of the recurrence, which then determines the entire observed block. Fixed linear auxiliary calculations can likewise be made unique. This gives finite fibres without a variable index operation.

The proof applies to a single sequence with nondegenerate roots, including polynomial coefficients at a root of unity when the hypotheses hold. A zero-root transient can be treated by removing finitely many initial terms, increasing the cutoff past their values and adding back the appropriate states. Sections 1–5 have used a single source. The next section treats unions with different source polynomials. An infinite clipped range with no open positive leading patch also lies outside the argument. Compare [Thin.md](Thin.md). Recovering synchronized values alone does not classify the theory of those values.


## 6. Separating a chosen branch in a pool of exponential ranges

Here we integrate [Astra's pool argument](astra-pool.txt), with the corrected window selection in Section 2. That selection is necessary for the proof as given. For example $f=X^3-2X+1$ has nonzero ends, nondegenerate roots $1,(-1\pm\sqrt5)/2$, and a valid block $(0,0,1,0)$ with **no** nonzero weighted summand. The extra factor $d$ in the number of colors avoids this issue.

Suppose the observed set contains the nonnegative range of the target $u$ from Section 1. Allow any additional nonnegative values drawn from a fixed finite set and the ranges of finitely many integer recurrences $v_b$ with nonzero nondegenerate roots and respective spectral radii $S_b>1$. The contaminating branches need no positivity assumption. Include $u$ in the list. We claim the same finite-fibre state recovery after adding congruences and a direction test. The bare test would accept, for example, a second orbit $3\cdot 2^n$ when testing powers of two.

### Reducing all false readings to finitely many possible orbits

Let $A$ be the invertible-over-$\mathbb Q$ integral state shift for the target, with $x_n=A^n x_0$ the column of $d$ consecutive readings, and $T_h$ the map taking the first coordinates at steps $0,h,\ldots,(d-1)h$. In addition to the linear tests require an integral reconstructed state $w$ with $T_h w$ the first $d$ observed entries.

Choose $M$ at least $d+\max_b\operatorname{ord}(v_b)$ and at least the Section 2 lengths for degree $d$ and each $S_b$. Take a block long enough that coloring by the finitely many representing branches gives a progression of $M$ slots $s+tj$ from one branch $v$, by van der Waerden. Choose the stride and comparison factor for this longer block just as in Section 4. In any sequence of counterexamples tending to infinity we can fix the colors, progression and branch on a subsequence. The selected entries satisfy the target recurrence at stride $ht$ because the whole block agrees with the readings from $w$.

Apply Section 3 with the **source** $v$ and the **tested** polynomial $f_{ht}$. The proof up to and including the arithmetic progression of indices uses no equality of characteristic polynomials. Hence the selected values are $v(m+kj)$ with fixed $k\ne0$, and each source root $\mu$ has $\mu^k$ among the tested roots. Only finitely many $k$ can occur, as a source root of modulus $S_b>1$ fixes $k$ once its image is specified. Equality of these two sequences on $M$ consecutive values of $j$ extends in both directions. Their difference has a recurrence of order at most $d+\operatorname{ord}(v)$ with nonzero ends.

Write $m=r+ka$ with $0\le r<|k|$, allowing $a$ of either sign. Evaluating the extended identity starting at $j=-a$ gives
$$
 T_{ht} A^{hs} A^{-hta} w =
 (v(r),v(r+k),\ldots,v(r+(d-1)k))^{\mathsf T}.
$$
The right side is a fixed rational vector using the bilateral extension of $v$. Both matrices on the left before $A^{-hta}$ are invertible. Thus, except below a cutoff, all possible $w$ belong to finitely many two-sided rational orbits of $A$. Otherwise a sequence outside their union would give the contradiction just proved. No identification of the other slots is necessary.

### A fixed congruence separates any foreign orbit

For $z\in\mathbb Q^d\setminus A^{\mathbb Z}x_0$, take a common denominator $D$ and an integral-algebraic left eigenfunctional $\ell$ for an eigenvalue $\alpha$ with $|\alpha|>1$. We have $\ell(x_0)\ne0$ because the minimal order makes $x_0$ cyclic. Let $Z=\ell(Dz)$ and $X=\ell(Dx_0)$. There is at most one $a\in\mathbb Z$ with $Z=\alpha^a X$. If it exists choose a prime $q$ coprime to $\det A$ separating $Dz$ and $A^a Dx_0$ modulo $q$, possible by inequality over the rationals. Otherwise any prime coprime to the determinant suffices.

Take arbitrarily large multiples $N$ of the order of $A\bmod q$ for which every unit-circle conjugate of $\alpha$ raised to $N$ stays away from one. To see existence, return simultaneously near their values at that order, none of which equal one. This uses compact rotation, and no conjugate is torsion. In a field containing the data let
$$
 C_N=|\operatorname{Norm}(\alpha^N-1)|,\qquad
 \log C_N=cN+O(1),\qquad c=\sum_\sigma\log^+|\sigma(\alpha)|>0 .
$$
If an integral $A^jz$ is congruent to $A^n x_0$ modulo $q C_N$, applying $D\ell$ gives $Z\equiv\alpha^{n-j}X$ modulo $(\alpha^N-1)$. Indeed $C_N$ belongs to that ideal, and negative powers are handled by clearing them before reduction and using invertibility of $\alpha$ modulo the ideal. Reduce the exponent to $a'$ with $|a'|\le N/2$. Multiply by $\alpha^{-a'}$ if $a'<0$. The algebraic integer difference has norm at most $\exp(cN/2+O(1))$ by bounding each embedding. A nonzero difference would have norm at least $C_N$, impossible for large $N$. Thus $a'=a$ exists. But modulo $q$, invertibility and the chosen order give $Dz\equiv A^a Dx_0$, a contradiction.

Take the product of such moduli for the finitely many foreign orbits. Require membership of $w$ modulo that product in the finite set of residues of $A^n x_0$ for $n\ge0$. This is a fixed finite disjunction and leaves only $A^{\mathbb Z}x_0$.

### Discarding the negative tail

Use $\|A^Q w\|_\infty>K\|w\|_\infty$ for fixed positive integers $K,Q$. The consecutive-state Vandermonde gives
$$
 \|A^nx_0\|_\infty\asymp n^pR^n,\qquad
 \|A^{-n}x_0\|_\infty\asymp n^{p_-}\rho^{-n}
$$
as $n\to\infty$, with $\rho$ the minimum root modulus and $p_-$ the maximum degree there. These estimates follow by the same uniform lower bound on a block of leading phases as in Section 4, using step one in each direction. If $\rho>1$ the negative tail contains no integral states. Otherwise the ratio on that tail is eventually bounded by a fixed constant times $\rho^Q$ for any fixed $Q$, with the constant independent of $Q$. Pick $K$ larger than that constant and $Q$ so large that the positive tail passes. Exclude remaining finite exceptions by the lower cutoff on $y_0$. The true starts still have bounded gaps. The same finite-fibre proof applies, using canonical quotients and remainders for congruences.

This extension allows exponential contamination even when an added branch only rarely contributes positive observations. It does not cover arbitrary added polynomial ranges. Allowing the identity sequence as a contaminant, for example, could make the whole predicate $\mathbb N$, which cannot define even the powers of two by Presburger semilinearity.

## 7. Diagnostics

[The joint test script](check_rotation.py) includes the zero-coefficient obstruction, 40 groups of corrected starts, 800 mixed-orbit examples with powers of two and their triples separated modulo seven, and 182 tests of the direction guard for an integral bilateral Fibonacci orbit. These examples test mechanisms and exhibit the failures of simpler proposed tests. They do not prove the uniform length, the height argument or the orbit-separation theorem.
