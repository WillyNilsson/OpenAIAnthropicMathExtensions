# Several sets of powers, oscillation, and polynomial weights

**Proposed extension for review · 15 December 2026**

Willy Nilsson posed the classification question. Claude Fable suggested the one-jump conjecture for several bases and an oscillatory analogue, and suggested differencing polynomial weights. Codex developed the multiscale argument and case analysis below. GPT-6.3 Astra independently recorded the weighted corollary in its [strategy note, Theorem 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/8b40caed5cd6a44be897160efbd5b461b7e9265b/research/astra-fixed/notes/challenge-0101.txt). This is a written proposal. No independent proof review, Lean certification of this extension or priority determination has been completed.

## 1. Claims and limits

Use additive natural numbers with $0,1,<$ and separately named unary range predicates. Take only the nonnegative values of an integer sequence. A jump is a Turing jump. Write $K$ for ordinary halting. In the [two-power argument](README.md), Sections 2, 6 and 7 give a logical reduction from recurrent finite diagrams. We retain those sections. We replace its one-variable derivative estimate and the polylogarithmic bound on the search horizon.

**Proposed theorem A.** For any finite family of full sets of integer powers with bases at least two, the theory and the task of compiling formulas into ordinary decision procedures have degree zero if all bases are multiplicatively dependent in pairs, and degree exactly one jump otherwise. Every fixed query has a polynomial-time decider in binary input length. The proof of the Turing bound uses classical, possibly ineffective arithmetic estimates. It is uniform in the finite list of bases. Section 9 treats a stronger nonadaptive version separately.

**Proposed theorem B.** The one-jump upper bound holds also for the following explicitly presented family of integer sequences, allowing different growth rates for different predicates. Finite initial changes and ultimately periodic rational summands are permitted. After splitting into finitely many arithmetic progressions, each nonconstant branch has the form

$$
 F_s(n)=q_s+\sum_{j\in J_s} c_{sj}\gamma_j^{e_{sj}n},
 \qquad |\gamma_j|^{e_{sj}}=\rho_s>1\quad(j\in J_s).
$$

Here $q_s$ is rational, $c_{sj}$ are fixed nonzero algebraic numbers, the $\gamma_j$ are algebraic integers in a fixed complex embedding with modulus greater than one, and $e_{sj}$ are positive integers. Require distinct generators to be **pairwise multiplicatively independent modulo roots of unity**. Equivalently, no positive powers of distinct generators differ by a root-of-unity factor. The same generator may occur in multiple branches. We assume integer-valued branches. A finite union of branch ranges is definable from the separately named predicates.

For a finite family of simple exponential sums with all growing terms on one circle per branch, multiplicatively dependent bases can be consolidated. Choose a representative per dependence class. For each member some positive power is a positive integral power of the representative, after killing a root of unity. Split indices using a common multiple of these exponents, absorb fixed offsets into coefficients and combine identical terms. Such relations for fixed algebraic numbers are decidable, for instance by the place-vector procedure explained in Section 9. For the upper bound with a halting oracle, existence of a positive-power equality is already a c.e. question, and only finitely many pairs need be considered. Bounded periodic terms become constants on a refinement.

In particular, for a genuine second-order integer recurrence with nonreal conjugate roots whose ratio is not a root of unity, the nonnegative range has theory and compiler of **exactly one jump**. The common modulus is greater than one by integrality and Kronecker's theorem. For the lower bound use the simulation of counter machines in [Karimov, Nieuwveld and Ouaknine, Theorem 7 and Sections 3–5](https://arxiv.org/pdf/2609.20415). It effectively converts a machine to a sentence asking for a finite halting trace, so it supplies halting hardness. An example is $(2+i)^n+(2-i)^n$ with initial values $2,4$ and recurrence $u_{n+2}=4u_{n+1}-5u_n$. The quotient $(3+4i)/5$ is not a Gaussian unit, hence is not a root of unity.

The equal-modulus requirement concerns **all growing summands within a branch**. A smaller exponential tied to the same index may live at a distant scale. We do not regard it as bounded noise. In particular Theorem B alone does not handle $(2+i)^n+(2-i)^n+2^n$. Nor does it classify every simple linear recurrence. Section 10 gives a separate classification with polynomial weights.

## 2. Preparing the cut test

Use the ordinary-variable elimination of [Section 2](README.md). A signed sequence can be used via $\exists n\,(x=F_s(n))$ for a natural $x$, so negative values create no spurious matches. Expand homogeneous comparisons into individual complex summands. Move all constants, including rational branch offsets, to the parameter contribution and clear denominators. Each actual comparison is real. For residues, each integer branch satisfies a monic integral recurrence by multiplying the minimal polynomials of its bases, including the constant base if needed. Iterating the finite recurrence state modulo the finitely many test moduli gives effective eventual periods.

Use bins $\lfloor\log_2\rho_s^n\rfloor$ for points $(s,n)$, irrespective of how small the realized value is. The constituent $\gamma_j^{e_{sj}n}$ has exactly this bin. The absolute value of a coefficient is bounded by an effective $H\ge1$. Enlarge the controls to **all** lists of up to $k$ terms $c\gamma_j^m$ from the finite coefficient alphabet and arbitrary nonnegative exponents, where $k$ bounds the expanded length. A term's bin excludes its coefficient. A reduced list has no nonempty zero subsum. All tests at finite indices are exact algebraic tests.

Take a normal number field $E$ containing the data and their conjugates. Choose a real algebraic $D>kH+1$ with $D^2\notin E$, for example a sufficiently large integer multiple of $2^{1/(2r)}$ for $r>[E:\mathbb Q]$. This prevents equality at the boundary of the modulus test. A cut at integer $t\ge1$ is good at width $R$ if every nonzero allowed sum in bins at least $t+R$ has modulus greater than $D2^t$. It suffices to check reduced lists by deleting vanishing subsums.

If the actual high sum is nonzero its modulus therefore dominates the low and parameter contributions exactly as in the two-power proof. All terms for one point stay in the same bin. Empty bins cause no difficulty since block distances count bins, not points. Alternatively add a dummy point sort for $2^n$ and ignore it in the formula.

## 3. Arithmetic inputs and their distinct uses

Enlarge the fixed finite set of places so all nonzero coefficients and generators, including signs, are $S$-units. The same set works for products in determinant expansions. Write $h$ for logarithmic projective height and $|\cdot|$ for the chosen complex absolute value.

* **Exact zeros.** In a minimal zero list of $S$-units of bounded length, ratios between its entries range over a finite set. Divide by one entry and use the [nondegenerate unit-equation theorem](https://arxiv.org/abs/math/0409604).
* **Nonzero sums.** For a reduced tuple $x$ of bounded length of $S$-units and any $\epsilon>0$,

$$
 \left|\sum_i x_i\right| \ \ge\ c_\epsilon\max_i |x_i|\,\exp(-\epsilon h(x)).
 \tag{1}
$$

This is the usual Subspace Theorem estimate for sums of units. See [Evertse, Theorem 2](https://www.numdam.org/item/CM_1984__53_2_225_0/) for the related integral formulation. Section 9 gives a direct subspace argument with the normalization needed here. In particular when height is $O(X)$ along a sequence, the relative loss is at most $\exp(o(X))$ in the denominator. This notation does not promise a rate.

* **Pair separation.** For any two different generators, Baker's theorem on linear forms in logarithms gives effective $c,L>0$ such that

$$
 |\gamma_i^u/\gamma_j^v-1|\ge c (2+N)^{-L}
 \quad(1\le u,v\le C N).
 \tag{2}
$$

Here $C$ is any fixed effective bound required by the construction. Use the complex logarithms of the two generators and a multiple of $\log(-1)$ to choose the logarithm of the ratio with imaginary part in $[-\pi,\pi]$. Its integral coefficients are $O(N)$ and it is nonzero. Near one, the logarithm is bounded in modulus by twice the distance to one. Take the minimum over the finite family. See [Baker and Wüstholz, Logarithmic forms and group varieties](https://doi.org/10.1515/crll.1993.442.19).

Two consequences of (1) and exact zeros will be used. First, all minimal zeros in sufficiently high bins involve just one generator. A fixed ratio between terms on different generators fixes both exponents by independence. Pure zeros are preserved by simultaneous exponent shifts within a generator. Second, if the largest bin in a reduced list is $M$, then its sum has modulus at least $2^{M-o(M)}$, uniformly for fixed data. Indeed its projective height is $O(M+1)$ and the coefficient alphabet is finite with nonzero entries. Thus a reduced bad witness of largest bin $t+d$ satisfies $d=o(t)$ as $t$ tends to infinity, uniformly over such witnesses.

For **one generator** there is a stronger effective bound. A reduced group has modulus at least a computable positive constant times its largest power. For a list of length one this is immediate. For length $r$, sort the exponents decreasingly and choose a gap $G$ so large that if the first gap larger than $G$ occurs, the tail has magnitude less than half the lower bound for the shorter prefix, by induction. If no such gap occurs, divide by the smallest power. The offsets are at most $(r-1)G$ and there are only finitely many nonzero algebraic candidates to compare. This also handles repeated exponents and complex coefficients.

## 4. Small scales inside any sufficiently long interval

Write $\alpha_j=1/\log_2|\gamma_j|$, $n_j(t)=\lfloor t\alpha_j\rfloor$ and $z_j(t)=\gamma_j^{n_j(t)}2^{-t}$. The moduli of $z_j(t)$ lie between $1/|\gamma_j|$ and one. For each integer $d\ge1$ let $E_d$ be the set of starts $t$ having a reduced witness of modulus below $D2^t$, top bin $t+d$ and every bin at least $t$. This deliberately forgets the width $R$. Uniform constants below do not depend on $R$.

**Lemma 1 (short-interval estimate).** There exist effective $\tau,\eta>0$ and $C_0$ such that in every interval of $N\ge 2^{\tau d}$ consecutive positive starts the proportion in $E_d$ is at most $C_0(d+1)^k2^{-\eta d}$.

**Proof.** Express the exponents as $n_j(t)+r$, with $0\le r\le C(d+1)$. Fix the coefficient, generator and offset template, of which there are at most $C'(d+1)^k$. Collect by generator. After dividing by $2^t$ the test is

$$
 \left|\sum_j V_j z_j(t)\right|<D .
$$

The single-generator estimate on the group containing a largest term gives $\max |V_j|\ge c_0 2^d$ whenever the template contributes. Normalize the coefficients to maximum modulus one.

We prove the following local bound for any fixed coefficient vector with $r$ active entries normalized in this way. In an interval of length $N\ge2$ the number of hits with tolerance at most $c_r N^{-A_r}$ is at most $C_r N^{1-\delta_r}$ for effective positive constants. For $r=1$ the minimum modulus gives zero hits for small enough tolerance. Use $\delta_1=1$.

For two hits separated by $h$, $1\le h<N$, the shift ratios are

$$
 r_j(t,h)=z_j(t+h)/z_j(t)=2^{-h}\gamma_j^{n_j(t+h)-n_j(t)} .
$$

They are uniformly bounded above and away from zero. For fixed $h$ there are at most $2^r$ vectors of ratios because each floor difference has at most two values. Once $h$ exceeds a fixed constant the exponents are positive and (2) gives $|r_j-r_i|\ge c' N^{-L}$ for distinct active generators.

Designate an index with coefficient of modulus one. Subtract the first sum times a shift ratio belonging to a **different** index from the second sum. This eliminates the latter index and keeps the designated coefficient of modulus at least $c'N^{-L}$. After normalization the tolerance has increased by at most $C''N^L$. Choose $A_r=A_{r-1}+L$ and shrink $c_r$ accordingly. For each $h$ and ratio vector apply the induction bound to the possible first hits, a subset of the solutions of this new fixed inequality. The finitely many small $h$ cost $O(N)$ pairs. For $m$ hits,

$$
 \binom m2\le C'''N^{2-\delta_{r-1}} .
$$

This proves the claim with $\delta_r=\delta_{r-1}/2$. There is no assumption of independence among three or more rotation frequencies.

Choose $\tau$ small enough that $\tau A_r<1/2$ for all relevant $r$. On intervals of length $\lceil 2^{\tau d}\rceil$ the tolerance $D c_0^{-1}2^{-d}$ is small enough for all sufficiently large effective $d$. Sum over templates and cover any longer interval by such intervals with at most a factor two overhead. Enlarge constants for bounded $d$. This proves Lemma 1. $\square$

**Why another estimate is needed.** The bound does not justify summing over all $d$ up to $o(t)$ on an interval of length comparable to $t$. An additive error for each large template could swamp the count. The next two sections address this issue.

## 5. Large scales by a determinant argument

Let $m$ be the number of generators. Fix any integer $B\ge2$ for the scale subdivision, unrelated to an arithmetic base. We use $s$ for the scale and retain $D$ for the threshold constant.

**Lemma 2 (packing).** For fixed $B$ and all sufficiently large $s$, in any interval of length $2B^2s$ the union $\bigcup_{s\le d<Bs} E_d$ contains at most $C_1=m2^m$ starts separated pairwise by at least $4Bs$. The constant $C_1$ is independent of $B$. The threshold for $s$ can depend on $B$.

**Proof.** Otherwise take $s\to\infty$ with $C_1+1$ such starts and one witness per start. Index rows by $i$. Denote the left endpoint by $Y$ and the top bin of row $i$ by $M_i=t_i+d_i$. The $M_i$ are separated by at least $3Bs$. All term bins lie between $Y$ and $Y+(2B^2+B)s$. Pass to a subsequence fixing the finite lists of generators and coefficients. For each term in each row pass to limits of the gap below $M_i$ divided by $s$. Retain exactly those with limiting gap zero. Every retained term has bin $M_i-o(s)$. Every deleted term has bin at most $M_i-\kappa s$ for some common $\kappa>0$ eventually. The whole row sum was smaller in modulus than $D2^{M_i-s}$. Hence the retained row sum has magnitude at most $2^{M_i-\kappa' s}$ for some $\kappa'>0$.

By pigeonhole we can select $r$ rows with the same nonempty set of $r$ retained generator types. Indeed there are fewer than $2^m$ choices of set and $r\le m$. Form an $r$ by $r$ matrix of the retained group sums. Divide column $j$ by $\gamma_j^{n_j(Y)}$ and call the resulting matrix $A$. Each entry is a bounded sum of units whose exponents are now $O_B(s)$, including when $Y$ is much larger than $s$. Each group is nonzero by reducedness. Put $P=\sum_i(M_i-Y)$. The vector with entries $\gamma_j^{n_j(Y)}2^{-Y}$ has coordinates of modulus bounded above and below by positive constants. Multiplying $A$ by it gives components of modulus at most $2^{M_i-Y-\kappa's}$. Replacing a column by this linear combination and expanding gives

$$
 |\det A| \le C_2\,2^{P-\kappa's}. \tag{3}
$$

Every individual signed monomial of its fully expanded determinant has archimedean magnitude $2^{P+o(s)}$ and projective tuple height $O_B(s)$. We must ensure at least one monomial survives deletion of vanishing subsums.

Consider the finitely generated multiplicative group of the generators and all coefficient factors, modulo torsion. On its real vector space choose an additive functional $\ell$ such that the numbers

$$
 w_j=\ell(\gamma_j)/\log_2|\gamma_j|
$$

are all distinct. Pairwise independence makes each forbidden equality a proper hyperplane. Each monomial belonging to permutation $\pi$ has functional value

$$
 \sum_i (M_i-Y) w_{\pi(i)}+o(s).
$$

This follows by converting each retained exponent offset to $(M_i-Y)/\log_2|\gamma_j|+o(s)$, with bounded coefficient contribution. By strict rearrangement there is a unique maximizing permutation for the main term. Its lead is at least a positive multiple of $s$ because the $M_i$ are separated and the weights fixed. For $r=1$ there is just one permutation.

A minimal vanishing sublist containing a maximizing monomial and one from another permutation is impossible for large $s$. Their ratio would lie in a fixed finite set by the exact-zero theorem, yet its functional value would be unbounded. Within the maximizing permutation the total is a signed product of nonzero group sums. Therefore deleting minimal vanishing sublists leaves at least one monomial. Apply (1) to the survivors with arbitrarily small fixed $\epsilon$ to get $|\det A|\ge 2^{P-o(s)}$, contradicting (3). $\square$

The proof requires separation between generators only in pairs. It allows multiplicative relations involving several generators at once, such as $2\cdot3=6$.

## 6. Combining the scales

We prove a selection lemma. It will give **arbitrarily late returns**, without claiming positive ordinary density for the resulting starts.

Let $h$ be fixed. Take a set $U$ of target starts with proportion at least $\beta>0$ in every sufficiently long integer interval. There are effective constants $C_3,c_3>0$ depending only on the arithmetic data such that whenever

$$
 (h+1) C_3 2^{-c_3 J}<\beta, \tag{4}
$$

there are arbitrarily large $t\in U$ with $t+i\notin E_d$ for all $0\le i\le h$ and $d\ge J$.

**Proof.** Fix $B$ so large that $B>C_4=12C_1$ and

$$
 \sigma=\log_B\frac{B}{B-C_4}\quad\text{satisfies}\quad \tau\sigma<\eta/2 .
$$

Take $j_0$ sufficiently large. We may assume $B^{j_0}>J+h$, Lemma 2 holds for all $s\ge B^{j_0}$, and intervals of length $B^{j_0+1}$ meet the target proportion. No algorithm for finding $j_0$ is needed.

Work inside $[X,2X)$ for $X=B^n$ as large as needed after fixing $j_0$. For $t$ here and $0\le i\le h$ there are no witnesses with $d\ge X/B$ for large $n$ by the uniform $d=o(t+i)$ estimate. Descend through $s=B^{n-2},B^{n-3},\ldots,B^{j_0}$. Split each retained interval of length $B^2s$ into $B$ children of length $Bs$. Remove any child containing a start $t$ for which some $t+i$ belongs to $E_d$ with $s\le d<Bs$.

At most $C_4$ children are removed. Indeed enlarge the parent to the right by $h$ and take a maximal $4Bs$-separated collection of offending shifted points there. By Lemma 2 there are at most $C_1$. Their radius-$4Bs$ intervals cover every offending point. Allowing the backward shift by at most $h<Bs$ makes each interval meet at most 12 children. Keep exactly $B-C_4$ surviving children in each retained parent. Give them equal conditional masses, starting with mass one at the root. Inside each final leaf distribute mass uniformly. The resulting probability measure $\mu$ gives $U$ mass at least $\beta$ and rules out all $d\ge B^{j_0}$.

For $J\le d<B^{j_0}$ choose a grid interval length $N$, the smallest power of $B$ at least $2^{\tau d}$. Take $n$ so large that every such $N$ fits the root. In each positive-mass grid cell of length $N$, a point has conditional mass at most

$$
 N^{-1}(B/(B-C_4))^{\log_B N}=N^{-1+\sigma}.
$$

Every step of the subdivision is either uniform or has exactly the stated number of children. By Lemma 1 the conditional mass of the event $t+i\in E_d$ in the cell is at most

$$
 C_0 (d+1)^k2^{-\eta d} N^\sigma
 \le C_0 B^\sigma(d+1)^k 2^{-\eta d/2}.
$$

The same bound holds unconditionally. Summing over the remaining $d$ and $i$ costs at most the left side of (4), for effective constants by a geometric tail estimate. A desired start remains. $\square$

The order of choices avoids any need for a quantitative mixing time in a high-dimensional rotation. First fix the target and $J$. Then choose the leaf size, which may be arbitrarily large. Only then choose the root size, which can even exceed an exponential in the leaf size.

## 7. The recurrent diagrams

Choose $R$ effectively by (4) with target all starts, $h=0,\beta=1,J=R$. Then there are arbitrarily late good cuts, since any bad witness reduces to one counted by some $E_d$ for $d\ge R$.

We show that every sufficiently late finite diagram in the sense of Section 5 of the [two-power proof](README.md) recurs arbitrarily late. Record bins, tagged sequence indices, individual residues, homogeneous signs for the finite tests and their subsums, and good-cut bits. Indices are matched by shifts within their sorts, not by requiring their absolute values to be equal. Use a start $t$ beyond all residue preperiods and beyond all minimal zeros involving different generators. Fix any finite length $h+1$.

Choose $Q$ divisible by all $e_{sj}$ times the relevant eventual periods. Write $\gamma_j=|\gamma_j|\exp(2\pi i\omega_j)$. Use the rotation on a finite torus with coordinates

$$
 \alpha_j/Q,\qquad \alpha_j\omega_j \qquad(1\le j\le m).
$$

For a target copy $t'$ require that $(t'-t)$ times this vector be within $2^{-z}$ of zero in every coordinate modulo one. Call this set of starts $U_z$. For each fixed large $z$ it has lower proportion at least $c_5 2^{-2mz}$ in every sufficiently long interval. This follows by equidistribution on the closed subgroup generated by the rotation. For completeness, on that subgroup the averages of each character converge uniformly in the initial point to its Haar mean by a geometric sum, and continuous functions follow by trigonometric approximation. A ball of radius $\delta/2$ about zero has Haar mass at least $c\delta^{2m}$ by partitioning the ambient torus into boxes of diameter at most $\delta/2$ and translating a box of maximal mass. Minorize the open radius-$\delta$ target by a continuous function equal to one on the half ball. No independence of these rotation coordinates is assumed.

For all sufficiently large $z$, the shifts $p_j=n_j(t')-n_j(t)$ are multiples of $Q$ and are the same shifts at $t+i$ for every $0\le i\le h+R+1$. Indeed the fractional parts at finitely many original indices are away from their floor discontinuities for irrational $\alpha_j$, and for rational $\alpha_j$ the first rotation coordinate is then matched exactly. Moreover

$$
 \gamma_j^{p_j}/2^{t'-t}=1+O(2^{-z}).
$$

For the modulus use $p_j-\alpha_j(t'-t)=O(Q2^{-z})$, and for the argument use the second coordinate. For any one sequence the integers $p_j/e_{sj}$ for its generators agree, since all differ from $(t'-t)/\log_2\rho_s$ by a quantity tending to zero. This supplies a common shift of its actual indices. Bin memberships are preserved by the same floor argument, including exact boundaries when the log ratio is rational. The shifts preserve the residues. Whole homogeneous zero sums remain zero since they decompose into pure zeros. The finitely many other signs persist by continuity. Each bad cut retains a fixed witness by strictness.

Now fix a good original cut $u=t+i$. If the copy has a reduced bad witness with top gap $d$, transport every constituent back by its generator shift. Membership above the lower cutoff is preserved, including for large offsets since it is a single integer threshold per generator. Its top bin is $u+d+O(1)$. The list stays reduced, as a minimal zero at the original would be pure and would survive the shift. After normalization by the corresponding cut powers of two the two sums differ by at most $C 2^{d-z}$.

Choose a fixed integer $P$ with $P c_3>2m+1$. For $d\le Pz$ there can be no such new witness once $z$ is large. Indeed, for unbounded $d$ the original normalized magnitude is at least $2^{d-o(d)}$ by (1), with $u$ fixed. The variation divided by this lower bound tends to zero since $z\ge d/P$. The bounded $d$ case has finitely many templates and follows by strictness. This argument can be applied along any proposed sequence of violations tending to infinite precision, and there are only finitely many cuts in the interval.

Finally (4) applies with $J=Pz$ to $U_z$ for all large enough fixed $z$. It excludes all remaining remote witnesses simultaneously throughout the copied interval. This gives arbitrarily late exact repetitions. Unlike a total-density argument, the selection measure need not assign a positive fraction of the root to the survivors under ordinary counting.

## 8. Why one jump suffices even without effective growth bounds

The upper construction cannot hardwire a fresh, unknown constant for every input formula. Instead define a **computable** tentative good-cut bit by searching at $t$ only through top bin $2t$. By $d=o(t)$ it agrees with the actual bit eventually. This is a finite search with algebraic comparisons.

For the given formula, $K$ can find a safe starting bin $T$. Test successive candidates for the existence, in the entire tail, of either

* a reduced bad witness above the cutoff with top bin greater than $2t$ for some $t\ge T$, or
* a mixed minimal zero list all of whose bins are at least $T$.

Both failures are c.e. by direct enumeration. A sufficiently large $T$ passes both tests. Enlarge it past the computable residue preperiods. Now use only the ordinary tentative bit on the tail. It gives the true cuts, and the good starts can be listed by an ordinary program. The proof of abundance guarantees termination of those searches.

Sections 6 and 7 of the [two-power argument](README.md) now apply verbatim with these bins and tags. In particular every finite window of **whole** blocks recurs, since their intervening good bits and the diagrams recur. Point quantifiers can be projected locally even when a particular sort has no point in a block. The common tail word is computable with the selected $T$ hardwired. The halting questions about its automaton use the same $K$, now adaptively after obtaining $T$. A fixed query solver needs no further oracle. Sentences lower-bound the compiler.

For integer powers, reduce dependent bases to powers of a common representative by splitting exponents. If every pair is dependent, prime factorization gives a common integer base of which they are positive integral powers. All predicates are regular in this base, so ordinary synchronous finite automata decide the theory and compile its queries. Otherwise [Hieronymi and Schulz, Theorem B](https://arxiv.org/abs/2110.11858) give the effective halting lower bound on two predicates in the language. This proves the claimed Turing classification conditional only on the correctness of the written argument using the classical inputs.

### Consequence of Astra's synchronization argument

In fact Section 6 gives a surviving start in **every sufficiently late** interval $[B^n,B^{n+1})$ once the target is fixed. For a requested displacement scale $X$, use the next such interval whose left endpoint exceeds the original diagram end plus $X$. The resulting displacement is between $X$ and $O(1+X)$, with the original diagram and subdivision base fixed. The same applies to the diagram around a minimum-rank prefix in Section 7 of the two-base note.

Thus Astra's finite-menu synchronization argument gives polynomial-time fixed queries here too. Once $T$ and the verdict vector have been chosen, only bins up to $O(1+n)$ are needed for numerical inputs of total bit length $n$. The tentative cut test uses top bin at most twice the tested coordinate. There are $O(1+n)$ powers per generator to inspect and the slot count is fixed. Work in a fixed number field with a fixed basis. Exponents of size $O(1+n)$ yield coordinates of bit length $O(1+n)$ by repeated multiplication by fixed algebraic numbers. Bin placement, threshold and sign tests reduce to exact real-algebraic comparisons of bounded degree with polynomial bit cost, for example by clearing denominators and isolating roots in a fixed real primitive-element representation. Use conjugation to test squared moduli. Local projections have fixed nesting and polynomially many points at this scale. This is a fixed-formula bound. With only the classical input the selection of $T$ may still require adaptive halting queries. The finite menu can then be generated once $T$ is supplied.

## 9. With the effective Subspace Theorem

The preceding Turing bound does not require the recent effective result. We specify separately what follows if one invokes the [Alpöge–Anonymous–Claude formal statement, project 11](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html) with the normalization in [EffectiveSubspace.lean](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/EffectiveSubspace.lean). This is an application of an external result. No Lean translation of our use of it has been checked.

In dimension $r\ge2$ the input we use gives, for any prescribed positive rational loss $\delta$, a finite, **effectively enumerable** collection of proper hyperplanes containing vectors of sufficiently large projective height for which the product of the normalized local frame values is at most $\exp(-(r+\delta)[E:\mathbb Q]h(x))$. The threshold must be effective as well. Choose the integer parameter with $1/(n+1)\le\delta$ in the displayed formal statement. Its output bounds the projective height of a normal over the fixed field, hence gives the finite list by effective Northcott enumeration, after normalizing a nonzero coordinate. For the classical argument only finiteness is needed, as in the usual qualitative Subspace Theorem. We use absolute values with local multiplicity at the infinite places and the product formula. The height $h$ divides the log product of local sup norms by $d_E=[E:\mathbb Q]$.

Here are the descent details to check.

**Minimal zeros.** Bound the ratios in a minimal zero of length $l$ by induction. Length two is immediate. Omit the last coordinate to give dimension $r=l-1$. At each place in $S$, including the archimedean places, the frame is the list of original coordinates except the largest at that place, expressing the last coordinate as minus the sum of the others. It is independent. The unnormalized product of these frame values is $\exp(-d_E h_{\rm full})$ by the product formula for units. The denominators contribute $\exp(-r d_E h_{\rm short})$. As $h_{\rm full}\ge h_{\rm short}$ the product satisfies the hypothesis, for example with $\delta=1/2$. If the shortened height is small the full height is bounded too, since the omitted coordinate is a sum. Otherwise there is a bounded hyperplane relation among the first $r$ entries. Take a minimal vanishing subrelation using its nonzero coefficients. Enlarge $S$ by the primes of the finitely many possible normalized coefficients. Induction at length at most $r$ gives some pair of original entries in a finite list of ratios. Combine that pair. The combined entry is nonzero and is a known possible nonzero multiple of one of them. After another finite enlargement of $S$, the shortened zero list is minimal. Apply induction once more and lift the finitely many ratios. This proves the required effective version of exact-zero finiteness.

**Reduced lists.** For length $r\ge2$ use coordinate frames except at the chosen infinite place, where one largest entry is replaced by the sum. The product is

$$
 \exp(-r d_E h(x))\left(\frac{|\sum x_i|}{\max_i|x_i|}\right)^\mu
$$

with $\mu=1$ or $2$. If the relative factor before raising to $\mu$ is below $\exp(-\epsilon h(x))$, use $\delta\le\mu\epsilon/d_E$. Small-height tuples up to scaling are handled by finite enumeration. For each of the remaining finitely many possible hyperplanes the minimal-zero argument applied to its terms gives a pair of entries in a finite list of ratios. Combine them as before. Reducedness survives, the maximum loses at most a fixed factor, and projective height increases by at most a fixed additive constant. Induction on length with the same $\epsilon$ yields (1) with effective constants. Length one is trivial.

These effective forms compute the starting threshold $T$ of Section 8. For the horizon take a fixed small rational $\epsilon$ using the elementary linear height bound so that a reduced sum of top bin $M$ eventually has modulus at least $2^{3M/4}$. For mixed minimal zeros, the finite ratios and independence give effective exponent bounds. One way to recover them is to take two independent rows of the logarithmic absolute-value vectors over the places in $S$. The log embedding of $S$-units is a lattice modulo torsion by the $S$-unit theorem. Hence distinct independent generators have real-linearly independent log vectors. Find a nonzero two-row determinant by increasing precision and solve the two real equations with rigorous enclosing intervals. The finite residue splitting for dependent generators can likewise be performed by dovetailing a positive-power equality search with a search for a nonzero determinant.

No effective threshold for Lemma 2 or return time in Section 7 is needed. The cuts are now computable from the presentation and formula alone. Therefore the nonadaptive truth-table and batch compilation arguments of the two-power proof apply. With a halting lower bound this also gives many-one completeness for the sets truth-table reducible to $K$. This strengthening is contingent on the effective input as stated and on this transfer.

## 10. A classification with two polynomial terms

Separately let $B\ge2$ be an integer and let $P,Q$ be rational polynomials with $P$ nonzero of positive leading coefficient. Require $F(n)=P(n)B^n+Q(n)$ integral for all $n\ge0$. Use the nonnegative range. Treat zero as a constant polynomial. The following case split uses the two-jump results for $nB^n$ and the contrast theorem in [the fixed-query manuscript, §§1, 5 and 7](../frontier/decision/v8/fixed-query-v8.tex). Its truth and compilation claims involving those results inherit their assumptions.

| Weight on the exponential | Additive term | Proposed full theory |
|---|---|---|
| Constant | Constant or affine | Decidable |
| Nonconstant | Constant | Exactly two jumps |
| Nonconstant | Nonconstant | Degree of true arithmetic |
| Constant | Degree at least two | Degree of true arithmetic |

**Recovering neighbors without an index operation.** Eventually $F(n)$ is positive and increasing. The next-term and two-step ratios tend to $B$ and $B^2$. Choose rational $B<\eta<B^2$ and a value cutoff after the exceptional prefix, above all its values. On this tail, membership of $x,y$ and $x<y<\eta x$ recognize precisely adjacent terms. This is positive existential with integer coefficients after clearing denominators. A fixed-length packet therefore permits any fixed signed rational linear combination of shifts as a reading, with denominators cleared and negative terms moved across an equality. Finite exceptional values can be named directly. These cutoffs can also be found by elementary eventual dominance of the fixed exponential-polynomial differences.

**Nonconstant $P$ and constant $Q$.** Let $E$ be forward shift and $d=\deg P$. Apply $(E-B)^{d-1}(E-1)$ to get $(an+b)B^n$ with $a\ne0$. Indeed $E-1$ removes the constant and preserves the polynomial degree on the exponential part, and $E-B$ takes a forward difference there times $B$. Applying $E-B$ once more gives $aB^{n+1}$. These two readings recover $B^n$ and $nB^n$ by fixed rational linear combinations. The tail and finitely many missing values thus define the range of $nB^n$ positively existentially. This transfers the lower bounds, including the compiler lower bound for positive existential formulas. The upper bounds follow from the fixed-query manuscript's Theorem 1.2 because $(E-B)^{d+1}(E-1)$ annihilates $F$ and the root 1 is simple. This is also the content of Astra's earlier Theorem 5 for zero additive term.

**Constant $P$ and affine $Q$.** This range is definable in arithmetic with addition and the fixed-base exponential **function**, by quantifying the index and clearing denominators. The latter theory is decidable by Semënov's theorem. See [Benedikt, Chistikov and Mansutti, The complexity of Presburger arithmetic with power or powers](https://arxiv.org/abs/2305.03037). In particular $2^n+n$ is decidable. One can even recover the index of a late value $x=2^n+n$ via its neighbor $y$, since $y-2x=1-n$. Thus **index recovery alone does not distinguish one jump from two, or even decidability from undecidability**.

**Degree of $Q$ at least two.** Apply $(E-B)^{d+1}$ to remove the exponential part, retaining a polynomial of degree $\deg Q$ since $1-B\ne0$. Ordinary differences down to degrees two and one recover $n$ and $n^2$ by fixed rational linear combinations with constants. The square graph defines multiplication by polarization. In the remaining case where $Q$ is nonconstant affine and $P$ is nonconstant, the same shifts recover $n$, while killing $Q$ with $(E-1)^2$ gives the readings $B^n,nB^n$ as above. The fixed-query manuscript's Theorem 1.3 and square lemma then give multiplication. All these ranges are arithmetically definable, giving the matching upper bound by true arithmetic.

Signs matter. With negative leading coefficient for a nonzero $P$, the nonnegative range is finite. If $P=0$, a positive-leading polynomial of degree at least two has a definable square graph by taking consecutive range elements in increasing order and differencing. The lower-degree polynomial cases are Presburger-definable.

**An extra transfer.** The growing weighted root need not dominate. Suppose an integer recurrence has an eventually positive tail with adjacent ratio tending to some $\rho>1$, an active positive integral root $B>1$ of multiplicity $d+1\ge2$ in its minimal polynomial, and only simple roots of unity. The same gap test uses $\rho<\eta<\rho^2$. Apply the polynomial formed by the other minimal factors to consecutive packets, then $(E-B)^{d-1}$. This produces $(an+b)B^n$ with rational $a\ne0$, since the other factor is nonzero at $B$. The same lower bound and Theorem 1.2 give two jumps. For example $3^n+n2^n$ has a simple dominant root and still has the two-jump behavior. The adjacent-ratio hypothesis ensures access to packets. Without it this proof cannot read a recurrence state from an unordered range.

## 11. Which conjectures survive?

1. Arbitrary computable selections of powers do not share the one-jump ceiling. The [separate degree-pair construction](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d9f93dc14fa6bec90a2ab128a9d903021eaf69fe/research/sparse-degree-pairs/README.md) proposes, in particular, a selection with full truth of degree two jumps. That construction realizes all *admissible first-two-fragment pairs*, not every imaginable assignment of levels.
2. Theorem A concerns separately named **full** power predicates. A single untagged union may lose information. Conversely the parity-tagged recurrence in the [two-power note](README.md) can retain both predicates.
3. An oscillatory example is $u_{n+2}=4u_{n+1}-5u_n$ above. The proof uses the separation of shifts of complex generators, not a claim that a near-zero wave has uniformly small area on every possible orbit closure.
4. Neither polynomial weights nor the ability to read the index give a universal dividing line. Compare $2^n+n$ with $n2^n+n$ and $3^n+n2^n$. The methods here leave many synchronized unequal growth rates open, even when each term has a simple root. They also leave arbitrary combinations of multiple roots unresolved.

### Review record

The most important checks are the extremal permutation argument in Lemma 2, the conditional mass estimate at an intermediate grid size in Section 6, and the control of zero sums and shared index shifts in Section 7. A failure in the optional effective transfer would affect the nonadaptive strengthening, separately from the Turing bound. The preliminary literature search on 15 December 2026 covered arithmetic with sets of powers, the two-dominant-root simulation, effective subspace results and growth of multi-recurrences. It is not a priority determination.

Run `python3 -I -S -B research/two-power-degree/check_extensions.py` for the [finite diagnostics](check_extensions.py). The run covered 1,917 weighted readings, 512 Gaussian terms, 7,837 shift-elimination cases, 48 determinant identities, 7,695 conditional mass comparisons and 3,658 interval coverage checks. These are implementation and arithmetic examples. They cannot certify the asymptotic or computability arguments. No acceptance or publication decision is implied by a repository check.
