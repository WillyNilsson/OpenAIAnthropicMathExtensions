# One jump for two sets of powers

**Proposed solution · 15 December 2026 · Written proof for adversarial review**

Willy Nilsson posed the question. Claude Fable conjectured the one-jump answer and suggested sliding powers by nearly equal dilation factors. Codex developed the argument below, including the treatment of distant cancellations, the cut construction and the finite checks. The block projection builds on [the fixed-query note, §2](../frontier/decision/v8/fixed-query-v8.tex). The proof here is self-contained relative to the named classical theorems and the known lower bound. It has not been verified by Lean or independently reviewed by a human expert. No priority claim is made.

**Follow-up.** The [extension note](Extensions.md) proposes the Turing bound for any finite number of full power predicates, and an upper bound for algebraic exponential sums with equal growth within each branch. It treats polynomial weights separately and distinguishes the stronger effective conclusion from the classical argument. Its proof has its own open review obligations.

## 1. Statement

Let $2\le a<b$ be multiplicatively independent integers, so $a^i\ne b^j$ for all positive integers $i,j$. Throughout, $\mathbb N$ includes zero. Let

$$
\mathcal P_{a,b}=(\mathbb N;0,1,+,<,a^{\mathbb N},b^{\mathbb N})
$$

with two **unary predicates**, and let $K$ be ordinary halting. A compiler accepts a first-order formula and returns ordinary code that decides its truth on every assignment to its free variables. Only compilation may consult an oracle.

**Proposed theorem.** Sentence truth for $\mathcal P_{a,b}$ is truth-table reducible to $K$ and many-one complete for the class of sets truth-table reducible to $K$. Its Turing degree is exactly $\mathbf 0'$. There is a compiler using one finite nonadaptive batch of halting questions, and any oracle implementing a compiler computes $K$. The upper constructions are effective in the bases under the independence assumption.

Thus for $a=2,b=3$, every fixed query is computable, the whole theory is undecidable, and a single halting oracle suffices. The exact degree differs from the proposed degree for the predicate $\{n2^n\}$. This would separate two forms of nonuniformity even among linear recurrence ranges.

### Motivation and scope

[Hieronymi and Schulz, Theorem B and its proof](https://arxiv.org/pdf/2110.11858) give the lower bound. [Karimov, Luca, Nieuwveld, Ouaknine and Worrell](https://arxiv.org/abs/2407.05191) treat the existential fragment. Their ordered-integer result includes the natural-number fragment by restricting quantifiers. [Hieronymi, Reitmeir and Wang](https://arxiv.org/abs/2602.19602) treat the **unordered** additive group of integers. Keeping the domain and order straight is essential.

Sliding every solution fails already for $b^r x=a^s y$, where $x$ is an $a$-power and $y$ a $b$-power. Here $r,s$ are fixed natural numbers, the coefficients are shorthand for repeated addition, and the unique pair is $(a^s,b^r)$. This can be arbitrarily far out as the formula varies. The replacement is to repeat whole finite diagrams **after a formula-dependent threshold**. This includes repeating which boundaries are safe against all cancellations, even ones involving powers outside the copied interval.

Here is the route.

1. For a fixed number of summands, linear forms in logarithms confine dangerous cancellations to an effective polylogarithmic range of exponent differences.
2. Far cancellations are sparse along an irrational rotation. At each sufficiently late actual phase the finite diagrams, including absence of such cancellations, have copies of positive lower density.
3. Blocks cut at the safe places reduce quantified arithmetic to a computable recurrent word after a finite prefix.
4. A minimum-rank factor of a recurrent word changes an infinite-visit question into a finite-visit question. The halting queries can all be issued in parallel.

## 2. First remove ordinary bound variables

Replace a predicate test by equality to a power with an existential index of the appropriate sort. This works under negation. Write linear atoms as weak inequalities and congruences, splitting equalities and using integer shifts when needed. The free numerical inputs remain parameters.

Eliminate an innermost ordinary existential variable $y$, possibly with arbitrary index quantifiers below it. Take $q>0$ divisible by all fixed moduli. If the least successful $y$ is at least $q$, truth differs at $y-q$. Therefore at least one inequality changes on some assignment of the inner indices. Otherwise all atoms on all assignments would agree, including the congruences. Orient the inequality, possibly by complementation and a unit shift, as $c y\le D$ with $c>0$ and $D$ independent of $y$. Then

$$
y=\lfloor D/c\rfloor+j,\quad 1\le j\le q.
$$

Try all these alternatives with fresh existential copies of the indices used in $D$, and all $0\le y<q$. Require nonnegativity and recheck the full old subformula with the candidate substituted, avoiding capture. Split on the residue of $D$ modulo $c$ and clear denominators, multiplying congruence moduli as well. This gives both directions, since a successful recheck supplies a genuine witness. Deal with universal binders by negation. Iteration leaves only quantification over powers, Boolean operations, and signs and residues of sums

$$
c(\mathbf x)+\sum_{\nu=1}^l h_\nu z_\nu,\quad z_\nu\in a^{\mathbb N}\text{ or } b^{\mathbb N}.
$$

Fix bounds $k,H\ge1$ for $l,|h_\nu|$ for this finite formula. Zero coefficients can be dropped. Repetitions are permitted. These bounds are independent of $\mathbf x$. Congruences need only the individual residues and the parameter contribution. Use two tagged sorts for the two copies of 1.

## 3. Two effective estimates

The **bin** of a power $z$ is $\lfloor\log_a z\rfloor$. It is computable by integer comparisons. A nonempty signed list of terms $h z$ as above is called reduced here if no nonempty sublist sums to zero. A minimal zero list has total zero and every nonempty proper sublist nonzero.

We use the following weak rational case of the standard real lower bound for products of powers, from [Matveev](https://doi.org/10.1070/im2000v064n06ABEH000314), also stated in product form in [García Lomelí and Hernández Hernández, Theorem 4](https://math.colgate.edu/~integers/s84/s84.pdf). With fixed $a,b$, positive integers $U,V$, and $|m|,|n|\le M+2$, if $(U/V)a^m b^n\ne 1$, then

$$
\left|(U/V)a^m b^n-1\right|
\ge \exp\big(-C(1+\log\max(U,V))\log(M+3)\big). \tag{1}
$$

Here and below constants needed for algorithms are effectively obtainable. In (1) use the positive rationals $a,b,U/V$ with exponents $m,n,1$, omitting trivial factors. The rational height of the last factor is at most $\log\max(U,V)$, as is the absolute logarithm. Dependence among those three rationals does not matter in the product form.

**Lemma 1.** With $M$ the largest bin in a reduced list, its sum $S$ satisfies

$$
 |S|\ge a^{M-C_0 \log^k(M+3)}. \tag{2}
$$

There is also an effective bin bound $M_0$ for every minimal zero list using both bases.

**Proof.** Sort the terms by decreasing bin. If an initial segment has bin span $L$ from the top, collect it separately by base. Each group is an integer times the smallest power of its base in that segment. The absolute integer multipliers are at most $kH a^{L+1}$ because the ratio of the largest to the smallest power is below $a^{L+1}$. A nonzero subtotal is at least

$$
 a^{M-C_1(L+1)\log(M+3)}. \tag{3}
$$

Indeed if one group vanishes or there is no cancellation between groups, use divisibility by the smallest power of the surviving group. Otherwise factor out one of the two opposite-signed group magnitudes, at least $a^{M-L}$, and apply (1) to the ratio. Both power exponents are at most $M+1$ since $b>a$.

For a nonzero initial subtotal $S_r$ on $r$ terms, if the next bin $h$ satisfies $kH a^{h+1}<|S_r|/2$, the whole remainder cannot cancel even half the subtotal. Stop with this lower bound. Otherwise (3) implies

$$
 M-h+1\le C_2(L+1)\log(M+3).
$$

Starting at $L=0$, after $r$ terms reached without stopping we have $L+1\le (C_2\log(M+3))^{r-1}$. All proper initial subtotals are nonzero in either case under consideration. For reduced lists this proves (2), allowing for the factor two on early stopping.

For a minimal mixed zero list no early stop is possible. Its final groups are both nonzero by minimality, and $U a^m=V b^n$ for positive multipliers bounded as above. Independence implies that the prime valuation vectors of $a,b$ have rank two over $\mathbb Q$. Choose two prime rows with nonzero determinant. The two valuation equations give $m,n=O(L+1)$, since the valuations of $U,V$ are $O(L+1)$. Thus $M=O(1+\log^{k-1}(M+3))$, effectively bounding $M$. A numerical bound can be found by increasing the cutoff until the linear term dominates and the ratio of the logarithmic power to the linear term is decreasing. This argument also covers bases with common prime factors. $\square$

Put $\alpha=\log_b a$, so $0<\alpha<1$ is irrational, $n_t=\lfloor\alpha t\rfloor$ and $\theta_t=\{\alpha t\}$. Applying (1) to $a^h b^{-j}$ for the nearest integer $j$ to $\alpha h$, and using the mean value theorem on $b^x$ for $|x|\le1/2$, gives effective $c>0$ and $L\ge1$ with

$$
 \|h\alpha\|_{\mathbb R/\mathbb Z}\ge c h^{-L}\qquad(h\ge1). \tag{4}
$$

**Lemma 2.** In a reduced list using just one base, the absolute sum is at least $\eta$ times its largest power, where $\eta=(2H)^{-(k-1)}$.

**Proof.** Sort powers decreasingly. When a term of power $z$ is added to a subtotal of magnitude $V$, either its magnitude is at most $V/2$, or $z>V/(2H)$. In the second case the new nonzero subtotal is divisible by $z$. In either case it has magnitude at least $V/(2H)$. Iterate. $\square$

## 4. A computable supply of cuts

Let $D=kH+\sqrt2$. For a positive integer $R$ call the boundary before bin $t\ge1$ **good** if every nonzero sum of at most $k$ terms with $1\le |h_\nu|\le H$ in bins at least $t+R$ has magnitude greater than $D a^t$. The irrational slack avoids an equality at the boundary of this test. All these comparisons are exact by integer arithmetic and squaring.

A bad cut has a **reduced** witness with magnitude strictly between zero and $D a^t$. Repeatedly delete zero subsums from any witness. This preserves its nonzero value and cannot leave the empty list. Let $t+d$ be the largest bin of the surviving list. By (2),

$$
 R\le d\le \log_a D+C_0\log^k(t+d+3). \tag{5}
$$

This implies $d\le C_3\log^k(t+3)$ effectively. Indeed for $d\le t+3$ this follows immediately, while otherwise $d\le\log_a D+C_0\log^k(2d+3)$ bounds $d$ absolutely. Thus goodness is computable without an oracle, by a finite search. The bounds are intended for computability, not practical evaluation.

For $d\ge R$ let $E_d$ be the set of positive $t$ with such a reduced witness of largest bin $t+d$. We now bound the upper natural density of their **infinite union** above a cutoff.

**Lemma 3.** For all sufficiently large effective $R$, and all integers $J\ge R$,

$$
 \overline{\mathrm{dens}}\left(\bigcup_{d\ge J} E_d\right)
 \le C_4 a^{-J/(2L)}, \tag{6}
$$

with $C_4$ effective and independent of $R,J$ once $R$ is large enough.

**Proof.** Express the terms relative to the cut using $a^{t+i}$ and $b^{n_t+j}$. Here $R\le i\le d$ and $0\le j\le d+2$, since $b>a$. A template lists the signed coefficients, bases and offsets. For fixed $d$ there are at most $C_5(d+3)^k$ templates. After division by $a^t$, the sum of a fixed template is

$$
 f(\theta_t)=U+V b^{-\theta_t},\qquad
 U=\sum h_i a^i,\quad V=\sum h_j b^j, \tag{7}
$$

where the two sums use their respective slots. If the largest power belongs to one group, Lemma 2 gives that group normalized magnitude at least $\eta a^d$. Take $R$ so large that $\eta a^R>2D$. A witness then needs both groups, and the normalized $b$-group has magnitude at least $\eta a^d/2$ at every witnessing phase.

Two occurrences $t,t'$ for this same template and $d$ have phases at distance at most $4D a^{-d}/(\eta\log b)$. Indeed the derivative magnitude on the interval between them is bounded below by the smaller endpoint $b$-group magnitude times $\log b$. Both function values have absolute value below $D$. By (4) distinct occurrences must be spaced at least $c_1 a^{d/L}$ apart. Thus up to $X$ there are at most $1+c_1^{-1}X a^{-d/L}$ occurrences per template.

Crucially, by (5) there are no relevant $d>C_3\log^k(X+3)$ up to $X$. Summing the additive ones with the template counts gives only $O(\log^{k(k+1)}(X+3))$. Divide by $X$ and take a limsup. The other terms give at most

$$
 (C_5/c_1)\sum_{d\ge J}(d+3)^k a^{-d/L}
 \le C_4 a^{-J/(2L)}.
$$

For instance absorb $(d+3)^k a^{-d/(2L)}$ into an effective maximum and sum a geometric series. This avoids applying countable subadditivity to upper density. $\square$

Fix $R$ effectively large enough that the bound at $J=R$ is below $1/2$. Good cuts now have positive lower density. For fixed bases and formula **this same** $R$ is used everywhere below.

## 5. Recurrence including the absence of future cancellations

Give each bin its tagged powers. Record their residues for the finitely many formula moduli, the good-cut bit, and, on any specified finite bin interval, the signs of **all homogeneous sums** of at most $k$ of its powers with coefficient magnitudes at most $H$. This is a finite diagram for each finite interval, with the positions of the bins retained. The sum signs are not asserted to be determined by the single-bin labels.

**Lemma 4.** There is an effective $T$ such that for every $t\ge T$ and every **finite** $h\ge0$ the diagram on $[t,t+h]$ recurs at starts of positive lower density. The lower density need not be uniform in $t,h$. A finite interval may have any specified length, however large relative to $t$.

**Proof.** Take $T>M_0+1$ large enough also to pass the preperiods of the powers modulo all the required moduli. Take a common positive period $Q$ for these tails in their respective exponents. The bounds are computable by iterating multiplication on the finite residue sets. For the $b$-powers take account of $n_t$ when choosing $T$.

Seek $t'$ satisfying

$$
 t'\equiv t\pmod Q,\qquad n_{t'}\equiv n_t\pmod Q,\qquad
 |\theta_{t'}-\theta_t|<a^{-z}. \tag{8}
$$

For large integers $z$ the phase interval lies inside $(0,1)$. By irrational rotation equidistribution these starts have density $2a^{-z}/Q^2$. Indeed on the progression $t'\equiv t\bmod Q$ the fractional parts of $\alpha t'/Q$ form an irrational rotation, and the required interval there has length $2a^{-z}/Q$. One may also obtain this equidistribution from the geometric sums of each nonconstant Fourier character.

Match $a$-exponents by shifting by $t'-t$ and $b$-exponents by $n_{t'}-n_t$. For sufficiently large $z$ all finitely many bin memberships in the interval agree, since no positive power boundary of one base is a power of the other. The $a$-bin boundaries themselves shift exactly. For each $0\le r\le h$ also require

$$
 n_{t'+r}-n_{t'}=n_{t+r}-n_t,\quad
 |\theta_{t'+r}-\theta_{t+r}|<a^{-z}.
$$

These hold for all sufficiently large $z$ by avoiding the finitely many rotation wrap points. Membership of a $b$-term above the lower cutoff $t+r+R$ is stable for **all** integer offsets $j$ relative to $n_{t+r}$, since this is just a threshold on $j$ and its boundary is not integral.

The residues agree. The signs in the finite interval agree for large $z$ by (7) and continuity, with the following treatment of zeros. Every zero sublist in these high bins decomposes into minimal zero lists. By Lemma 1 these are pure. Each pure zero persists exactly under the shifts. Thus there are no isolated cross-base zeros to invalidate continuity. For every bad cut of the interval choose one fixed reduced witness. The same strict inequalities for that witness persist, even if it extends beyond the interval.

**The difficult direction is preserving a good cut.** Fix such a cut $u=t+r$, with corresponding $u'=t'+r$. Let $P$ be an integer greater than $2L$. We claim that for large $z$ no reduced witness at $u'$ can have largest bin $u'+d$ with $R\le d\le Pz$.

Transport any proposed witness back to $u$ using its offsets. It stays above the required lower cutoff. It stays reduced too, since any minimal zero at the original location would be pure and would therefore be a zero at the copy. Its top bin differs from $u+d$ by at most a fixed constant $c_2$ because the normalized $b$-powers change by at most a factor $b$. By (2) we have at the original location

$$
 |f(\theta_u)|\ge
 a^{d-c_2-C_0 \log^k(u+d+c_2+3)}. \tag{9}
$$

On the other hand, since each normalized term at the proposed copy has size at most $H a^{d+1}$, the mean value theorem gives

$$
 |f(\theta_u)-f(\theta_{u'})|\le C_6 a^{d-z}. \tag{10}
$$

Here $u$ is fixed. For $d$ above a fixed bound depending on $u$, the right side of (9) is greater than $2D$. Uniformly for those $d\le Pz$, the ratio of (10) to the lower bound (9) is at most

$$
 C_6 a^{-z+c_2+C_0\log^k(u+Pz+c_2+3)}=o(1).
$$

This contradicts a witness of magnitude below $D$ at the copy. For the bounded remaining $d$ there are only finitely many templates. At the original good cut all the transported reduced sums exceed $D$ in normalized magnitude. The same holds near it by strictness and continuity. This proves the claim. The order of quantifiers matters here. First fix the original finite interval, then let $z$ grow.

Only potential new bad witnesses with $d>Pz$ remain. By (6), the upper density of starts lost to any of them, over all cuts of the interval, is at most

$$
 (h+1) C_4 a^{-Pz/(2L)}=o(a^{-z}).
$$

This is strictly smaller than the density in (8) for large enough $z$. The remaining starts have positive lower density and reproduce the full diagram. $\square$

This argument does not assume that the good phases contain an open interval. It uses a different, shrinking phase neighborhood for each precision and subtracts a quantitatively smaller exceptional set.

## 6. From arbitrary quantifier alternations to one recurrent word

List all good cuts at or above $T$ in increasing order as $g_0,g_1,\ldots$. By Sections 4–5 this list is infinite and computable. Call $[g_i,g_{i+1})$ a standard block of bins. Each block contains a finite computable nonempty set of points, including a tagged $a$-power in every bin. The lengths can be unbounded.

For an input $\mathbf x$ choose $s$ effectively so that the absolute value of every parameter part $c(\mathbf x)$ is at most $a^{g_s}$. Use one initial block containing every bin below $g_s$, with an additional distinguished point for the parameter terms, then the standard blocks beginning at $g_s$. Index these blocks by $0,1,\ldots$.

**Splitting a sign.** For one sign test, list the distinct occupied block numbers in order, always including block 0 for the parameter term, even if it is zero. Join successive occupied numbers into runs when their difference is at most $R$. Each run has block diameter at most $kR$. At a gap greater than $R$, let $t$ be the start of the first block after the last low occupied block. There are at least $R$ whole nonempty blocks of bins before the first high block. Thus the low terms lie below bin $t$ and the high terms begin in bins at least $t+R$. The absolute magnitude of the low sum including its parameter is at most $(kH+1)a^t<D a^t$. The boundary $t$ is good. Hence the highest run with nonzero sum determines the sign of the whole sum. If no such run exists the total is zero.

All ways to group a fixed finite tuple into runs and to express bounded differences between their block numbers are first-order tests in the order of the blocks. The signs inside a run are computable local tests on actual points in a bounded window. Outside block zero they use only the homogeneous signs in the diagram. Congruences need only the residues. A local test that uses a parameter includes the distinguished point.

**Projection.** For clarity, the following invariant tracks which colors may be used. Keep Boolean combinations of

* word formulas on the block numbers of the current free points, using order and finitely many unary colors, and
* tests on nonempty tuples of points, false outside a fixed block diameter $r$, computable inside it using a bounded neighborhood of those blocks.

Away from an effectively bounded initial part, a local rule only reads the finite diagram on its window, the positions of the points there, and the block dividers. It cannot inspect the absolute bin or block number. A tail color likewise only reads a bounded window of whole blocks. The window bound is in **blocks**, not in the number of powers. The initial representation above has these properties. Local rules for points below are transported along the point correspondence of Lemma 4, including every power in every intervening bin.

To eliminate one existential point $p$, distribute over disjunction and consider a conjunction. Enlarge $r$ to cover every local test. Separate all other free points, including the distinguished point, into near and far according to distance at most $r$ from the block of $p$. For each near point specify its exact signed block difference. These finite case conditions belong to the word language. Every local atom containing $p$ and a far point is false, with its negation true. Leave local literals independent of $p$ outside.

If a near point exists, the block of $p$ is fixed uniquely by its specified offset. Quantify that block number in the word condition, including the offset constraints. Separately search all points of the required sort in the determined block jointly for the remaining local literals. The two projections agree on the block because it was unique. The latter search is a local rule on the near tuple, of diameter at most $2r$, taken false outside the specified relative configuration. If there is no near point, only unary local tests on $p$ remain. Their joint existential search in one block defines a new unary color used before quantifying the block number. A sort restriction or an empty conjunction is handled by the same search.

Each search enlarges the neighborhood by only a fixed number of blocks and uses finite diagrams there. If a window would reach the initial block, evaluate it directly as part of the exceptional prefix. Negation requires no new projection. At the end, tests of the distinguished point alone go into colors of block 0, whose location is the least word position. This proves the claimed invariant for arbitrary quantifier alternation.

**One common tail.** Take a computable window radius $h$ large enough for all resulting tail colors. Enlarge the exceptional prefix through at least block $h$ as needed, with a bound independent of the numerical input. Define a common infinite color word $W$ by applying the tail rules around standard blocks of indices $h,h+1,\ldots$ in the list starting at $g_0$. An input therefore gives a computable finite color prefix followed by $W[i:]$ for a computable $i$. Indeed actual block $j\ge1$ has standard index $s+j-1$, so for sufficiently late $j$ its color is exactly $W[s+j-1-h]$.

Every finite factor of $W$ occurs arbitrarily late. Take the whole finite interval of bins needed by its finitely many windows, including the final right boundary and the first left boundary. Lemma 4 repeats its diagram arbitrarily late, including the good bits at **all** intervening bins. The matched good cuts are therefore consecutive where required. The matched blocks have exactly the same lengths and local tests, so the factor repeats. This is recurrence, with no assertion of bounded return times.

## 7. A single batch of halting questions

Apply the effective Büchi and McNaughton theorems to the word sentence to obtain a complete deterministic Muller automaton, with state set $Q_*$ and acceptance condition on the set of states visited infinitely often. This is the standard effective translation of monadic second-order logic on infinite words, used here just for first-order word logic. See [Thomas, Languages, Automata, and Logic](https://www.labri.fr/perso/anca/Logic/thomas96_handbook.pdf). For the recurrence context see also [Kuske, Liu and Moskvina, §3](https://arxiv.org/abs/1712.03759). We give the specific oracle and compilation argument.

For a finite word $v$ write $Q_*v$ for its image and call the size of that image the rank. Choose any nonempty factor $w$ of the common word $W$ of minimum rank, and put $I=Q_*w$. At the ends of any two occurrences of $w$ in increasing order, the transition from the first end to the second maps $I$ bijectively to $I$. Indeed the entire factor from the first start to the second end starts and ends with $w$, even when the occurrences overlap. Its image is contained in $I$ and cannot have smaller rank.

**Lemma 5.** Begin just after one chosen occurrence, in any state of $I$. Every state ever visited from this point occurs infinitely often.

**Proof.** Write $p$ for the starting end position, with positions understood as cuts between letters. There are arbitrarily late ends $q$ of copies of $w$ at which arbitrarily long prefixes of $W[p:]$ reappear. Apply recurrence to $w$ followed by those prefixes. The transition from $p$ to $q$ on $I$ is a permutation. By finiteness some permutation $\pi$ occurs for arbitrarily large matching lengths at arbitrarily late ends.

We spell out why **identity** returns occur. For permutations $\sigma,\tau$ with this long-return property, first choose a $\tau$-return at displacement $d$ matching the next $n$ letters. Now take an arbitrarily late $\sigma$-return matching at least $d+n+|w|$ letters, choosing $d\ge|w|$. Following it by $d$ more letters repeats the transition for $\tau$, ends with $w$, and matches the next $n$ letters at $p$. Thus the property holds for the composed permutation. Taking a positive power of $\pi$ gives the identity. Every finite initial run from the chosen state is reproduced arbitrarily late. $\square$

**The nonadaptive questions.** For each $1\le r\le |Q_*|$, simultaneously ask $K$ the following questions about ordinary searches.

1. Does a nonempty factor of $W$ of rank at most $r$ occur?
2. For every $p,q\in Q_*$, run the following partial algorithm. Find the first such factor by increasing end position and then increasing start position. From its end in state $p$, follow $W$ and halt if state $q$ is ever reached, including at the starting end. Does this algorithm halt?

The second search does its own first search internally. All questions have computably generated program codes **before any oracle reply**. There are at most $|Q_*|(1+|Q_*|^2)$ of them. Take the least successful $r$ in part 1. Its chosen factor $w$ and end $p_0$ can now be found by ordinary search. For each state in $I$ the part 2 replies give the exact infinitely recurring state set by Lemma 5. Store its Muller acceptance bit.

**Compilation.** On any numerical input compute the exceptional prefix and its resulting state and suffix index $i$. Simulate from there until the end of a new occurrence of $w$ wholly inside that suffix and later than $p_0$. It must occur by recurrence. The state now lies in $I$. In parallel, or by finite resimulation, advance the runs from all states of $I$ at $p_0$ to this same absolute end in $W$. Their images cover $I$ bijectively. Take the stored bit for the matching run. Identical states at the same absolute time have identical futures, which proves correctness. This ordinary program requires no oracle on any input.

**Truth tables require a total combining rule.** There is a subtle distinction between the batch compiler above and truth-table reducibility in the strict sense. In the compiler, the ordinary search for a factor after the batch is guaranteed to terminate on the true replies. An invented positive reply at too small a rank could prevent that search from terminating. For **sentences**, use the following direct batch to avoid the issue entirely.

Compute the actual finite prefix for this sentence and the starting state on $W[i:]$. For each rank threshold $r$ ask whether a factor of rank at most $r$ occurs wholly in $W[i:]$. For each $r$ and each state $q$ ask whether the actual run from that starting state visits $q$ at or after the end of some such factor. Each is an ordinary existential search. Take the least successful $r$ on the supplied bits, returning a fixed default if none succeeds. The bits for that row determine a set of states, and a finite lookup of the Muller condition returns the answer. Default also on malformed tables. This rule is total on arbitrary replies and uses no search after reading them. On true replies the minimum is the same as on $W$ by recurrence. Lemma 5 applied to the first such end shows that this row records exactly the infinitely recurring states. This proves the strict truth-table upper bound.

The compiler too can have a total code-producing rule on arbitrary bit tables. Emit ordinary code containing the selected row, with the factor search inside the emitted program. Return trivial code if no row is selected. Solvers are required to be total and correct for the truthful oracle replies. The separate sentence construction above never needs to execute arbitrary such code on fictitious answers.

## 8. Matching lower bound and consequences

Hieronymi and Schulz give an effective halting reduction for the two predicates in [their proof of Theorem B, §3](https://arxiv.org/pdf/2110.11858). For precision, the point needed is stronger than mere undecidability. Their Lemma 3.20 supplies arbitrarily large finite squares carrying any prescribed fixed finite tuple of subsets, with the grid axes and cell colors given by effective first-order formulas. The grid parameters are quantified, so the reduction need not compute parameters realizing a pattern.

Equivalently, use the grid to write the finite local rules of a deterministic one-sided tape machine. Require a nonempty finite rectangle, a total disjoint symbol labeling including blanks, one head with a state in each time row, blank initial tape with initial head at the left, and the halting state at the last time. Use the actual machine rules at every nonfinal time including persistence of cells away from the head, forbidding moves out of the encoded tape. Use the machine's fixed left-end convention and make the halting configuration stationary. A real halting computation fits a sufficiently large square, padding with stationary rows. Conversely every such labeled rectangle is a genuine computation prefix by induction on its rows. This uniform finite prescription gives $K\le_m\mathrm{Th}(\mathcal P_{a,b})$.

Given any truth-table reduction to $K$, produce the finite list of corresponding sentences. Evaluate the total Boolean rule on every possible answer vector to form a propositional combination of them, including the constant cases. This is a many-one reduction to sentence truth. A compiler also computes sentence truth by executing the emitted solver on the empty assignment. This proves the claimed lower bounds and completes the argument.

### A single recurrence and a further prediction

The single sequence

$$
 f(2n)=2a^n,\qquad f(2n+1)=2b^n+1
$$

is annihilated by $(X^2-a)(X^2-b)(X^2-1)$ in the shift. On its range $P$, the tests $P(2x)$ and $P(2x+1)$ recover the two predicates. Conversely one defines the tagged range from those predicates by a finite disjunction and existential quantification. The translations are effective and uniform on assignments. Thus the proposed theorem would give a single constant-coefficient recurrence range with computable fixed queries and full theory of degree exactly $\mathbf 0'$. In particular the proposed three-way division into decidable, exactly two jumps, and multiplication-defining cases would fail even for actual linear recurrence ranges. Multiplication would give an effective translation of true arithmetic, impossible at this degree.

There is also a testable restriction on attempts to code infinitude. For a fixed finite collection of power comparisons as in Section 5, every sufficiently late **finite** diagram enriched with good-cut information recurs at positive lower density of bin starts. The threshold is for the vocabulary and coefficient bounds, not for individual diagrams. This does not claim that every definable subset of the natural numbers has positive density or that the recurrence is syndetic.

### What the argument does not say

The proof on this page addresses two full independent power predicates. By itself it does not assert a similar bound for arbitrary selections of powers, polynomially weighted powers, more than two independent bases, or non-real dominant roots. In (7) there is one phase and a single monotone exponential term after grouping. For weighted powers, even the coefficients would change under translation. A general classification or an algorithm for all recurrence presentations remains open here.

### Review priorities

1. Try to produce a mixed zero sublist escaping Lemma 1, especially for bases sharing primes. Check all uses of effectivity in choosing $R,T$.
2. Attack Lemma 4 by a new remote cancellation near a fixed original cut. The proof needs the polylogarithmic pointwise bound, the count of templates and the order of the limits. Recurrence of just the finite strict inequalities is insufficient.
3. Check that projecting an index cannot introduce a test of absolute block number into the local color rules. Check the first block and empty point sorts.
4. Check minimum-rank returns with overlapping occurrences, and totality on arbitrary truth tables.

### Finite diagnostics

Run `python3 -I -S -B research/two-power-degree/check.py` from the repository root. Across the base pairs (2,3), (2,5), (4,6), (6,12), the [finite checks](check.py) enumerated 417,542 signed lists through bin 24 with at most three unit-coefficient terms. All 1,252,626 sign comparisons including the three tested parameter values agreed. There were 282,908 lists split across runs. For all 729 three-state two-letter transition tables on periodic inputs with displayed period up to five, 66,366 post-minimum state tests and 172,656 synchronization checks passed.

For a concrete caution, take $a=2,b=3,k=2,H=1,R=4,t=74$. A search through bin $t+9$ finds no bad witness. Bin $t+10$ supplies $0<|2^{84}-3^{53}|<(2+\sqrt2)2^{74}$. This diagnostic uses a deliberately small $R$, not the large theoretical choice in Section 4.

These are diagnostic examples. Their bounded cut searches never certify goodness over the infinite tail. The GitHub project build and the Lean work on a different predicate do not certify these arguments. The preliminary literature check on 15 December 2026 covered the existing two-power undecidability result, existential decidability, unordered integer groups, recurrent words and bounds for linear forms in logarithms. A systematic novelty search and independent mathematical review remain necessary.
