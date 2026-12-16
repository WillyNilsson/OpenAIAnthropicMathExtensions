# One jump for two sets of powers

> For the distinct result about a single repeated quadratic, see [Two jumps for a quadratic trace sequence](Quadratic.md) and its [Lean replay](lean/README.md). The one-jump argument for two independent powers on this page is still a written proposal.

**Proposed solution · 15 December 2026 · Written proof for adversarial review**

Willy Nilsson posed the question. Claude Fable conjectured the one-jump answer and suggested sliding powers by nearly equal dilation factors. Codex developed the first proof, the local-window reduction and the finite checks. GPT-6.3 Astra supplied the two-scale transport proof and the finite menu of polynomial-time solvers used here. Codex checked and integrated these arguments, retaining the original slack $D=kH+\sqrt2$ and using every good cut. The source is Astra's strategy note 0143 in the fixed-query research run. The block projection builds on [the fixed-query note, §2](../frontier/decision/v8/fixed-query-v8.tex). The proof here is self-contained relative to the named classical theorems and the known lower bound. It has not been verified by Lean or independently reviewed by a human expert. No priority claim is made.

**Follow-up.** The [extension note](Extensions.md) proposes the Turing bound for any finite number of full power predicates, and an upper bound for algebraic exponential sums with equal growth within each branch. It treats polynomial weights separately and distinguishes the stronger effective conclusion from the classical argument. Its proof has its own open review obligations.

**Synchronized indices.** A [further proposal](Synchrony.md) examines what happens when different powers must use the same exponent, starting with the single range of $2^n+3^n$. Its proposed extension to simple recurrences requires a separate projection argument and should be assessed independently.

**Classification project.** The [classification map and prototype](Classification.md) consider repeated roots, several branches hidden in one predicate, ordinary indexing and polynomial masks. Read that map first for the scope of the proposed case procedure and the exceptions still open. Separate notes contain the [Pisot tests](Pisot.md), [two-computation transfer](Frames.md) and [thin-observation obstruction](Thin.md).

**Current handoff.** The [quadratic theorem](Quadratic.md) now has an end-to-end [Lean proof](lean/README.md). Each fixed query is computable. Truth and compilation for the single predicate $n(\beta^n+\gamma^n)$ have degree $0''$. Even closed sentences using only addition, order and membership with fixed bounds on variable references and nested negations suffice for the lower bound. [Thin §§5–11](Thin.md) give a compiler argument, a checked recovery rule for time residues modulo powers of five, an obstruction for parity, and a separate two-jump construction using a chosen rotation.

**Other recent results.** [Neutral.md](Neutral.md) gives the proposed first-order argument for mixed neutral and expanding conjugates. [Curves.md](Curves.md) treats exponential gaps and rare observations near a curved zero set. The [expanded Lean replay](lean/README.md) includes the integer logarithm law, a smaller quotient test, incidence estimates, iteration and two guard lemmas. The full lower argument and the curved-target theorem remain written proposals.

**Update, 16 December 2026.** [Upper.md](Upper.md) and the [replay package](lean/README.md) give the specialized Lean upper bound for the repeated real quadratic. [Section 9](Quadratic.md#9-from-the-network-to-closed-sentences) gives the matching lower bound. [Rotation.md](Rotation.md) recovers a rotating state from five observed values in the Gaussian example and gives a conditional case analysis through order four. [Recovery.md](Recovery.md) treats arbitrary multiplicities and finite pools of exponential ranges under explicit visibility hypotheses. [Synchrony §4](Synchrony.md) corrects the treatment of input parameters after a second AI reading.

**Real quadratic proof.** Start at [Period.md](Period.md) for the quadratic trace predicate and [Rigidity.md](Rigidity.md) for the arithmetic lemma that removes the central-word growth assumption. [Growth.md](Growth.md) gives the separate Subspace Theorem estimates. The original general argument needs expert review. The [quadratic proof](Quadratic.md) uses a shorter route.

## 1. Statement

Let $2\le a<b$ be multiplicatively independent integers, so $a^i\ne b^j$ for all positive integers $i,j$. Throughout, $\mathbb N$ includes zero. Let

$$
\mathcal P_{a,b}=(\mathbb N;0,1,+,<,a^{\mathbb N},b^{\mathbb N})
$$

with two **unary predicates**, and let $K$ be ordinary halting. A compiler accepts a first-order formula and returns ordinary code that decides its truth on every assignment to its free variables. Only compilation may consult an oracle.

**Proposed theorem.** Sentence truth for $\mathcal P_{a,b}$ is truth-table reducible to $K$ and many-one complete for the class of sets truth-table reducible to $K$. Its Turing degree is exactly $\mathbf 0'$. There is a compiler using one finite nonadaptive batch of halting questions, and any oracle implementing a compiler computes $K$. For each fixed formula, every solver in the computable finite menu from which the compiler selects runs in polynomial time in the binary input length. The upper constructions are effective in the bases under the independence assumption.

Thus for $a=2,b=3$, every fixed query is computable, the whole theory is undecidable, and a single halting oracle suffices. The exact degree differs from the proposed degree for the predicate $\{n2^n\}$. This would separate two forms of nonuniformity even among linear recurrence ranges.

### Motivation and scope

[Hieronymi and Schulz, Theorem B and its proof](https://arxiv.org/pdf/2110.11858) give the lower bound. [Karimov, Luca, Nieuwveld, Ouaknine and Worrell](https://arxiv.org/abs/2407.05191) treat the existential fragment. Their ordered-integer result includes the natural-number fragment by restricting quantifiers. [Hieronymi, Reitmeir and Wang](https://arxiv.org/abs/2602.19602) treat the **unordered** additive group of integers. Keeping the domain and order straight is essential.

Sliding every solution fails already for $b^r x=a^s y$, where $x$ is an $a$-power and $y$ a $b$-power. Here $r,s$ are fixed natural numbers, the coefficients are shorthand for repeated addition, and the unique pair is $(a^s,b^r)$. This can be arbitrarily far out as the formula varies. The replacement is to repeat whole finite diagrams **after a formula-dependent threshold**. This includes repeating which boundaries are safe against all cancellations, even ones involving powers outside the copied interval.

Here is the route.

1. For a fixed number of summands, linear forms in logarithms confine dangerous cancellations to an effective polylogarithmic range of exponent differences.
2. Two uses of the same lower bound preserve safe cuts on near returns of the rotation. Every fixed late diagram has copies at controlled distances.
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

**Auxiliary observation.** In a reduced list using just one base, the absolute sum is at least $\eta$ times its largest power, where $\eta=(2H)^{-(k-1)}$.

**Proof.** Sort powers decreasingly. When a term of power $z$ is added to a subtotal of magnitude $V$, either its magnitude is at most $V/2$, or $z>V/(2H)$. In the second case the new nonzero subtotal is divisible by $z$. In either case it has magnitude at least $V/(2H)$. Iterate. $\square$

## 4. One starting cut and controlled returns

Keep $D=kH+\sqrt 2$, so $D>kH+1$ and $Da^t$ is never integral. Set $L(M)=C_0\log^k(M+3)$ from Lemma 1, increasing the constant if necessary. At width $R$ call the boundary before bin $t$ good if every nonzero sum of the allowed terms from bins at least $t+R$ has magnitude greater than $Da^t$.

A bad cut has a reduced witness, by deletion of vanishing subsums. For such a witness with largest bin $N$, Lemma 1 gives

$$
 N-L(N)\le t+\log_a D. \tag{5}
$$

Find an effective $N_1$ with $L(N)\le N/2$ for all $N\ge N_1$. Thus it suffices to search through bin $\max(N_1,2t+2\lceil\log_a D\rceil)$. These finite tests can use exact comparisons by squaring. For a fixed formula, deciding goodness takes time polynomial in $1+t$ since the number of powers and their bit lengths are $O(1+t)$ and the number of slots is fixed.

Choose $T>M_0+2$ effectively beyond all residue preperiods for either sort. Compute a common positive exponent period $P$ by iterating multiplication on the finite residue sets. Choose $R$ large enough to put $T+R$ beyond the search bound for $T$. Then $T$ itself is good. We need only this first good cut to obtain all the others.

**Lemma 2 (simultaneous returns).** There is $\eta>0$ such that for every sufficiently large real $X$ there are positive integers $h,l$ divisible by $P$ with

$$
 X\le h\le 2X,\qquad |\lambda-1|\le h^{-\eta},\qquad \lambda=b^l/a^h. \tag{6}
$$

**Proof.** Put $N=\lfloor X/P\rfloor$. By Dirichlet approximation, $1\le q\le N$ and $p\in\mathbb Z$ exist with $|q\alpha-p|\le 1/N$. By (4), $q\ge(cN)^{1/L_*}$ where $L_*$ denotes the exponent in (4), distinct from the loss function $L(\cdot)$. In particular $p>0$ eventually. Take $r=\lceil X/(Pq)\rceil$, $h=Prq$, $l=Prp$. Then $X\le h<X+Pq\le2X$ and

$$
 |h\alpha-l|\le Pr/N\le (X/q+P)/N=O(X^{-1/L_*}).
$$

Exponentiate and take $\eta=1/(2L_*)$. $\square$

## 5. Astra's two applications of the loss bound

**Lemma 3 (transport of good cuts).** For each fixed $t\ge T$, along all sufficiently large pairs in (6), cut $t+h$ is good exactly when cut $t$ is good.

**Proof.** Shift $a$-exponents by $h$ and $b$-exponents by $l$. After division by $a^h$ this leaves the first group unchanged and multiplies the second by $\lambda$. At any fixed positive boundary $a^u$, the two nearest $b$-powers straddle it strictly. Thus membership above the boundary corresponds in both directions for large shifts. In particular pulling back from the high domain of $t+h$ gives precisely the high domain of $t$. If $t$ is bad its fixed strict witness persists by continuity.

Suppose $t$ is good but a sequence of arbitrarily large shifts gives bad copies. Choose reduced bad witnesses at the copies. Denote the largest bin there by $N$ and put $M=N-h$. The first application of Lemma 1, through (5), gives

$$
 M\le t+\log_a D+L(h+M).
$$

Eventually $M\le h$, since otherwise $M\le t+\log_a D+L(2M)$ is impossible as $M$ grows. Therefore

$$
 M\le t+\log_a D+L(2h). \tag{7}
$$

Pull the witness back. Its top bin $M'$ differs from $M$ by at most one for large shifts. It remains reduced. A pure zero would persist in the copy, and a minimal mixed zero is impossible past $M_0$. Let $S=A+B'$ be the original sum grouped by base and $S'=A+\lambda B'$ the normalized copied sum. The second application of Lemma 1 is at the **much smaller** scale $M'$:

$$
 |S|\ge a^{M'-L(M')},\qquad
 \frac{|S'-S|}{|S|}\le akH h^{-\eta}a^{L(M')}. \tag{8}
$$

By (7), with the original $t$ fixed,

$$
 L(M')\le L(t+\lceil\log_aD\rceil+2+L(2h))
 =O((1+\log\log h)^k)=o(\log h).
$$

Thus (8) tends to zero uniformly over the proposed witnesses. If $M'$ is unbounded, take a subsequence tending to infinity. Then $|S|$ tends to infinity too, contradicting $|S'|<Da^t$. If $M'$ is bounded, only finitely many original witnesses are possible. Goodness gives a strict positive margin above $Da^t$ for each, again a contradiction. $\square$

**Lemma 4 (diagram returns).** For every fixed finite interval of bins starting at or above $T$, and every sufficiently large $X$, its entire diagram repeats under some translation by $h\in[X,2X]$. The diagram records the tagged powers, their individual residues, the homogeneous signs across the interval on every allowed tuple, and the good bits at each bin.

**Proof.** Use Lemma 2. The same shift works eventually at every one of the finitely many bin boundaries by the strict boundary argument. Exponent shifts preserve the residues. Each nonzero homogeneous test keeps its sign by continuity. A zero splits into minimal zeros, all pure by Lemma 1, and so stays exactly zero. Apply Lemma 3 simultaneously at every cut of the interval. $\square$

In particular the single good cut $T$ gives arbitrarily late good cuts. The [earlier density proof](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/26269c0717d8dd590c061834e8d15786efda772d/research/two-power-degree/README.md) remains available for comparison. The present argument requires only the return estimate, not the density statement.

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

**Astra's finite menu of solvers.** For each rank threshold $1\le r\le |Q_*|$ ask whether $W$ has a nonempty factor of rank at most $r$. For every $r$ and each pair of states $p,q$, ask if the run from $p$ at time zero ever visits $q$ at or after the end of some factor of rank at most $r$. These are ordinary existential searches. For the least successful $r$, Lemma 5 shows that the visited sets in this row are precisely the recurrent state sets, giving the Muller verdict vector of all reference runs from time zero. Use a fixed default on malformed or empty replies. The number of questions is at most $|Q_*|(1+|Q_*|^2)$.

For **each** Boolean verdict vector emit a program as follows. On input compute its exceptional prefix and resulting state at absolute suffix time $i$ in $W$. Simulate its run and all time-zero reference runs until an agreement at a common absolute time at least $i$. Use the stored bit for the matching reference. Agreement gives identical futures. Termination is independent of the vector. Indeed take any prefix of $W$ attaining minimum rank. Such a prefix exists by extending a minimum-rank factor left to the origin. At the end of a copy starting at or after $i$, the image from time zero is contained in the image of that prefix and cannot be smaller. The input run therefore matches a reference there at the latest. The search algorithm does not have to know this prefix. The truthful replies select a correct solver by a total Boolean rule. For sentence truth the same procedure is a strict truth table, since each candidate terminates even on invented answers.

### Polynomial time for each fixed query

Let $n$ be the total binary input length. Parameter contributions are bounded by $C2^n$ for a fixed formula. Use the first good boundary above a sufficient bin threshold of size $O(1+n)$. Lemma 4 applied to the first good cut puts that boundary at $O(1+n)$. Applying it to a fixed diagram containing enough subsequent good cuts does the same for the fixed number of extra blocks needed in the exceptional prefix.

Fix a minimum-rank prefix of $W$ for the termination proof, extending its determining diagram by the full finite neighborhoods needed to evaluate all its colors. By Lemma 4 a copy begins beyond the input window and ends at bin coordinate $O(1+n)$. Thus the simultaneous simulation only uses bins through $O(1+n)$, including the lookahead needed for colors. Goodness up to that scale is polynomial-time by (5). There are $O(1+n)$ powers of bit size $O(1+n)$ up to that scale. Every projected color uses fixed-depth finite searches over these points, and the number of block boundaries there is linear at most. Hence every candidate takes polynomial time in binary input length on a standard bit model.

This is a fixed-formula assertion. Neither a practical combined bound nor a uniform degree of the polynomial is claimed. A computable running-time bound as a function of formula and input length does follow by executing the finite menu on all inputs up to that length. This observation relies on **all** the candidates being total.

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

A fixed finite diagram in a sufficiently late interval has a copy at some displacement between $X$ and $2X$ for every sufficiently large $X$. The threshold can depend on that diagram. This statement concerns the bin diagrams of Section 5. It does not assert a bounded gap between copies or positive density of every definable subset of the natural numbers.

### What the argument does not say

The proof on this page addresses two full independent power predicates. By itself it does not assert a similar bound for arbitrary selections of powers, polynomially weighted powers, more than two independent bases, or non-real dominant roots. In (7) there is one phase and a single monotone exponential term after grouping. For weighted powers, even the coefficients would change under translation. A general classification or an algorithm for all recurrence presentations remains open here.

### Review priorities

1. Try to produce a mixed zero sublist escaping Lemma 1, especially for bases sharing primes. Check all uses of effectivity in choosing $R,T$.
2. Attack Lemma 3 by a remote cancellation at a translated cut. Check the two different scales at which Lemma 1 is applied and the uniformity of (8). Recurrence of just the finite strict inequalities is insufficient.
3. Check that projecting an index cannot introduce a test of absolute block number into the local color rules. Check the first block and empty point sorts.
4. Check minimum-rank returns with overlapping occurrences, totality for every proposed verdict vector and the time bound when the input ends just before a long block.

### Finite diagnostics

Run `python3 -I -S -B research/two-power-degree/check.py` from the repository root. Across the base pairs (2,3), (2,5), (4,6), (6,12), the [finite checks](check.py) enumerated 417,542 signed lists through bin 24 with at most three unit-coefficient terms. All 1,252,626 sign comparisons including the three tested parameter values agreed. There were 282,908 lists split across runs. For all 729 three-state two-letter transition tables on periodic inputs with displayed period up to five, 66,366 post-minimum state tests and 172,656 synchronization checks passed.

For a concrete caution, take $a=2,b=3,k=2,H=1,R=4,t=74$. A search through bin $t+9$ finds no bad witness. Bin $t+10$ supplies $0<|2^{84}-3^{53}|<(2+\sqrt2)2^{74}$. This diagnostic uses a deliberately small $R$, not the large theoretical choice in Section 4.

These are diagnostic examples. Their bounded cut searches never certify goodness over the infinite tail. The GitHub project build and the Lean work on a different predicate do not certify these arguments. The preliminary literature check on 15 December 2026 covered the existing two-power undecidability result, existential decidability, unordered integer groups, recurrent words and bounds for linear forms in logarithms. A systematic novelty search and independent mathematical review remain necessary.
