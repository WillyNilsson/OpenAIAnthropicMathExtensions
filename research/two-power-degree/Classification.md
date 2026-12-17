# Classification after an integer-power stride

**Working theorem for scrutiny · 15 December 2026**

Willy Nilsson asked for a classification of the computational power of recurrence ranges. Codex developed the following argument and case procedure as an extension of the two-power and synchronized-scale notes. GPT-6.3 Astra independently investigated repeated-root recovery, polynomial masks and Pisot roots. This document gives a separate proof for the integer-power case. It does not rely on the proposed general repeated-root recovery. The mathematical status is a written proposal, conditional where indicated. Neither finite diagnostics nor the repository's existing Lean development certify this theorem.

## 1. Scope and answer

Work over the additive natural numbers with $0,1,<$ and a fixed finite collection of unary predicates. Each predicate is a finite union of **nonnegative ranges** of integer sequences satisfying monic integral linear recurrences. Multiplicities are unrestricted. Assume that **each nonzero active root has a positive integral power in the rational integers**. This includes negative integer roots, all integer roots with arbitrary multiplicity, roots of unity and examples such as $\pm\sqrt{2}$. The user of the structure does not get the order of the enumeration, the branch labels or the indices.

The degree is the Turing degree of first-order sentence truth. In the first three cases fixed formulas with numerical inputs have ordinary deciders. The least degree needed to produce those programs from the formulas is also the displayed degree. In the last case multiplication on the underlying natural numbers is definable, so some fixed queries are already noncomputable.

After the preprocessing below each surviving growing branch has the form

$$
 F(n)=Q(n)+\sum_{b\in S}P_b(n)b^n ,
 \qquad 2\le b\in\mathbb Z,\quad P_b,Q\in\mathbb Q[X],
$$

where the finite set $S$ can be empty, no displayed $P_b$ is zero, and the leading sign at the largest base is positive. Let **indexed** mean that some surviving exponential branch has a nonconstant affine $Q$. Let **weighted** mean that some $P_b$ is nonconstant. Let **independent** mean that among the surviving exponential bases, across all predicates and branches, some pair has no common positive power.

Apply the rows in order.

| First applicable condition | Predicted degree |
|---|---|
| A surviving $Q$ has degree at least two, including a pure polynomial branch | True arithmetic |
| Indexed, and either weighted or independent | True arithmetic |
| Weighted | Two jumps |
| Independent | One jump |
| Otherwise | Decidable |

The upper bounds in the middle rows invoke [the fixed-query manuscript, Theorem 1.2](../frontier/decision/v8/fixed-query-v8.tex) and [the synchronized-scale proposal](Synchrony.md), respectively. The two-jump lower bound invokes the same manuscript's theorem for $nB^n$. Thus the table is a conditional classification, with the classification argument below separated from those prior obligations. The one-jump lower bound is the machine-grid reduction of [Hieronymi and Schulz](https://arxiv.org/abs/2110.11858). The bottom row uses the classical decidability of addition with one fixed-base exponential function (see [Benedikt, Chistikov and Mansutti](https://arxiv.org/abs/2305.03037)).

### Preprocessing is part of the rule

The hypothesis can be tested using algebraic numbers. Compute the minimal recurrence, discard the zero-root transient, and test whether the ratios of all conjugates of each nonzero root to it are roots of unity. Necessity follows by conjugation. Conversely a common multiple of the torsion orders makes each power rational, hence integral by integrality. Double that stride to remove signs. Orders of roots of unity are decidable by cyclotomic polynomials, with a bound from the field degree. Split into residue classes of the stride and collect equal bases. The coefficients are rational by uniqueness of the exponential-polynomial expansion and Galois invariance. The same normal form can be obtained by solving linear equations on initial terms. Merge the base one component into $Q$.

Keep finite exceptional initial values as explicit numerals, which do not change the degree or definability questions. Discard constant branches and tails with negative leading sign. The sign and eventual monotonicity of these real positive-base expansions follow effectively by dominance, since ratios of the smaller exponentials to the largest decay geometrically up to polynomial factors.

For **each named predicate separately**, the union of its growing affine branches with no exponential term is eventually a finite union of residue classes. Their integer-valued affine slopes and intercepts are integers. Remove the covered classes on a tail. This loses no information, since that entire eventual mask is Presburger-definable. The remaining branches can each be split by index progressions into covered and uncovered parts by eventual periodicity modulo the mask modulus. Indeed the integral recurrence state modulo that modulus is finite. Discard the covered parts and rewrite the others in the displayed form. Recompute the three tests on those survivors only. One mask does not erase a separately named predicate.

For example, the union of the ranges of $n$ and $n2^n$ is all of $\mathbb N$, even though the second list by itself has the proposed two-jump degree. This union itself has a single linear recurrence presentation by interlacing. Merely seeing a repeated root in a characteristic polynomial cannot settle the question.

## 2. A polynomial range amongst faster terms

Fix a cleaned predicate containing a pure polynomial branch of smallest degree $d\ge2$ and let $P$ be one such polynomial. Its leading coefficient is positive. Write $C=P^{(d)}>0$. We prove that the pool defines multiplication, even without the individual branch labels.

Take $L$ larger than $d^2$ times the number of branches and larger than $d+1$. Consider packets of $L$ strictly increasing values of the predicate, with at most a fixed number $K_0$ of predicate values in their closed span. Require the packet to equal the evaluations of a polynomial $F(t)$ of degree $d$ with $F^{(d)}=C$ at $t=0,\ldots,L-1$. These are fixed rational linear conditions on the slots, by interpolation. The counting bound is a first-order condition since $K_0$ is fixed.

Every sufficiently late genuine consecutive $P$-packet meets this bound for a common $K_0$. Its length as a real interval is $O(x^{1-1/d})$ at starting value $x$. A polynomial of degree $d'\ge d$ has gaps of order $x^{1-1/d'}$ in this region and an exponential branch has successive ratios bounded away from one. Conversely **any** interval beginning at $x$ with at most $K_0$ predicate points has length $O(x^{1-1/d})$ by using the next $K_0+1$ points of $P$. Thus for large $x$ each higher-degree or exponential branch occurs at most once in such a packet.

Assign each slot a branch producing it. More than $d^2$ slots must come from one degree-$d$ polynomial $G$. On them the entries have the form $G(n+s_j)$, where $n$ is the first of those indices and $0\le s_j\le K_0$ since $G$ is eventually strictly increasing and all its intervening terms belong to the pool. There are finitely many choices of branch, slot subset and offsets.

Fix one such pattern occurring for unbounded starts. Interpolating from any $d+1$ of its slots gives a polynomial $F_n(t)$ in $t$ of degree at most $d$ with coefficients polynomial in $n$. On all selected slots the identities $F_n(j)=G(n+s_j)$ hold for infinitely many $n$, hence identically. The coefficient of $n^{d-1}$ expresses $s_j$ as the value at $j$ of a polynomial $S(t)$ of degree at most $d$. Then $F_0(t)$ and $G(S(t))$ agree on more than $d^2$ slots and have degrees at most $d^2$. They are identical. Strict increase at the selected slots forces $S$ nonconstant, and comparison of degrees makes it affine. Interpolation now gives $F_n(t)=G(n+S(t))$ identically. The finitely many patterns having only bounded starts can be excluded by a fixed threshold.

Set $X=F_n^{(d-1)}(0)$ and $Y=F_n^{(d-2)}(0)$. These are rational linear readings. For every remaining packet,

$$
 2 C Y-X^2=\kappa
$$

for one of finitely many rational constants. Indeed translating a degree-$d$ polynomial with top derivative $C$ preserves this expression, and each pattern just translates the fixed polynomial $G(S(t))$. Genuine $P$-packets give $X=Cn+X_0$ for a fixed rational $X_0$.

To define the square graph, choose a large fixed integer $M$. Require $X=CMz+X_0$ and

$$
 \left|2 C Y-X_0^2-2 C M X_0 z-C^2 M^2 w\right|\le K_1 ,
$$

where $K_1$ bounds all the absolute constants above and $C^2M^2>2K_1$. This forces $w=z^2$ and every sufficiently large $z$ has a witness from the genuine packet at $Mz$. Guard the finite exceptions separately. Every displayed variable coefficient in the definition has been replaced by a fixed rational constant. Multiplication follows by polarization.

The existence of a tail threshold suffices here. The algorithm selecting the degree class needs only the list of visible degrees.

## 3. Recovering a whole state from an unlabelled exponential pool

Assume no pure polynomial branch remains. Let $F$ be any surviving branch of one predicate with dominant integer base $b>1$. Let $A$ be the invertible-over-$\mathbb Q$ companion transition on its minimal state of $r$ consecutive values, and $v$ its state at zero. Write $d_*$ for an upper bound on the minimal orders of all the branches in the pool.

**Packet lemma.** The set of states $\{A^n v:n\ge0\}$ is first-order definable, up to finite adjustments, in the unlabelled pool. Signed coordinates can be represented by ordinary differences.

### 3.1. Reducing possible false packets to finitely many rays

Choose a packet length $L$ large enough that on coloring its slots by the branches some branch receives at least $r+d_*+1$ slots. Require all $L$ consecutive candidate values to be in the predicate above a large threshold, obey the recurrence of $F$, and have successive ratios in a small fixed rational interval around $b$. Such comparisons are additive. Genuine late packets pass. The candidate extends uniquely to a real exponential polynomial $H(j)$ on all real $j$ in the span of the functions $j^i a^j$ for the roots and multiplicities of $F$. This uses the positivity of every remaining base, including a possible root 1.

On the selected slots $j$ from one branch $G$, write the entries as $G(n_j)$. The indices increase. Their differences are bounded by a fixed constant since $L$ is fixed, the tested ratios are bounded and the tail ratios of each branch are bounded below by a common number greater than one. Obtain this bound first using a coarse interval. For each of the finitely many slot and index differences $h,k>0$, the actual ratio in $G$ tends to $b_G^k$ where $b_G$ is its dominant base. Shrink the packet ratio interval and increase the threshold so that a match is possible only when $b^h=b_G^k$. This makes the selected indices affine in their slots,

$$
 n_j=n_{j_0}+\frac pq (j-j_0)
$$

for fixed positive coprime $p,q$ from a finite list.

We now have at least $r+d_*+1$ distinct real zeros of $H(t)-G(n_{j_0}+p(t-j_0)/q)$. It vanishes identically. For clarity, a nonzero combination of real exponentials times real polynomials of total dimension $D$ has at most $D-1$ distinct real zeros. Divide by one exponential and differentiate. This lowers the total dimension by one, and Rolle's theorem gives the assertion by induction, handling the constant case separately. The difference here has dimension at most $r+d_*$.

By linear independence, every transformed active base $c^{p/q}$ of $G$ belongs to the integer bases of $F$, with appropriate multiplicity. There can be no disappearance of its nonzero polynomial under a nonconstant affine change. Split $n_{j_0}=h+pm$ with $0\le h<p$. The function $G(h+p(t-j_0)/q)$ now has rational coefficients in the basis for $F$, since $c^{p/q}$ is an integer for each active $c$. The candidate state is $A^{qm}w$ for its rational initial state $w$. Thus all passing states belong to a finite union of forward rational rays of $A$. We may generate all the candidate rays from the finite lists above, including the target one. No decidability claim about which impostors occur infinitely often is required.

### 3.2. Separating different rays by fixed congruences

Choose a rational left eigenfunctional $\ell$ of $A$ at $b$ with $\ell(v)\ne0$. Indeed the minimal state is cyclic, so no nonzero left eigenfunctional can vanish there. Ignore rays with $\ell(w)=0$ by a nonzero test. Clear a fixed denominator in the functional so its values on all representatives are integers.

For a pair of representatives write $c=\ell(v), d=\ell(w)$. If $A^i v$ and $A^j w$ agree under the functional modulo $b^L-1$, then

$$
 c\equiv d b^{j-i}\pmod{b^L-1}.
$$

Use a representative $s$ of $j-i$ modulo $L$ with $|s|\le L/2$. Multiply through by $b^{-s}$ if $s<0$. For large $L$, both sides have absolute value at most $\max(|c|,|d|) b^{L/2}$, so congruence forces equality, or $c=d b^s$ as rational numbers. The exponent $s$ is unique if it exists.

If $v=A^s w$, the rays have the same tail. Otherwise take a prime modulus $M$ avoiding the determinant, all denominators and a nonzero coordinate difference between $v$ and $A^s w$. Demand agreement of the states modulo $M$ as well, clearing the fixed denominators. Choose $L$ sufficiently large and divisible by the order of $A$ in the finite invertible matrix group modulo $M$. Then $j-i\equiv s\bmod L$ forces $v\equiv A^s w\bmod M$, a contradiction. Take common choices for the finite set of rays. Crucially, invertibility of $A$ is required only modulo $M$, not modulo $b^L-1$.

The target orbit's joint residue pairs are computably periodic under these two tests. Use their finite disjunction as a filter. All genuine late states pass. Other survivors lie in rays sharing the target tail, so finitely many exceptions suffice. This proves the packet lemma. It also recovers a synchronized tuple of every component polynomial on its own base, since projections to the distinct primary factors are fixed rational linear combinations of shifts by polynomial interpolation modulo the coprime factors.

## 4. Reading the components

For an active $P_b$ of degree $d$, applying $(E-b)^d$ to its isolated term gives a nonzero rational multiple of $b^n$. If $d>0$, applying $(E-b)^{d-1}$ gives $(c+hn)b^n$ with $h\ne0$. Hence both $b^n$ and $nb^n$ are readable at the same state. Here $E$ denotes the shift. A long packet may be obtained by extending the companion equation, or each functional can be reduced modulo the recurrence polynomial.

If the $Q$ component has degree at least two, ordinary differences give the paired readings $n,n^2$ and hence multiplication. A nonconstant affine term gives the index paired with **each** exponential reading of its branch. Missing initial terms are supplied by finite formulas. Thus an indexed branch gives the graph of some $b^n$.

### A clocked grid gives multiplication

Suppose an additive structure defines the graph of $k^n$ and the range of $l^n$ for multiplicatively independent integers $k,l>1$. It defines multiplication.

The [machine-grid lemma of Hieronymi and Schulz, Lemmas 3.16 and 3.20](https://arxiv.org/pdf/2110.11858) supplies definable finite rectangular grids. On the first axis the elements are consecutive $k$-powers in an interval. A fixed formula with grid parameters can label arbitrary subsets of any finite square. Read one column. The graph of the exponential identifies the exponent of the first row and therefore every row's **ordinary offset** using only addition. Consequently a single formula with parameters defines finite sets of natural numbers and represents every finite subset. Require valid finite grid parameters, restrict to actual rows and take the empty set separately.

Now $a>0$ divides $z$ if some coded set has first element zero and last element $z$, with all consecutive differences equal to $a$. The chain is necessarily finite. Conversely the progression of multiples through $z$ supplies a witness. For $n>0$ the least positive common multiple of $n,n+1$ is $n^2+n$. This defines the square graph by addition, including zero separately. Polarization defines multiplication.

This step uses access to the graph on just **one** axis. Merely having both unindexed sets does not provide the offset.

## 5. Completing the table

Suppose all $Q$ components have degree at most one. If an indexed branch and an independent pair exist, at least one base in the family is independent of the indexed base. The clocked grid applies. If all bases are commensurable and an indexed base $b$ and a weighted base $a$ exist, choose $p,q>0$ with $a^p=b^q$. The graph of $T=a^n$ has a purely additive implementation with the known graph. Split $n=pm+r$ with $0\le r<p$. Require $T=a^r b^{qm}$ using the graph of $b^x$ and a fixed multiplier. Combine this graph with the definable pair $(a^n,na^n)$ to recover $(n,a^n,na^n)$. The square identity from [Section 5 of the fixed-query manuscript](../frontier/decision/v8/fixed-query-v8.tex) gives multiplication. In all multiplication cases, the predicates themselves are arithmetically definable by integer recurrence evaluation. This gives exactly true arithmetic.

Without an index or nonlinear additive term, every root of unity is now simple. A surviving weighted branch gives the range $nb^n$ by the packet lemma. The cited fixed-query lower and general upper bounds match. Without a weight, independence gives the one-jump lower bound and the simple-root proposal gives its upper bound. In the remaining cases all bases are powers of one integer and all $P_b$ are constant. The predicates are definable using addition and one exponential function by quantifying $n$, multiplying its argument by fixed integers and clearing fixed denominators. The resulting theory is decidable. A decidable theory compiles by inserting the numerical arguments as numerals.

For compiler lower bounds, execute the output on sentences. For the upper bounds use the corresponding fixed-query compilers in the cited arguments. The preprocessed branch language can be used for upper bounds since it defines every original pool. The classification algorithm only selects a row. It does not purport to decide the true sentences in that row.

## 6. All single recurrences of order at most three

For this corollary we use both the proposed [simple recurrence criterion and its machine encodings](../frontier/time/v2/recovering-time-v2.tex) and the [one-jump upper argument](Synchrony.md). They have independent proof obligations.

A repeated root of degree $d$ over the rationals consumes at least $2d$ dimensions in a rational recurrence because every conjugate has the same multiplicity. For order at most three a repeated nonzero root must therefore be rational and hence integral. The remaining factor has degree at most one, so all roots are integers. The table above applies. Zero roots contribute only a transient after passing to the minimal recurrence.

In the simple case use the cited simple-root test after torsion splitting and clipping. The proposed decidable side has an ordinary compiler. On the other side the cited arguments construct finite words encoding counter-machine halting histories by first-order formulas. This is the halting lower bound, which together with the proposed upper bound gives one jump. Mere undecidability without those machine reductions would not give the degree. Thus, conditional on those papers, the cases cover every single input through order three. This argument alone does not classify mixtures of several order-three recurrences of different types.

There are examples for all four proposed levels by order three. Powers of two are decidable. The range of $2^n+3^n$ would cost one jump, with the [halting lower bound](../recurrent-degrees/lean/Extensions/OneJump.lean) verified for eventually strictly increasing sequences with both roots. The range of $n2^n$ costs two jumps under the cited fixed-query results. The squares $n^2$ define [multiplication](../recurrent-degrees/lean/Extensions/Arithmetic.lean) by consecutive square gaps and polarization. The minimal annihilators in the last three examples are $(X-2)(X-3)$, $(X-2)^2$ and $(X-1)^3$, respectively.

The contrast example $u(n)=n2^n+n$ belongs at **order four**. The linear summand requires a double root at 1, so the minimal polynomial is $(X-2)^2(X-1)^2$. Already at $n=0$, the cubic $(X-2)^2(X-1)$ would give $u(3)=5u(2)-8u(1)+4u(0)=26$, whereas $u(3)=27$. The [double-root criterion](../recurrent-degrees/lean/Extensions/Factors.lean) verifies the arithmetic conclusion in this case.

### Order four and the effect of losing the labels

[Rotation, Section 6](Rotation.md) extends the **conditional** case analysis to a single recurrence of order four. The newly treated repeated cases include a rotating pair and a double integer root beside an irreducible quadratic pair. [Recovery.md](Recovery.md) gives a separate finite-color proof of state recovery with arbitrary multiplicities under an open positive leading patch, even in a finite pool of exponential ranges. Its hypotheses and the outstanding lower-bound and upper-bound reviews still matter.

## 7. Why this is not yet a full classification of all orders

* [The Pisot note](Pisot.md) gives a separate proposed two-jump proof when the repeated real algebraic root has only contracting conjugates and the synchronized state is available. The ratio-test argument for an increasing tail applies in particular to $n\operatorname{Tr}(\beta^n)$ for an irrational Pisot number $\beta$.
* [Astra's first reading](astra-state-recovery.txt) develops an independent proposed extension of state recovery to arbitrary multiplicities when the normalized leading trigonometric expression has an open positive region. Section 6 gives evidence against assuming unrestricted state recovery from infinitely many positive observations alone. Its separate proposals require scrutiny. The proof of the integer-power table above does not need that general recovery theorem.
* The state $(\Re(2+i)^n,\Im(2+i)^n,n\Re(2+i)^n,n\Im(2+i)^n)$ now has a [proposed two-jump proof](Rotation.md) from just the clipped unary predicate. Here the notation means the real and imaginary parts of the whole power. The real Pisot argument depends on trace errors tending to zero. This condition fails. The minimal polynomial for $n((2+i)^n+(2-i)^n)$ is $(X^2-4X+5)^2$, of order four.
* For an infinite branch visible only near a shrinking target, the observation times themselves become part of the mathematical problem. Recovering a full state from that observation cannot be taken for granted. The [thin observation note](Thin.md) reduces a concrete example to ordered residue data.
* The algorithm in Section 1 takes the described presentations as inputs. We have no general rule here for a mixture of algebraic clock graphs, repeated non-Pisot roots and thinly observed branches. No impossibility theorem about finding one is claimed.

### Review guidance

The tests in [check_classification.py](check_classification.py) concern finite algebra, interpolation, predecessor masks and the arithmetic gates. They do not prove any oracle bound. Inspect the exclusion of false polynomial packets, the common-modulus argument for exponential packets and the use of an ordinary index on just one grid axis. This is research in progress, without a claim of independent verification or priority.

## 8. What changes if we have genuine state access?

[The frame note](Frames.md) gives a separate, conditional transfer. Suppose the repeated-root recovery in [Astra's first reading](astra-state-recovery.txt) applies to all surviving growing branches. After clearing constant parts, call a growing factor regular if it has just one conjugate of maximum modulus. Use strides to remove torsion. Call the family rich here if there is an irregular factor or an independent pair of regular maximal rates. These claims about this regime are additional to the integer-power table.

* If the ordinary index is available with any growing state, finite tables on a rich trajectory give multiplication, by the injection and column argument in Section 5 of the frame note.
* Without a nonconstant ordinary polynomial part, a repeated factor and richness give a proposed two-jump classification. The frame construction supplies the lower bound. The fixed-query upper theorem applies because the only remaining roots of unity are simple.
* If all factors are simple, regular and commensurable, even their graphs on ordinary indices can be handled by the single regular function criterion. Choose one maximal rate and take strides on all sequences to give a common positive dominant power $\lambda$. All its conjugates come from each corresponding factor. Clear torsion before this operation. Each simple state on such a progression is a fixed rational-linear reading of the consecutive trace states of $\lambda$. This follows by field trace to $\mathbb Q(\lambda)$ and the trace pairing in the power basis. A finite split of the argument by stride recovers the original indexed functions. Use Semënov's criterion for an irreducible recurrence with one positive real dominant root, as summarized by [Karimov, Nieuwveld and Ouaknine, Sections 1.1 and 1.4](https://arxiv.org/pdf/2609.20415). The trace has the minimal polynomial of $\lambda$ and is eventually positive. If an initial segment is inconvenient one may use a fixed shifted tail. Hence adding fixed affine terms in the same index still gives decidable ranges in this case.
* If there is a repeated regular factor, all maximal rates are commensurable and one rate is Pisot, passage to common powers leaves a Pisot rate or an ordinary integral base. Use [the Pisot argument](Pisot.md) or the integer argument. Ordinary indexing, if available for a different factor, transfers to the common-power state by splitting indices into fixed progressions and matching the equal unweighted trace states. The latter are eventually injective after choosing a stride. This gives true arithmetic in the indexed case and the proposed two-jump result in the pure case.

The [new period argument](Period.md) gives a different proposed proof for a strictly dominant positive generator with no neutral conjugates, including the expanding quadratic previously left conditional on [orbit estimates](Returns.md). It also gives a separate proposal for Salem numbers. The proof uses [two-sided propagation](Rigidity.md) and finite witnesses. The earlier unresolved exact-line growth and density estimates remain separate. [Neutral.md](Neutral.md) now gives a separate proposed first-order proof for several expanding conjugates together with neutral ones, including a transfer to a recovered branch containing a repeated strictly dominant factor. For sparse positive branches [Curves.md](Curves.md) distinguishes an ineffective finiteness argument from an infinitely-often count of curved targets. Neither yields a general algorithm for clipping or sparse-state recovery.

## 9. Executable illustration

[The classifier](classify.py) selects a row of Section 1. It is an exact-arithmetic prototype with no third-party dependencies. It deliberately reports an unsupported input instead of invoking the more general conditional arguments in Sections 6–8. The cost of the searches can be large. It does not check the truth of arbitrary sentences.

Supply a JSON object with an array of pools. Each inner array represents sequences combined by union in **one** predicate. Different inner arrays are different predicates. The coefficients list starts with the oldest term. For example $u_{n+2}=-4u_n+4u_{n+1}$ with initial values $0,2$ gives $n2^n$.

~~~json
{"pools":[[{"initial":[0,2],"coefficients":[-4,4]}]]}
~~~

Save that input as input.json. From the repository root in a POSIX shell, run

~~~sh
python3 -I -S -B research/two-power-degree/classify.py < input.json
python3 -I -S -B research/two-power-degree/check_classification.py
~~~

### Implementation details

Drop an order-length prefix and find the minimal recurrence of the remaining sequence by rational linear algebra. A putative relation need only be tested on as many consecutive starts as the original order, since its error satisfies the original recurrence. The shifts up to the minimal order are independent on this window by the same reasoning. Factor the monic integral minimal polynomial by finding integral roots first and then using Kronecker interpolation on integral divisors of nonzero evaluations.

For an irreducible factor of degree $d$ and nonzero root $\lambda$, if any positive power is a positive integer then all conjugates have the same modulus. Consequently $\lambda^d/|\operatorname{Norm}(\lambda)|$ is a root of unity of degree at most $d$. Its order is at most $2d^2$ by $\varphi(m)\ge\sqrt{m/2}$, which follows by the prime-power product formula. Thus testing powers through $2d^3$ modulo the factor suffices. Use the least common multiple of the successful exponents and solve for the rational branch coefficients by interpolation. Rational polynomial denominators are cleared before testing mask residues. Computing which branches survive needs only a finite residue cycle, since further splitting does not change degrees of the nonzero polynomials or multiplicative dependence of their bases.

### Evidence

The classifier passed 28 selected regression cases and 324 generated integer-root examples. The diagnostics also checked 2,430 polynomial translations, 5,000 residue cases separating false rays, 2,272,399 square-congruence cases, and 12,696 quadratic Pisot tests. In 8,004 of those tests the first fractional criterion alone would accept a nonmultiple. Both tests together agreed with divisibility over the entire sample. Further checks cover normalized anchor sizes, exact clipped signs, Gaussian frame matching and the finite forbidden-table budget. The Pisot tests use exact quadratic arithmetic for the ideal comparisons, not literal construction of the enormous state indices. The latter require the proof of uniform error control.

The search for related work covered the earlier project manuscripts, the two-power machine-grid construction, recent papers on recurrence predicates and the single-fold Diophantine result. It was preliminary. None of the diagnostics constitute a proof of the case table, the imported arithmetic results or the new transfer arguments.
