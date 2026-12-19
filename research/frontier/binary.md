# The definability order of plane algebraic predicates over Presburger arithmetic

Research manuscript prepared by ChatGPT under the direction of Willy Nilsson. These are proposed results. The proofs below require independent scrutiny.

## Main results

Write $P=(\mathbb N,0,1,+,<)$, with $0\in\mathbb N$. A plane presentation expands $P$ by finitely many predicates on pairs of natural numbers, each a Boolean combination of polynomial **equalities** with algebraic coefficients. A polynomial observation of two independent time indices, with hidden field variables eliminated over the algebraic closure, gives such a predicate. We allow neither additional visible field parameters varying in a query nor arbitrary order tests on polynomial values.

Write $A\preccurlyeq B$ if every basic predicate of $A$ is first-order definable in $B$ on the given domain. Numerals for all natural numbers are available. The following classification concerns structures on this fixed domain. Interpretation on a quotient is a different question.

**Theorem 1.** There is an effective classification of plane presentations up to mutual definability.

1. There is a greatest class, that of ordinary arithmetic $(P,\times)$.
2. Every other class has a finite set $\mathcal K$ of real quadratic fields and a finitely generated subgroup $H$ of $(\mathbb Q_{>0},\cdot)$. If $\mathcal K$ is empty then $H=\{1\}$, giving $P$ itself. Every other pair occurs, even for one predicate given by a single polynomial equality.
3. For two classes in part 2 the order is exactly inclusion in both coordinates. In all these classes every definable unary set $U$ admits $m\ge1$ and $C$ such that
   \[
   \#\{0\le x\le X:\ \mathbf 1_U(x)\ne\mathbf 1_U(x+m)\}
   =O((1+\log X)^C).
   \]
   In particular the squares and the graph of multiplication are undefinable.

**Theorem 2.** A plane presentation has decidable first-order theory precisely in part 2 with $|\mathcal K|\le1$. The label of a presentation, and hence the answer to *whether its fixed theory is decidable*, is computable. Uniform sentence decision on the decidable presentations is Turing equivalent to deciding existence of a nonnegative integral zero of a polynomial in two variables with integer coefficients.

**Theorem 3.** A single polynomial of total degree eight has a zero set on $\mathbb N^2$ that is the graph of a strictly increasing partial bijection, gives undecidable first-order theory over $P$, and leaves multiplication undefinable. No smaller total degree is possible with these three properties.

The proof of undecidability will also give the following conclusion independent of algebraic curves.

## 1. Finite words from two asymptotically geometric sets

**Proposition 4.** Let $A,B\subset\mathbb N$ be infinite, with increasing enumerations $a_i,b_j$. Suppose
\[
a_{i+1}/a_i\to\alpha>1,\qquad b_{j+1}/b_j\to\beta>1,\qquad
\log\beta/\log\alpha\notin\mathbb Q.
\]
Then $(P,A,B)$ has undecidable theory. No rate of convergence, recurrence, integrality of the ratios, or effective description of the sets is needed.

This extends the finite-pattern strategy of [Hieronymi and Schulz, *A strong version of Cobham's theorem*](https://arxiv.org/abs/2110.11858), especially their interval construction, from exact powers to limits of consecutive ratios. The proof uses only a finite configuration with strict margins in a geometric model. The relative scaling between the two sets can then be chosen on a far-out portion of their tails.

**Coding rule.** Use as an alphabet the $R$ elements $U_0,\dots,U_{R-1}$ of a consecutive block in $A$, together with its next element $U_R$ as sentinel. In a bounded closed interval of $B$ a point $b$ carries symbol $U_r$ when
\[
\exists a\in A\quad a>U_R,\qquad U_r\le b-a<U_{r+1}.
\]
Ignore unmarked points and require a unique symbol on each marked point. This rule is first-order. The block size may be unbounded in a formula, since the endpoints and the successor relation on $A$ suffice. We prove that every nonempty finite word on every finite alphabet of size $R\ge1$ occurs.

**The geometric construction.** In units where $U_0=1$, first use $\alpha^k$ for the alphabet and for the larger elements of $A$. Use $b,\beta b,\beta^2b,\ldots$ as the second set, with $b$ variable. At the current marked point prescribe symbol $r$ by putting it in the open interval
\[
I_{n,r}=(\alpha^n+\alpha^r,\ \alpha^n+\alpha^{r+1}),
\qquad n\ge N>R.
\]
Take $N$ large enough that no other leading power $\alpha^k$, $k>R$, is possible there. Future hits after $j>0$ steps are covered in the current coordinate by closed intervals
\[
J_{j,k}=\beta^{-j}[\alpha^k,\alpha^k+\alpha^R],\qquad k>R.
\]
Fix a large integer $M$. Uniformly for $n\ge N$, after increasing $N$ depending on $M,R$, the following properties hold for intervals meeting $I_{n,r}$.

* There is at most one $k$ for each $j$. It satisfies $k>n$.
* All such $j$ exceed $M$, and distinct such $j$ differ by more than $M$.

Indeed, intersection implies
\[
\left|j\log\beta-(k-n)\log\alpha\right|=O(\alpha^{R-n})
\]
with a constant independent of $j,k$. The assertion follows by including $(j,k)=(0,n)$ and using the positive distance of $h\log\beta$ from $(\log\alpha)\mathbb Z$ for $1\le h\le M$. For $k>n$ one also uses $\beta>1$ and increases $N$ once more.

Choose $M$ first so that the sum of lengths of all these intervals is less than half the length of $I_{n,r}$, for instance by
\[
\alpha^R\sum_{j>M}\beta^{-j}<(\alpha-1)/2.
\]
There is a future $J_{j,k}$ contained strictly in $I_{n,r}$ and disjoint from all earlier future intervals. To see this, keep an open interval initially equal to $I_{n,r}$ and consider successive $j$. Stop if the next closed interval is contained in the retained open interval. Otherwise it misses the retained interval or clips an end. Remove the intersection, losing at most its length. Complete coverage at any stage is excluded by the length bound. Without a stop the nested retained intervals would share an open subinterval of positive length. Yet the left endpoints $\alpha^k\beta^{-j}$ for positive $j$ and $k>R$ are dense on the positive real axis by irrational rotation. This is impossible.

For the next desired symbol $s$ restrict to $\beta^{-j}I_{k,s}$ inside the chosen $J_{j,k}$. This forces the next marked point, excludes every intervening mark with strict margins, and restarts the same argument at the larger leading exponent $k$. Iteration gives an open interval of starting scales realizing the prescribed word. Stop the observation at its last marked point. Only finitely many possible leading powers need be checked, since the interval of observation is bounded. Choosing any interior starting scale gives strict inequalities at marked positions and strict exclusion from the closed covering intervals at unmarked positions.

**Transfer.** Ratios $b_j/a_i$ with $i,j$ arbitrarily large meet every open interval in $(0,\infty)$. For each large $i$ take the first $b_j\ge a_i$. Along a subsequence $b_j/a_i\to\gamma\in[1,\beta]$. Replacing the two indices by fixed translates changes the limit to $\gamma\beta^\ell\alpha^{-h}$, with $\ell,h\in\mathbb Z$, a dense set. Choose a limiting ratio in the open interval just constructed. For all needed fixed offsets the normalized values $a_{i+k}/a_i$ and $b_{j+t}/a_i$ converge to the corresponding model values. Include one power beyond the largest second-set value and use monotonicity to exclude all later leading powers. The condition $a>U_R$ already excludes all earlier ones. Thus every strict test survives on the actual sets for large indices. This proves the word assertion.

**Reduction.** For a deterministic two-counter machine with finitely many labels, reserve the first symbols of the block, one per label. Use the remaining symbols in their order for $0,1,2,\ldots$. Express existence of a marked interval spelling the concatenation of triples
\[
(\text{label},\ \text{counter 1},\ \text{counter 2}).
\]
Require the first position to be a label. At each label the next two marked positions exist and carry counters, followed by either the end or another label. Require the initial label and both initial counters zero, the last triple halting, and every nonfinal triple and its successor to obey the indicated instruction. Each condition uses only fixed numbers of successors, comparisons with the first counter symbol, and the block successor for increment and decrement. It is first-order and effectively written from the machine. A true instance yields a genuine finite halting computation. Conversely every such computation uses a sufficiently large finite alphabet and the word assertion realizes it. Undecidability of two-counter machine halting proves the proposition.

**Uncoloured variant.** If $\alpha,\beta$ are algebraic, the same result holds for the single predicate $A\cup B$. Here is a recovery argument that does not assume the sets disjoint. Choose an integer polynomial $\sum_{i=0}^d c_i X^i$ vanishing at $\alpha$ with $d\ge2$ and $c_0\ne0$, multiplying by $X+1$ if necessary. Seek tuples $x_0,\dots,x_d$ from the union with $x_j/x_i$ in fixed small open rational intervals around $\alpha^{j-i}$ for all $i<j$. Far enough out no two slots can belong to $B$, since for each bounded ratio only bounded index differences occur and no $\beta^h$ equals $\alpha^{j-i}$. Likewise any two slots belonging to $A$ must have their indices differ by exactly $j-i$. Thus for some $n$ at least $d$ slots are $a_{n+i}$ and $x_0$ lies within an arbitrarily small fixed relative tolerance of $a_n$, by choosing the intervals sufficiently narrow. The all-$A$ tuple always occurs eventually. Select a rational factor $\rho>1$ for which two candidate first entries in the same cluster around $a_n$ have ratio at most $\rho$ in either direction and entries from different clusters violate this test. Such a choice follows from $\alpha>1$ after narrowing the intervals. Within each cluster minimize $|\sum_i c_i x_i|$ and break ties by least $x_0$. These conditions are Presburger-definable on the tuples. The all-$A$ tuple gives $o(a_n)$, so a selected fake first entry, for which every other slot equals $a_{n+i}$, differs from $a_n$ by $o(a_n)$ since $c_0\ne0$. The selected sequence therefore has consecutive ratio limit $\alpha$. Repeat for $\beta$ and apply the proposition.

## 2. Passing from the equations to arithmetic families

For each predicate first complement if its constructible set in $\overline{\mathbb Q}^2$ contains a nonempty Zariski open subset. The remaining set is a finite union of geometrically irreducible curves up to a finite symmetric difference. Indeed each proper closed set in the plane has dimension at most one, and a constructible subset of an irreducible curve is finite or cofinite. These reductions are effective by polynomial factorization and intersection. A component with infinitely many rational points must descend to $\mathbb Q$, since otherwise a distinct conjugate would intersect it in infinitely many points. Lines give only Presburger predicates. Call a remaining nonlinear component *active* if it has infinitely many points in $\mathbb N^2$. Finite changes never affect the definability class.

Let $C$ be geometrically irreducible over $\mathbb Q$. On its smooth projective model count as punctures all geometric points at which $x$ or $y$ has a pole. In particular two branches through the same singular point at infinity can give two punctures. By Siegel's theorem, activity requires genus zero and at most two punctures. See [Corvaja and Zannier, *On integral points on surfaces*, introduction](https://annals.math.princeton.edu/2004/160-2/p09) for the curve theorem and [Alvanos and Poulakis, *Solving genus zero Diophantine equations over number fields*](https://www.sciencedirect.com/science/article/pii/S0747717110001513) for related algorithms. Singular affine points contribute only finitely many exceptions. For clarity about integrality on normalization, a function regular off the punctures is integral over the affine coordinate ring, by finiteness of normalization. A fixed integer multiple satisfies a monic equation over $\mathcal O_K[x,y]$ for any number field $K$ over which the function and its equation are defined, after clearing denominators. Thus values in $K$ over integral pairs have bounded denominators. This also permits application of the smooth affine form of Siegel's theorem.

The geometric tests here are effective. One can use normalization algorithms or enumerate smooth projective geometrically integral models over $\mathbb Q$ and mutually inverse rational maps, checking the identities on dense opens. Smoothness, irreducibility, and the graph closures of the rational functions can be tested by polynomial elimination. The genus follows from the Hilbert polynomial of a smooth projective curve and the pole sets from the fibres over infinity of the graph closures to $\mathbb P^1$. In genus zero a smooth conic model exists over $\mathbb Q$ by the anticanonical linear system. One can search for it and the birational maps. Rational solubility is decidable by Hasse–Minkowski, even by dovetailing a rational point search with a real test and searches for failure of primitive solubility modulo a prime power. Compactness over $\mathbb Z_p$ gives the latter witness whenever the conic fails locally at $p$. Without a rational point on the smooth model the curve is inactive. Otherwise take a rational parameter $t$ on $\mathbb P^1$.

**One puncture.** It is rational. Move it to infinity so that $x=p(t)$ and $y=q(t)$ are rational polynomials. By the denominator argument $t=m/D$ for integral $m$ and a fixed positive $D$. Integrality of the pair and any fixed residue conditions on it are periodic in $m$ after clearing denominators. Nonnegativity is eventually constant on each of the two ends of the parameter line. The point set therefore consists, up to finite changes, of a computable union of polynomial rays
\[
(p((r\pm M n)/D),\ q((r\pm M n)/D)),\qquad n\gg1
\]
with a common $M>0$. Nonemptiness of the list decides activity.

**Two punctures.** If both are rational, send them to $0,\infty$. Both $t$ and $t^{-1}$ have bounded denominators, giving finitely many possibilities. Otherwise they are conjugate over a quadratic field $K$. Write them as $\theta,\bar\theta$ in a rational coordinate, and put
\[
z=(t-\theta)/(t-\bar\theta).
\]
Conjugation exchanges $z$ and $1/z$. Rational parameters correspond to $z\in K^\times$ of norm one, including $z=1$ for $t=\infty$. Both coordinates are Laurent polynomials of the form
\[
x=a_0+\sum_{j>0}(a_j z^j+\bar a_j z^{-j}),\qquad
y=b_0+\sum_{j>0}(b_j z^j+\bar b_j z^{-j}),
\tag{1}
\]
where $a_0,b_0$ are rational and all other coefficients lie in $K$. A computable positive $D$ gives $Dz,D/z\in\mathcal O_K$ on all relevant points. The monic equations needed here can also be found by enumeration, checking rational identities. If $K$ is imaginary, $|z|=1$ gives finitely many lattice points.

For real $K$ fix an embedding and a generator $\delta_K>1$ of its units positive in that embedding. This generator may have norm $-1$. Put $u=\delta_K^2$. Every eligible $z$ is uniquely $\eta u^m$ with $m\in\mathbb Z$, $1\le|\eta|<u$, $D\eta\in\mathcal O_K$ and norm one. The list of $\eta$ is finite and effective since both real embeddings are bounded. Integrality and fixed residues of the coordinates are periodic in $m$ by reduction of the unit modulo a common denominator times the requested modulus. Nonnegativity on the tails is determined by the leading nonzero terms. Hence up to a finite change the point set is an effective finite union of rays
\[
z=\eta u^{r\pm M n},\qquad n\gg1,
\tag{2}
\]
inserted in (1), with $M$ common. Empty lists again mean inactivity. The signs in all tail tests are effective by root bounds on polynomials after clearing negative powers. Positive fundamental units in real quadratic fields are effective, for instance by lattice search in increasing bounded regions for both embeddings and the norm test. We call an active component of this type a Pell component.

Define
\[
S_C=\{j>0:(a_j,b_j)\ne(0,0)\}.
\]
It is unchanged by the choice of coordinate sending the punctures to $0,\infty$, since those coordinates differ by scaling or scaling followed by inversion. If any active one-puncture component occurs, assign the greatest label. Otherwise $\mathcal K$ consists of the real quadratic fields occurring on active Pell components and
\[
H=\left\langle j/k:\ j,k\in S_C\ \text{for the same active component } C\right\rangle.
\tag{3}
\]
Inclusion of such groups is decidable by prime factorizations and integer lattice membership. No bound for the points on the curves excluded by Siegel has entered the algorithm.

**Isolating a component.** The individual components were not provided as predicate symbols. For extraction fix an active component of one normalized predicate and a point $P_0$ on one of its infinite rays away from every other component and exceptional point. Clear the equations of the other components over a common number field. Choose a rational prime $\ell$ and a prime over it at which all the other equations evaluated at $P_0$ are nonzero modulo the prime. All but finitely many primes work. Every integral pair congruent to $P_0$ modulo $\ell$ then avoids each of those components. This restriction retains infinitely many points of the chosen ray by periodicity. Finite changes are definable by numerals. We have thus recovered a nonempty finite union of rays of just the selected component with a common, possibly enlarged step. All references to discarding finitely many points in definability arguments are for fixed structures.

## 3. Recovering multiplication and the trace relations

**Polynomial case.** On isolated rays project to the sum of the two coordinates. The result is a union of integer-valued polynomial tails $p_h(n)$ of common degree $d\ge2$ and common positive leading coefficient $L$. Indeed $d=\max(\deg p,\deg q)$, with no leading cancellation on a nonnegative tail. Opposite directions can both survive only with even $d$. Degree one would give a line. Translate each index by an integer to put its coefficient of $n^{d-1}$ in $[0,dL)$. Remove duplicate polynomials. Within a block of fixed $n$ the order of the remaining polynomials is eventually fixed, and the last member is below the first at $n+1$ by comparison of the coefficients of $n^{d-1}$. If there are $s$ tails, the $s$-fold definable successor on the union is now the next value on the same polynomial.

Presburger linear combinations of finitely many such successors define the pairs
\[
(X,Y)=(\Delta^{d-1}p_h(n),\ \Delta^{d-2}p_h(n)).
\]
Write $A=d!L$, a positive integer. On each tail, $Y=(A/2)n^2+b_h n+c_h$ and $X=An+A/2+b_h$. Hence $X^2-AX-2AY$ is constant on that tail. In any represented class $X\equiv r\bmod A$, the same tails occur at every sufficiently large $X$. Taking the least $Y$ gives one fixed integer constant and therefore the square of $X$ on this progression. Expanding $(At+r)^2$ gives $t^2$ for all sufficiently large $t$ by a Presburger relation, and the finite initial segment is harmless. Polarization defines multiplication. Conversely all the original predicates are arithmetic, by expansion in a rational basis of a common coefficient field.

**Trace relations.** For real quadratic $K$ put
\[
T_K(n)=\operatorname{Tr}_{K/\mathbb Q}(\delta_K^n)
=\delta_K^n+(\operatorname{Norm}\delta_K)^n\delta_K^{-n}.
\]
These integers are positive and strictly increasing on a tail. In every use of relations on indices, discard a sufficiently long fixed prefix to get injectivity. Unary trace sets and the binary graphs
\[
G_K(p/q)=\{(T_K(n),T_K(k)):qk=pn\},\qquad p,q\in\mathbb N_{>0},
\tag{4}
\]
are understood up to finite initial changes. Index congruences can be tested in the unary trace expansion. From $T_K(n)$ and its successor $T_K(n+1)$ the two coordinates of $\delta_K^n$ in an integral basis are fixed rational linear combinations, by nondegeneracy of the trace pairing with the basis $1,\delta_K$. For every integer $m>0$ these coordinates modulo $m$ are therefore Presburger tests. Given $M$, choose $m$ with the order of $\delta_K$ modulo $m\mathcal O_K$ divisible by $M$. Indeed for every prime $\ell$ the orders modulo $\ell^a$ are unbounded, since a bounded sequence would imply a nontrivial root of unity. Each order divides the next, with quotient a power of $\ell$ by the reduction kernel. Choose adequate powers for the primes dividing $M$ and take their product. A finite table now detects $n\bmod M$.

**Extraction lemma.** An isolated Pell component defines its unary trace set and all $G_K(j/k)$ with $j,k\in S_C$.

*Proof.* Write $\delta=\delta_K$ and $\lambda=u^M=\delta^{2M}$. On every isolated ray, (1) becomes two coordinates with rational constant terms and summands $\operatorname{Tr}(e_{h,j}\lambda^{jn})$ for coefficients in $K$. The nonzero positions in each coordinate are independent of the ray $h$, also for the reverse orientation by conjugation. Order the tuples lexicographically by $(x+y,x)$. Put $d=\max S_C$. The leading coefficient of $x+y$ at $\lambda^{dn}$ is positive. Translate indices separately so these coefficients lie in $[1,\lambda^d)$. Within each block the order is eventually fixed by Laurent polynomial comparison, including ties in $x+y$. Remove identical tuple sequences. Every block then precedes the next. With $s$ resulting rays let $S$ denote the immediate successor of tuples in this order. The operator $E=S^s$ advances the same ray by one index.

For each $j\in S_C$ choose a coordinate having a nonzero term at $j$ and apply to that coordinate the shift polynomial
\[
(E-1)\prod_{l\in S_C\setminus\{j\}}
(E^2-\operatorname{Tr}(\lambda^l)E+1).
\]
The output $F_j$ is a definable signed integer and equals $\operatorname{Tr}(e'_{h,j}\lambda^{jn})$ with $e'_{h,j}\ne0$ on every ray. This follows by evaluating the polynomial on the distinct numbers $\lambda^{\pm j}$. Signed values and rational linear combinations in these arguments can always be handled by clearing denominators and moving negative terms to the other side.

One must still align rays without assuming a definable choice of one out of every $s$ points. At each position record for every $j$ the eventual sign of $F_j$ and the limiting ratio $F_j(SP)/F_j(P)$, where $P$ runs down the given ray. There are finitely many possible records. They are distinguished on a tail by sign tests and rational open intervals separating the distinct limits. The resulting infinite record sequence is periodic with period $s$. Let $p$ be its least positive period and read a block of $s$ records beginning at a chosen position. Matching that block defines precisely one class of positions modulo $p$ on the tail, using only finitely many successors.

For a fixed $j$, let $L_j$ be the leading term $e'_{h,j}\lambda^{jn}$ at each position. Successive ratios of $L_j$ are exactly the recorded limits, even across a block boundary. On the selected positions the factor over $p$ steps is a fixed positive element $\rho_j\in K$ by the repeated signs. It satisfies
\[
\rho_j^{s/p}=\lambda^j.
\]
It is a unit, since it and its inverse are integral by this equation. Thus $\rho_j=\delta^{d_j}$ for an integer $d_j>0$, and $d_j/d_k=j/k$. Enumerating the selected positions from a sufficiently late start by $t\ge0$, we have the exact identities
\[
F_j=\operatorname{Tr}(f_j\delta^{d_j t}),\qquad f_j\in K^\times.
\]
Two consecutive selected values of $F_j$ yield $T_K(d_j t+r)$ by fixed rational linear combinations for any fixed $r\ge0$, since $f_j,f_j\delta^{d_j}$ form a rational basis of $K$. Taking $0\le r<d_j$ recovers the unary trace set. For the graph with slope $j/k=d_j/d_k$, set $g=\gcd(d_j,d_k)$ and take the simultaneous offsets $(d_k r/g,d_j r/g)$ for $0\le r<g$. This recovers exactly (4) up to a finite change. $\square$


**Transport and composition.** If the unary trace sets of $K,L$ and $G_L(p/q)$ are definable, so is $G_K(p/q)$. Seek $T_L(qt),T_L(pt)$ for which $T_K(n)$ and $T_K(k)$ respectively lie within a fixed integer multiplicative factor $C$ of these two numbers. These are linear inequalities. If $qk=pn$, taking $t$ a nearest integer to $n\log\delta_K/(q\log\delta_L)$ works for a sufficiently large $C$ on all large inputs. Conversely the two comparisons force $|qk-pn|\le B$ for a fixed $B$ by taking logarithms and using $\log T_K(n)=n\log\delta_K+O(1)$. Test $qk\equiv pn$ modulo an integer greater than $B$ using the index congruences. This gives exact equality.

Transposition of a graph gives the inverse slope. To compose slopes $a/b$ and $c/d$, plain graph composition gives pairs $(T_K(bd t),T_K(ac t))$ among others. Retain exactly that progression by testing the first index modulo $bd$. Fill the finitely many missing residue classes of the reduced slope by simultaneous fixed successor offsets as in the extraction lemma. Thus every slope in $H$ is available in every field of $\mathcal K$.

**Reconstruction.** Conversely (1) on (2) is definable from these unary sets and graphs. Use one trace $T_K(2M j_0 n)$ as the reference for a fixed $j_0\in S_C$, imposing the index congruence modulo $2M j_0$. Graphs of slopes $j/j_0$ obtain the other traces. Each coordinate is a rational linear combination of these traces, their immediate successors and $1$, by the trace pairing again. The reduction of Section 2 now reconstructs each original predicate. This proves sufficiency of inclusion of labels.

## 4. Quantifiers over the ambient integers

Here is a general elimination observation. Expand $P$ by relations given as images of tuples of functions $f:I\to\mathbb N^r$ on auxiliary index sets. The index sets can be entirely abstract. Replace each membership test by existential quantification over its index and equality to its coordinates. Finite changes and Presburger conditions can be included directly. After this replacement all unrestricted integer quantifiers can be eliminated, leaving index quantifiers and Boolean combinations of linear comparisons and fixed congruences in the values of the functions and the free integers.

Indeed, take the innermost unrestricted existential quantifier $\exists y$, allowing an arbitrary prefix or nesting of index quantifiers inside. Universal quantifiers are treated by negation. Write comparisons involving $y$ as $a y\le B$ or their negations with $a>0$ an integer and $B$ a signed linear expression in the other values. Let $M$ be a common positive multiple of all congruence moduli. For fixed outside parameters, if a least witness $y$ exists and $y\ge M$, truth changes between $y$ and $y-M$. If all comparisons were unchanged for every assignment to the inner indices, the entire inner formula would be unchanged, since all congruences agree. Thus some comparison flips on some assignment. It follows that
\[
y=\lfloor B/a\rfloor+j,\qquad 1\le j\le M.
\]
Use as candidates $0,\ldots,M-1$ and these finitely many forms, with fresh existentially quantified copies of the indices needed for $B$. Require a nonnegative candidate and substitute it in the original inner formula, preserving all the original quantifiers. Splitting on $B\bmod a$ clears floors, with denominators cleared also in congruences by multiplying their moduli. Every candidate satisfying the inner formula is a witness, and the least witness proof gives the converse. Iteration terminates.

For a definable unary set $U$ in such an expansion there is consequently a positive $m$ such that any change of truth between $x$ and $x+m$ forces
\[
a x=B-h,\qquad 0\le h<am
\tag{5}
\]
for one of finitely many comparisons and some index assignment. This is the same argument applied to the free integer and the final formula. The finitely many $B$ are linear combinations of coordinates and constants.

**Sparsity for Pell presentations.** Take the computable lists of rays together with their finite exceptional sets as fixed data. The right side in (5) is a sum of boundedly many algebraic terms of the form $c\delta_K^{\pm e n}$ or a constant, where $e$ and the nonzero coefficients come from fixed finite lists. Norm signs, if present, can be split by parity. Delete vanishing subsums repeatedly. For $x>0$ the surviving sum is nonempty and nondegenerate. Its terms lie in a fixed finitely generated multiplicative group in a number field. By [Evertse, Győry, Hajdu, Luca and Remete, Lemma 3.4, equation (3.7)](https://arxiv.org/pdf/2605.28973), the affine multiplicative height of the tuple of surviving terms is $O(H(ax)^2)$, where $H$ here denotes the absolute multiplicative height. The tuple height dominates each coordinate height. The one-term case is immediate. Since $H(c\delta_K^{\pm e n})\ge H(\delta_K)^{e n}/H(c)$ and $H(\delta_K)>1$, all surviving exponents are $O(1+\log X)$ for $x\le X$. Only polylogarithmically many values of $x$ can occur. The constants need not be effective. This proves Theorem 1's bound, which excludes squares since their gaps eventually exceed $m$.

**No new quadratic field.** If the trace set of a real quadratic field $L$ outside $\mathcal K$ were definable, every sufficiently large $x=T_L(n)$ would be a change point in (5), since the gaps tend to infinity. Move both terms of $aT_L(n)$ to the other side and select a minimal zero subsum containing $a\delta_L^n$. Divide by that term. By the [Evertse–Schlickewei–Schmidt unit equation theorem](https://arxiv.org/abs/math/0409604) there are only finitely many possible ratios in each such nondegenerate equation. A second term must be present. Its ratio to the distinguished term cannot recur for unbounded $n$ if it is constant or the decaying conjugate. For a term from another field, two repetitions with different $n$ would give an equality of a nonzero power of $\delta_L$ with a power of another quadratic unit. The fields intersect in $\mathbb Q$ and no nonzero power of either unit is rational, by its conjugate's absolute value. This contradiction proves the assertion. In particular every nonempty field label gives a proper expansion of $P$.

**Decidability in one field.** For a sentence, after eliminating unrestricted quantifiers, every comparison concerns a signed sum of fixed real algebraic multiples of $\delta^{e n_i}$ in a single base $\delta>1$ and constants. Split off parity signs and allow negative exponents. Congruences in the original integer sequences are periodic by the unit argument in Section 2. To reduce a sign test to Presburger tests on indices, discard zero coefficients and partition by the order of the integer exponents, including exponent zero for constants. If the largest exceeds the second by at least a computable $G$, chosen so that the sum of absolute values of the other coefficients times $\delta^{-G}$ is less than the first coefficient's absolute value, its sign decides the sum. Otherwise specify the exact gap in $\{0,\dots,G-1\}$, combine the two largest terms using that gap, and recurse with fewer terms. Zero and one term are immediate. All branching conditions are Presburger-definable on indices. This gives a sentence algorithm for every fixed presentation of this type. With no fields the claim is ordinary Presburger decidability.

For at least two fields the extracted unary trace sets satisfy Proposition 4, since equality of positive powers of their unit generators is impossible. The greatest class is undecidable by ordinary arithmetic. This proves the claimed decision labels.

**Uniformity.** Let $D_2$ decide existence of a zero in $\mathbb N^2$ of an input integral polynomial. With this oracle all finite exceptional point sets can be found. In particular, for a curve known to be inactive, ask separately whether a zero exists with $x\ge N$ or $y\ge N$ by substituting $x+N$ or $y+N$. Increase $N$ until both answers are negative, then search the finite box. Algebraic coefficients reduce to integral equations by taking coordinates in a rational basis, clearing denominators and adding squares. Zero-dimensional reductions and singular exceptions are effective independently. The genus-zero ray descriptions have effective cutoffs. This suffices for the uniform decision procedure on the decidable labels. Conversely for an input polynomial handle the identically zero case and test whether its presentation has decidable theory. An undecidable label already guarantees an infinite zero set. Otherwise ask the promised uniform decision procedure whether the relation is nonempty. This proves Theorem 2, without any assumption about the computability of $D_2$.


## 5. Why a new slope cannot be defined

This is needed even with several fields, where the ambient theory is undecidable. A sign comparison may test close coincidences among many unrelated units. We use only a bound on cancellation at one embedding and a compactness argument for quantifiers.

**Local estimate.** Suppose $x_1,\ldots,x_s$ lie in a fixed finitely generated subgroup of a real number field's multiplicative group and have no nonempty zero subsum. At a fixed real embedding and for any $\varepsilon>0$,
\[
|x_1+\cdots+x_s|\ \gg_\varepsilon\
\max_i|x_i|\ H_{\rm aff}(x_1,\ldots,x_s)^{-\varepsilon}.
\tag{6}
\]
Here $H_{\rm aff}$ includes $1$ in the maximum at every place. This standard consequence of the Subspace Theorem is closely related to [Evertse, *On sums of S-units and linear recurrences*](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf). We include the reduction to make clear the cancellation hypothesis.

Enlarge a finite set of places $S$ containing the infinite places so that the group consists of $S$-units. Assume $|x_1|$ largest and apply the number-field Subspace Theorem in the form of [Bilu, Theorem 2.5](https://www.numdam.org/item/AST_2008__317__1_0.pdf) with coordinate forms except at the given embedding, where the first is replaced by the sum. The product of normalized absolute values is $(|\sum_i x_i|/|x_1|)^{1/[K:\mathbb Q]}$ by the product formula, with $K$ the ambient number field. Projective height is bounded above by affine height. Thus failures of (6) with constant one lie in a finite union of proper linear subspaces. On each choose a nontrivial relation on the coordinates and then a minimal vanishing subrelation among its nonzero terms. The unit equation theorem gives finitely many possible ratios between two participating coordinates. For each such ratio combine those two coordinates into one. This sum is nonzero, its size is comparable to the maximum of the two with a fixed factor, and its coefficient relative to either is fixed. The shorter tuple remains nondegenerate, belongs to a fixed finitely generated group after adjoining that coefficient, and has affine height at most a fixed multiple of the old one. Induction on $s$, starting with $s=1$, proves (6).

**A closure property.** Work in the canonical presentation of Section 3, restricting to any finite list of its defining graphs. Substitute $T_K(n_i)$ for any free integers to be tested on a trace set. Eliminate all remaining ambient integer quantifiers as in Section 4. Each index variable now ranges over a tail of $\mathbb N$, parametrizing a unary trace or a pair $(T_K(qn),T_K(pn))$ for a reduced slope $p/q\in H$. Free trace arguments count as unary indices. Give each index its own positive weight, using
\[
w_i=d_i n_i\log\delta_{K_i},\qquad d_i=1\ \text{for a unary index},\qquad d_i=q\ \text{for a pair}.
\]
Thus all exponential terms at this index have absolute value $|c|\exp(\pm h w_i)$ for some fixed $h\in H$ and coefficient $c$, after separating parity signs. This use of real weights is external to the language.

For a tuple of centers $c_i\in[0,\infty]$ partition the coordinates as follows. All zero centers form one block, all infinite centers another, and positive finite centers belong to the same block exactly when their quotient belongs to $H$. A rectangle for the partition is a product of arbitrary subsets of the coordinate tuples in the separate blocks. We claim the following for each relation defined by the resulting index formula.

> At every center tuple there are open neighborhoods $V_i$ in the compact extended half-line and a finite bound $B$ such that, for every sufficiently large real $R$, on the box $w_i/R\in V_i$ the relation is a union of at most $B$ rectangles for the center partition. The rectangles may depend on $R$.

The property is closed under Boolean operations by shrinking neighborhoods and using distributivity. In particular a complement of one rectangle is a union of at most as many rectangles as there are blocks, with complements taken in the box. Adding dummy variables preserves the property. For existential projection of a variable $z$, hold the old centers fixed and apply the property at each extended tuple with new center $b\in[0,\infty]$. Finitely many neighborhoods of $b$ cover this compact space. Intersect the corresponding neighborhoods for the old coordinates and take the maximum of the finitely many scale thresholds. Project each of the finitely many resulting rectangle families. Adding a center cannot merge distinct old blocks since membership in the same block is an equivalence relation. Projection of each rectangle thus remains a rectangle, even when the new variable formed a block alone. The sum of the finitely many bounds works. This proves closure under arbitrary index quantifiers.

It remains to check atoms. Congruences depend on fixed residues of the individual coordinates and give finite unions of rectangles. Split parity signs as well. In a sign atom, group the nonzero terms by their limiting levels $\lambda=\pm h c_i$, assigning constants to level $0$. Each such group involves indices from just one block, possibly with added constants. On sufficiently small neighborhoods and sufficiently large scales the sign is determined by the first nonzero group sum in decreasing order of levels, with zero if all vanish.

To justify the last uniform assertion, suppose otherwise and take a sequence of counterexamples with $R\to\infty$ and all $w_i/R\to c_i$, by shrinking neighborhoods. Pass to a subsequence on which the first nonzero group is fixed. Delete exact vanishing subsums within it and pass to a subsequence with the same surviving positions. For a finite level $\lambda$ all surviving absolute values are $\exp(\lambda R+o(R))$. Their logarithmic affine heights are $O(R)$, since each is a fixed coefficient times a fixed algebraic unit to an exponent $O(R)$. By (6), with arbitrarily small fixed $\varepsilon$, the logarithm of the absolute group sum divided by $R$ tends to $\lambda$. All lower groups together are exponentially smaller. If the level is $+\infty$, write $L$ for the largest logarithmic absolute value among survivors. Then $L/R\to\infty$ and the logarithmic affine height is $O(L)$ since all these terms have positive exponential growth. Taking $\varepsilon$ sufficiently small in (6) gives group magnitude at least $\exp(L/2)$ eventually, dominating every lower group. For $-\infty$ there are no lower groups. This proves the assertion. The signs of the separate group sums involve just their respective blocks. There are finitely many sign patterns, proving the rectangle claim for the atom and hence for the full formula.

**Rigidity.** If $G_K(p/q)$ were definable for $p/q\notin H$, test it on two free unary indices of field $K$ at centers $(1,p/q)$. The blocks are distinct. Every fixed pair of neighborhoods contains arbitrarily many pairs $n=qt,\ k=pt$ at scale $R$ as $R$ increases. A rectangle contained in this graph can contain at most one such pair, by functionality and injectivity. This contradicts the uniform finite bound. Combined with the field obstruction, extraction and reconstruction, this proves necessity of both inclusions in Theorem 1.

## 6. Realization and the sharp degree example

**Realizing the labels.** For a nonempty finite $\mathcal K$ and finitely generated $H$, take positive integers in a finite set $S$ of gcd one such that their ratios generate $H$. To construct $S$ clear common denominators in $1$ and a generating list, then divide out the gcd. Take an odd $q\in S$. For each $K=\mathbb Q(\sqrt D)$, $D>1$ squarefree, take the image curve of
\[
x=z^q+z^{-q},\qquad
y=\sqrt D\sum_{r\in S}(z^r-z^{-r}).
\tag{7}
\]
It descends to $\mathbb Q$ by conjugation and inversion. The rational parameter on the split curve is birational. Indeed, over the algebraic closure, the extension generated by $z$ over the function field of $x$ has degree $2q$ and its automorphisms are $z\mapsto\zeta z,\zeta/z$ with $\zeta^q=1$. Fixing $y$ in the first case requires $\zeta^r=1$ for every $r$, hence $\zeta=1$. In the second case it would require $\zeta^r=-1$ for every $r$, impossible for odd $q$. Thus the smooth model has exactly the two punctures, exchanged precisely by the nontrivial action on $K$, and support $S$. Positive powers of $\delta_K^2$ give infinitely many nonnegative integral pairs. The product of defining equations over the fields is a single polynomial realizing the required label. The empty label and the greatest label are realized by the empty set and $y=x^2$ respectively.

**The degree-eight predicate.** For $D=2,3$ set $c_2=3,\ c_3=-1$ and
\[
T_D=11(y-x)+c_D,\qquad
F_D=(T_D^2+(1-D)(x+2)+4D)^2-4T_D^2(x+2).
\]
Use the single relation $F_2F_3=0$. Each factor has total degree four. On a nonnegative integral zero of $F_D$, put $T=T_D$ and
\[
a=\frac{T^2+(1-D)(x+2)+4D}{2T},\qquad b=T-a.
\]
The denominator is nonzero by the residue. Then $a^2=x+2$ and $a$ is an integer because its square is integral. Further $b^2=D(a^2-4)$. Conversely $x=a^2-2,\ T=a+b$ on this conic gives the original equation. These formulas are birational on the open set $T\ne0$. At $T=0$ the equation has only finitely many points, so the support has one curve component for each $D$. With $a=z+z^{-1},\ b=\sqrt D(z-z^{-1})$ the punctures are conjugate over $\mathbb Q(\sqrt D)$ and the support is $\{1,2\}$.

Modulo $11$, $c_D^2$ avoids $0,4,-4D$ for each $D$. Hence $a,b,a+b$ are all nonzero modulo $11$, using $b^2=D(a^2-4)$. In particular $m=|a|\ge3$. For fixed $m$ the field is unique, since $2/3$ is not a rational square. At most one choice of signs for $a,b$ gives $a+b\equiv c_D\bmod 11$, since changing one sign would force the corresponding coordinate to vanish modulo $11$ and changing both would force $a+b$ to vanish. Consequently there is at most one $y$ at each $x$. Furthermore
\[
|y-x|\le ((1+\sqrt3)m+3)/11<m.
\]
For $m'>m$ the difference of the corresponding $x$ values is $(m'-m)(m'+m)\ge m'+m$. Thus $y$ strictly increases.

For activity use $z=(3+2\sqrt2)^n$ or $z=(2+\sqrt3)^n$ respectively. At $n=1$ the sums $a+b$ are $14$ and $10$, the required residues. They recur for all $n\equiv1$ modulo the order of the unit in $(\mathbb Z[\sqrt D]/11)^\times$. The coordinates are then integral and eventually positive. The two distinct fields prove undecidability without definable multiplication.

**Optimality.** Suppose a nonzero polynomial gives a strictly increasing partial bijection with undecidable theory and undefinable multiplication. By Theorems 1 and 2 at least two active Pell components belong to distinct quadratic fields. For such a component the degree of its plane curve equals twice $d=\max S_C$. Indeed the pullback of a generic affine linear form to the smooth model has poles of order $d$ at both conjugate punctures and no others. Its zeros count the degree because a generic line avoids the finite exceptional points and the parametrization is birational.

If one such component had degree two, both coordinates would have positive leading terms of order one on an active ray. A constant coordinate would give a line. Thus $y/x$ would tend along that ray to a positive $\rho\in K$. A rational $\rho$ would cancel both leading and conjugate coefficients of $y-\rho x$, forcing a line, so $\rho$ is irrational. On any active ray from a distinct field $L$ the ratio $y/x$ has a limit in $[0,\infty]$ and a finite positive limit would belong to $L$. The two sequences of first coordinates have consecutive ratio limits equal to positive powers of their respective units, hence multiplicatively independent. By the density argument in Section 1 their relative ratios can approach $1$ from either side with both indices arbitrarily large. Monotonicity then forces the limit of $y/x$ on the second ray to equal $\rho$ by the two opposite inequalities. This is impossible as $K\cap L=\mathbb Q$. Both components must therefore have degree at least four. Their distinct irreducible factors force total degree at least eight, proving Theorem 3.

## Scope and prior work

The ingredients include Siegel's finiteness theorem, the theory of units and the Subspace Theorem, the finite-pattern strategy of Hieronymi and Schulz, and the known separation of undecidability from definability of multiplication for sets of powers. In particular see [Schulz, *Undefinability of multiplication in Presburger arithmetic with sets of powers*](https://doi.org/10.1017/jsl.2023.71) and [Karimov, Luca, Nieuwveld, Ouaknine and Worrell, *On the decidability of Presburger arithmetic expanded with powers*](https://people.mpi-sws.org/~jnieuwve/Papers/OnTheDecidabilityOfPresburgerArithmeticExtendedWithPowers.pdf). The claims proposed here concern the plane algebraic classification, its exact definability order, the asymptotic coding proposition and the extremal example. Neither the classification nor the comparison of labels supplies effective height bounds in the excluded finite cases. The scope does not include arbitrary bivariate exponential-polynomial zero sets or arbitrary field-valued maps connecting the two sorts.
