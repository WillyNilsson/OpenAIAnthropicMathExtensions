# Effective return times for a coupled additive and semiabelian orbit

**Research candidate, 15 December 2026.** Willy Nilsson directed the research. ChatGPT developed the mathematical argument and wrote this note. This is a conditional written deduction from three stated arithmetic inputs. It has no separate Lean proof, independent expert review or priority determination.

## The question and the claim

Given a morphism $f$ of the form group endomorphism followed by translation on $\mathbb G_a^m\times G$, where $G$ is semiabelian, compute every $n\ge0$ for which $f^n(P)$ belongs to a given constructible set. All data are explicit over number fields. In particular the target may couple affine coordinates with functions of abelian points. [Goel, 2612.00876v2, Theorem 4.8(a) and Remark 4.12](https://hexagonmath.org/pdf/2612.00876v2#page=21) distinguishes product targets from the example

$$
x(P_1+nQ_1)-x(P_2+nQ_2)=n
$$

on two elliptic curves and an additive coordinate. In that example impose the domain conditions on the two $x$-coordinates. Their difference can be small even when each point has large height.

**Claim.** There is an algorithm returning a finite set and finitely many one-sided arithmetic progressions whose union is the exact hit set. More generally the proof works for

$$
(u_n,g_n),\qquad g_n=\sum_{i=1}^{r} b_i(n)P_i\in G(K),
$$

where each coordinate of $u_n$ is a linear recurrence sequence over a number field $K$, the $P_i$ are fixed points, and the $b_i$ are integer sequences given by monic integer linear recurrences. Throughout, linear recurrences have constant coefficients. This is a single-index theorem. No running-time bound is asserted.

For the orbit statement, there are no nonzero group homomorphisms between a vector group and a semiabelian variety in either direction in characteristic zero. The additive orbit therefore has the stated linear form by adjoining a constant coordinate. Endomorphisms of a semiabelian variety act on its torus and abelian quotient, and the resulting map of endomorphism rings into their product is injective since there is no nonzero homomorphism from an abelian variety to a torus. These two endomorphism rings have finite additive rank and are finitely generated over $\mathbb Z$. Hence the linear part satisfies a monic integer polynomial, obtainable by enumerating them and checking equality of morphisms. Multiplying that polynomial by $X-1$ gives a recurrence for the translated orbit by applying the original polynomial to first differences. Express the orbit in its initial points using this recurrence. The more general formulation above matters because quotienting a target by its stabilizer need not preserve its dynamical map.

## Precise arithmetic dependencies

All three references use the Alpöge, anonymous collaborator and Claude [source archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) as mirrored at commit `e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92`. Only the following mathematical statements are used.

1. [Project 05, EffectiveFaltingsCosets](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean), `ExplicitWith`, specifically computability of the iterated jumps and `Corollaries.LogCotangent.CosetsUniform`. This is the uniform height-or-coset bound for varying equations. The separate `AckermannBounds` statement contains a different conclusion. The stated upper bounds for the jumps also give computable majorants.
2. [Project 11, EffectiveSubspace](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean), `ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound`, used for effective lower growth in a fixed embedding.
3. [Project 03, SkolemProblem](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/Statements/SkolemProblem.lean), `Arithmetic.Roth.Subspace.SkolemZeroSet` and the explicit eventual periodicity assertion. A zero period in the displayed congruence convention gives at most a singleton. To use the result over number fields, express a recurrence by matrix powers, represent entries by rational multiplication matrices, clear denominators by scaling the transition and initial/output vectors, and apply Cayley–Hamilton over $\mathbb Z$ to every rational basis coordinate. The introduced powers of a nonzero common denominator leave zero times unchanged. Intersect the coordinate answers. The explicit bound and period also permit exhaustive search with a terminating cutoff.

All algebraic input is supplied by equations, finite charts and morphisms or finite matrices. We freely enlarge the number field a finite number of times. Standard algorithms for algebraic numbers, ideals, geometric components, integer lattices and quantifier elimination in algebraically closed fields are understood. The last sections spell out the less immediate effectivity points.

## 1. Why large recurrences cannot hide at sparse times

**Growth lemma.** Given a sequence $b$ specified by a monic integer recurrence and integer initial values, one can partition a tail into progressions on which $b$ is a polynomial in the new index or eventually exceeds every prescribed linear bound in absolute value, with computable cutoff for each bound.

Discard the nilpotent transient. Split by a common multiple of the orders of all root-of-unity ratios of nonzero characteristic roots, including their ratios to $1$ when torsion. These tests are effective in number fields. Collect terms on each progression and discard zero polynomials. Write the resulting sequence as

$$
b(k)=\sum_{i=1}^s x_i(k),\qquad x_i(k)=q_i(k)\alpha_i^k.
$$

The nonzero algebraic integer bases have no torsion ratios between distinct terms. The reduced list is Galois invariant by uniqueness of the exponential polynomial representation and rationality of the values. If no base has complex modulus greater than one, Kronecker's theorem makes every base torsion and the splitting already made these bases $1$. This gives the polynomial case, including zero. Otherwise the maximum modulus grows exponentially, and one term alone is elementary. Take $s\ge2$.

Use a splitting field $L$ with degree $D$ and a place $v_0$ realizing a growing term. Take $S$ containing the infinite places and the finite prime supports of the bases and denominators of the polynomial coefficients. Use ordinary archimedean absolute values with multiplicity $e_v=1,2$ and norm-normalized finite absolute values with $e_v=1$. Outside $S$ all $x_i$ are integral. Write $H=\prod_v\|x\|_v^{e_v}$, $h=D^{-1}\log H$. Discard the finitely many polynomial roots. For some effective positive $c,C$ and all sufficiently large $k$,

$$
ck\le \log H\le Ck,\qquad \|x\|_{v_0}\ge e^{ck}.
$$

Indeed $h(x)\ge h(x_i/x_j)$ for $i\ne j$ and the latter is at least $k h(\alpha_i/\alpha_j)-O(\log(k+2))$, with positive leading coefficient. Upper bounds follow by bounding each term separately. Polynomial evaluation heights are bounded effectively by summing coefficient heights and the elementary height estimates for addition and multiplication. Strictly positive constants admit rational lower bounds by certified approximation.

At all places in $S$ take the coordinate frame except at $v_0$, where a maximizing coordinate is replaced by the sum. The project 11 left side is

$$
\left(\prod_{v\in S}\|x\|_v^{e_v}\right)^{-s}
\left(\prod_{i,v\in S}|x_i|_v^{e_v}\right)
\left(\frac{|b(k)|_{v_0}}{\|x\|_{v_0}}\right)^{e_{v_0}}.
$$

The first factor is at most $H^{-s}$. The second is bounded by an effective polynomial in $k+1$ by the product formula for the bases and coefficient bounds for the $q_i$. If $|b(k)|\le B(k+1)$ for a prescribed $B$, the product is at most $H^{-s}e^{-ck/2}$ beyond an effective threshold. Choose an integer $a\ge0$ with $C/(a+1)<c/2$. This gives exactly the project 11 inequality with parameter $a$, and the linear lower bound for $\log H$ eventually clears its explicit height threshold. The forms here have height zero.

Thus all late small values require $y\cdot x(k)=0$ for one of finitely many effectively enumerable projective vectors $y$ over $L$ with $h(y)\le4^s(s+1)^2$. Normalize one nonzero entry to $1$ and enumerate a superset via the elementary bound $2^D\exp(Dh(y))$ on the coefficients of the primitive minimal polynomial of each entry. Project 03 computes the zero set for each such recurrence. No infinite progression can occur because the distinct surviving bases stay distinct after taking any positive common power, and polynomials times distinct nonzero exponentials are linearly independent on every tail. This last assertion follows by taking successive powers of shift minus a base to kill all other terms. Taking the maximum of the finite exceptions proves the growth lemma.

## 2. Removing the cosets that could defeat the height bound

Boolean combinations of eventually periodic sets are effective. Reduce to a closed target, decompose geometrically into irreducible components and work on one $X\subseteq\mathbb A^m\times G$ at a time. Use induction on $(\dim G,\dim X)$ in lexicographic order, returning no points for an empty target. When $\dim G=0$, polynomial tests in $u_n$ are linear recurrence zero tests by sums and tensor products of transition matrices, so project 03 suffices.

Compute the connected stabilizer $H$ of $X$ under translation in $G$ alone. The stabilizer is given by the first-order condition $X+(0,h)=X$ and is a closed subgroup. If $\dim H>0$, pass to $G/H$ with the projected generators. The image of $X$ is closed since $X$ is saturated and the quotient map is open and surjective. Elimination computes the image and hit times are unchanged. This decreases $\dim G$. Henceforth take $H$ trivial.

Let $Y$ be the points $(u,g)$ of $X$ such that the fiber $X_u$ contains a translate through $g$ of some positive-dimensional algebraic subgroup of $G$. Then $Y$ is an **effectively computed proper closed subset** of $X$. Here is a construction that does not require enumerating possible subgroup degrees.

* Work over $\mathbb C$ for the proof, with polynomial operations over the algebraic numbers. On an affine chart and in a basis of invariant vector fields of $G$, form $D_v$ with indeterminate coefficients $v\in\operatorname{Lie}G$. It kills the $u$ and $v$ variables. For each ideal generator $F$ of $X$ on this chart, impose $D_v^j F=0$ for all $j\ge0$. This computation terminates. Stop at the first equality of two consecutive ideals generated by derivatives up to orders $j$ and $j+1$ for all generators. The ideal is then stable under $D_v$ by the product rule, and Noetherianity guarantees such a step.
* These equations are homogeneous in $v$. Project from the product with $\mathbb P(\operatorname{Lie}G)$, using projective elimination. The image is closed. Vanishing of all derivatives means that the analytic germ $t\mapsto (u,g+\exp_G(tv))$ lies in $X$. The preimage of $X$ is a closed analytic subset of $\mathbb C$ containing an open set, so the entire curve lies in $X$. The Zariski closure of the one-parameter subgroup is a positive-dimensional algebraic subgroup. Conversely any such translate gives a nonzero tangent direction satisfying the equations. This identifies the projected sets on overlaps, including at singular points of $X$.
* Connected algebraic subgroups of a fixed semiabelian variety over $\mathbb C$ are countable in number. They are semiabelian, with dense torsion. For example, the closure of the torsion in a semiabelian variety contains the torus, and projects onto the abelian part because all torsion there lifts to torsion by divisibility of the torus. The ambient torsion is countable. In any fixed projective embedding, the degree-$d$ part of a subgroup closure's ideal is determined by finitely many evaluation constraints on its torsion points, by finite-dimensionality. The homogeneous ideal is generated in some finite degree. This gives countably many possible closures. For a fixed connected positive-dimensional subgroup $J$, the condition $(u,g+J)\subset X$ describes the intersection of closed translates of $X$. It cannot equal $X$, since then $J$ stabilizes $X$. Over the uncountable field $\mathbb C$ an irreducible variety cannot be a countable union of proper closed subsets, for instance by Noether normalization. Thus $Y\ne X$.

An infinite subgroup in project 05 may be given only as an abstract group of algebraic points. Its Zariski closure is an algebraic subgroup of positive dimension. Since the fiber is closed, this still puts the point in $Y$. Apply the induction to $Y$ with the same sequence. It remains to find all hits in $X\setminus Y$.

## 3. Constraining only the times of a hit

Fix the logarithmic projective presentation of $G$ described below. Write the equations of $X$ as polynomials in $u$, homogeneous in the projective coordinates on $G$, by taking closure in the ambient product. No extra points arise on restriction back to $\mathbb A^m\times G$. Specialize to $u_n$. The numbers and degrees of the homogeneous equations stay bounded. Their coefficient-height sum is $O(n+1)$ with an effective constant. In fact $h(u_n)=O(n+1)$ by the local matrix norm estimates for powers of fixed matrices. Only finitely many places contribute growth, with the dimension factor needed at the archimedean places. Heights of evaluations of any fixed polynomial therefore satisfy the same estimate, even when some coefficients specialize to zero.

The boundary count of $g_n$ is bounded independently of $n$ since these points lie in a fixed finitely generated subgroup, as detailed below. Project 05, applied **in the fiber at $u_n$** with fixed complexity parameter and varying coefficients, gives

$$
(u_n,g_n)\in X\setminus Y\quad\Longrightarrow\quad
h_G(g_n)\le C_0(n+1)
$$

for computable $C_0$, where $h_G$ is the projective logarithmic height of the chosen embedding. Differences between absolute and field-relative logarithmic heights can be absorbed in the constant using the fixed field degree. The key is the uniformity of the multiplier of the coefficient heights. A finite list obtained independently for each fiber would give no cutoff.

Write $0\to T\to G\xrightarrow{\pi} A\to0$, splitting the torus over a finite extension. Standard projective height comparisons for the morphism $\pi$ and a symmetric projective height on $A$ imply $\hat h_A(\pi(g_n))\le C_1(n+1)$ at such hits. Compute the coordinates of the projected generators in their finitely generated group modulo torsion. Positivity of the canonical height pairing gives

$$
\bigl\|\,[\pi(g_n)]_{\rm free}\,\bigr\|_\infty\le C_2\sqrt{n+1}.
$$

Each coordinate is an integer linear combination of the $b_i(n)$. On a common finite subdivision by the growth lemma, either one coordinate violates this estimate beyond a computable threshold or every coordinate is polynomial. Any nonconstant polynomial also violates this estimate beyond a computable threshold. All discarded prefixes are tested directly. The torsion coordinates are eventually periodic by finite-state iteration of the recurrences modulo the torsion exponent. Thus on each surviving progression the abelian point is **constant over the entire remaining progression**.

Fix one such progression, reindexed by $k$, and subtract its first group point $g_*$. Each difference is now in $T$. To express the differences effectively, compute the kernel of $\mathbb Z^r\to A(K)$ sending the standard basis vectors to the $\pi(P_i)$. A basis maps in $G$ to finitely many fixed torus elements. The coefficient difference vector lies in this kernel, and its coordinates in that basis are integer-valued rational linear combinations of the differences $b_i(n)-b_i(n_*)$. They satisfy monic integer recurrences since subsequences on progressions are given by integer matrix powers and are closed under finite sums. Thus $g_n-g_*$ has torus coordinates given by products of powers of fixed algebraic numbers with integer recurrence exponents.

Each torus coordinate of $g_n-g_*$ has logarithmic height at most $C_3(k+1)$ at hits, by the morphism on the fixed fiber. The ordinary $S$-unit logarithm lattice for its finite list of generators now bounds each free exponent by $C_4(k+1)$. Apply the growth lemma again. Discard tails violating the bound, test their prefixes directly, and on the remaining progressions the free exponents have degree at most one. After another finite splitting the torsion factors are constant. Consequently the torus coordinates on every remaining progression have the form $\beta\gamma^k$ after reindexing.

Pull $X\setminus Y$ back by $(u,t)\mapsto (u,g_*+t)$ on $\mathbb A^m\times T$. Each polynomial or Laurent-polynomial test evaluated on the surviving subsequence is a linear recurrence over a number field. Project 03 and Boolean operations give the exact times. Together with the recursion on $Y$, this finishes the main argument. In the elliptic-curve example, the bound is on the joint point in the quotient group, so cancellation in a difference of two large rational functions causes no exception to the reasoning.

## 4. A presentation for the project 05 hypothesis

This section addresses the distinction between an abstract logarithmic compactification and the particular coordinate tests in the source. A split example is the embedding of $\mathbb G_m$ by $[1:t:t^{-1}]$, with $d\log t=t^{-1}dt$ on the affine chart and logarithmic ratios on the other charts. A product embedding handles products with abelian varieties. Compare [Goel, 2612.00876v1, Appendix A](https://hexagonmath.org/pdf/2612.00876v1#page=27). Here is a construction also for extensions that need not split as products.

After splitting $T$ over the ground field, form the associated bundle

$$
\overline G=G\times^T(\mathbb P^1)^{\dim T}\longrightarrow A.
$$

This is a product over $A$ of projective line bundles from the character line bundles of the torus torsor. It is smooth projective with a simple normal crossings boundary $D=\bigcup_i D_i$ of zero and infinity sections. The infinitesimal $G$-action trivializes its logarithmic tangent bundle. Indeed in a local torsor trivialization the torus fields give the logarithmic vertical frame and the quotient fields map onto the tangent frame of $A$. The dual forms restrict to closed invariant forms spanning the cotangent space on $G$, since $G$ is commutative.

Let $d_i$ be the defining section of $\mathcal O(D_i)$. For each $i$ choose a sufficiently positive line bundle $M_i$ so that both $M_i$ and $N_i=M_i(D_i)$ are very ample. Give $M_i$ a finite generating family $s_{ij}$ and $N_i$ a generating family including every $d_i s_{ij}$, using redundant coordinates if needed. Take the Segre embedding from all these families and one extra very ample embedding. A coordinate $x_b$ chooses one section of each family. Mark the charts where the $N_i$ choices are all of the designated form $d_i s_{ij}$. Their union is exactly $G$. Set $\Lambda_b=\varnothing$ there. When there is no boundary, mark all charts.

For an unmarked chart $x_b\ne0$, for each $i$ with an undesignated $N_i$ choice, form the companion coordinate by replacing that choice by $d_i s_{ij}$, where $s_{ij}$ is the **already chosen** $M_i$ section in $x_b$. Put those companion indices in $\Lambda_b$. The corresponding coordinate ratio cuts out $D_i$ on this chart, since $s_{ij}$ and the original $N_i$ choice are units in their local trivializations there. A designated choice excludes that boundary component from the chart. Thus every companion coordinate is nonzero on the interior of the chart, as required by the source's unit condition.

On this affine chart the logarithmic forms are polynomial combinations of the differentials of coordinate ratios $r_l=x_l/x_b$ and of $d\log r_l$ for $l\in\Lambda_b$. This follows from generation of the logarithmic differential sheaf by regular forms and local boundary logarithms, and exactness of global sections on an affine chart. For $l\in\Lambda_b$ replace $dr_l$ by $r_l\,d\log r_l$. Expand the ratios in homogeneous differentials and homogenize to a common sufficiently large degree $M$ by powers of $x_b$. This gives exactly the project 05 form

$$
\frac{\sum_{l\notin\Lambda_b} c_l(x)\,dx_l+
      \sum_{l\in\Lambda_b} c_l(x)\,(x_b/x_l)\,dx_l}{x_b^{M+1}},
\qquad \deg c_l=M.
$$

The $dx_b$ coefficient includes all denominator corrections, so radial contraction vanishes. The forms agree on overlaps and pull back to invariant forms on the group. In particular spanning, closedness and compatibility with subtraction hold for the source's derivation tests by functoriality of pullback. To obtain the subtraction laws, express the morphism on open neighborhoods by homogeneous polynomial tuples after clearing local units. Each tuple agrees wherever nonzero on the interior product since it agrees on a dense open and the target is separated. A finite subcover suffices. These ingredients give precisely a presentation of the type used by the uniform bound.

To see effectivity without assuming an oracle for line bundles, enumerate projective equations, interior chart sets, isomorphisms from the given $G$, companion sets, coefficient polynomials and law tuples over finite extensions. Check the chart cover, inverses, smoothness on the interior, nonvanishing, agreement of forms on tangent spaces, invariance, spanning, and the subtraction law by algebraic elimination. Invariance of a frame of regular forms on a commutative group implies closedness. These are sufficient finite certificates, and the construction proves the search terminates. Equations of a compactification in this search can be required to give exactly the projective closure of the interior. All tests are in characteristic zero.

Finally the boundary count in project 05 sums over primes at which every marked coordinate reduces to zero after projective normalization. Spread the group, the open immersion into its projective model, the law and the finitely many generators over the ring of integers localized at a finite set $S$. This step can be made effective by clearing denominators in finite affine covers, transition identities, morphisms and certificates of the covers by unit ideals. Equivalently, on the open defined by marked coordinates in the projective equations, spread the regular group operations and their identities and enlarge $S$ so the initial points lie in that open integrally. Outside $S$ every group combination then reduces inside the open. Thus the sum of $\log N\mathfrak p$ over the finite primes in $S$ bounds the source's boundary count uniformly.

## 5. Effectivity of the auxiliary geometry and lattices

The needed structure facts are classical. Connected subgroups and quotients of semiabelian varieties are semiabelian, and algebraic group quotients by closed subgroups exist. See [Brion, *Some structure theorems for algebraic groups*](https://arxiv.org/abs/1509.03059). To find a quotient explicitly, search over finite extensions for smooth connected algebraic group charts, law data and a surjective homomorphism with the specified kernel. Include a split torus kernel and projective abelian quotient presentation for the new group. The same search gives such a presentation for the initial group if needed. Regularity, chart identities, surjectivity, and kernel conditions are verifiable by ideal operations and algebraically closed field elimination. Characteristic zero ensures reduced subgroup schemes and smoothness of the surjective group homomorphism. The search terminates by existence, and the verified maps are sufficient for the recursion.

Projective height upper comparisons for regular maps on locally closed sets are effective using the finite polynomial tuples just described. On a point where a tuple is nonzero, its degree and coefficient heights give a linear bound in the point height by the product formula. Take a maximum over the finite cover.

For the abelian part use a symmetric very ample bundle raised to a sufficiently high power. In the corresponding complete projective embedding, doubling is represented by homogeneous quartics with no common zero on $A$. Indeed the theorem of the cube gives $[2]^*L\simeq L^4$ for symmetric $L$, and a sufficiently high power gives projective normality. Such an embedding and quartics can also be found by enumeration, checking an isomorphism, linear inversion in the new coordinates, and the basepoint-free doubling identities. Linear inversion here means the map $P\mapsto -P$ is projectively linear, certifying symmetry. The quartic estimate and homogeneous Nullstellensatz certificates for the coordinate powers in the ideal of the quartics modulo $I(A)$ give a computable $C$ with

$$
|h_A(2P)-4h_A(P)|\le C.
$$

Telescoping approximates $\hat h_A(P)$ by $4^{-j}h_A(2^jP)$ with error at most $C/(3\cdot4^j)$. The classical Néron–Tate theorem gives a positive definite real pairing on the free span of rational points modulo torsion. For a finite list, enumerate exact integer relations and certify nonzero minors of its canonical height Gram matrix by interval refinement in parallel. The two lower rank bounds eventually sum to the list length. Saturating the relation span computes the lattice of combinations mapping to torsion. For each basis image find its order by exact multiplication, then compute the kernel of the resulting finite group map by reduction modulo the common exponent. This gives the full relation lattice and a free basis with torsion data by Smith normal form. A positive lower bound for the smallest eigenvalue of the free Gram matrix is obtained by certified approximation. The torus calculation uses the analogous real log-absolute-value matrix of $S$-units, which has discrete integer image and torsion kernel on the generated group. A left inverse on a free basis supplies the linear norm bound because the sum of absolute logarithms with local weights is twice the field degree times the absolute logarithmic height.

## Scope of the deduction

[Goel, 2612.01979v1, Theorem 1A](https://hexagonmath.org/pdf/2612.01979v1#page=5) addresses effective semiabelian Mordell–Lang, with no additive factor in that theorem. The mathematical overlap with the earlier dynamical paper is substantial, including group quotients, logarithmic presentations, lattice calculations and ordinary Skolem reductions. The step to scrutinize here is uniform control of the **moving** semiabelian target by the height of the additive coordinates, together with a single computed exceptional locus in the total space. This comparison is bounded to the sources consulted. It does not establish priority. A specialist review should check the project 05 presentation and the effectivity of the reduction over varying fibers before any scientific release.

The theorem concerns a product of a vector group with a semiabelian variety. It leaves out nontrivial vector extensions, general nonlinear maps, multiple independent indices and any effective height bound on arbitrary transcendental input.
