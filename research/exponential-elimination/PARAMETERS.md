# A parameter dichotomy for exponential observations on algebraic inputs

Willy Nilsson directed the research. ChatGPT derived and wrote the argument. This is a written proof candidate assuming the complex Schanuel bound in [OpenAI's December release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex). Independent review and a priority check remain open.

## Statement

Let $K=\overline{\mathbb Q}\subset\mathbb C$, and fix **any finite tuple** $A$ of complex constants. Use the finite algebraic choices and forward exponentials of [the elimination note](ELIMINATION.md), now allowing coefficients in $K(A)$. The data variables and external first-order quantifiers range over $K$. A branch chooses successively $z_i$ from a constructible finite fiber over the input, earlier arguments and earlier $Y_j=\exp(z_j)$. The final test is constructible, and distinct argument tuples count once. There is no unrestricted quantifier over complex exponential witnesses.

Let $E=E(A)$ be the smallest algebraically closed subfield of $\mathbb C$ containing $K(A)$ and closed under forward exponentiation. It is the union obtained by alternating the adjunction of exponentials and algebraic closure. Consider the condition
$$
 E\cap \exp^{-1}(K^\times)=\{0\}. \tag{H}
$$

* If (H) holds, every such branch count is constant on the pieces of a finite constructible partition of $K^m$ over $K$. All first-order combinations of the observations also have constructible traces. For each fixed $A$ there exists an algorithm performing this reduction on all formulas, with a finite presentation depending on $A$.
* Otherwise, existential formulas with algebraic data quantification define both $\mathbb Q$ and $\mathbb Z$ inside $K$. In particular the traces are not all constructible, and even the existential theory with these observations is undecidable.

This classifies fixed parameter tuples. The first conclusion is **nonuniform in $A$**. We do not give an algorithm that takes numerical approximations to arbitrary complex parameters and finds their case or presentation. The observations for $A=\varnothing$ have the direct uniform algorithm in the elimination note.

## Why a single logarithm suffices

Every element of $E$ occurs on at least one branch of a finite construction with constants $A$. At an algebraic step choose roots of a polynomial over the preceding field, with nonzero denominators and leading coefficient required. Each coefficient uses only finitely many earlier elements. Branches may include conjugates as well. If (H) fails, pick such a construction reaching $c\ne0$ with $\exp c=\alpha\in K^\times$. Retain every branch satisfying these two conditions. For $x\in K$ ask for a retained branch and a $y\in K$ with $\exp(cx)=y$.

Every rational $x$ works by clearing denominators. For algebraic irrational $x$, the arguments $c,cx$ are rationally independent, but their transcendence degree together with both outputs is at most one if both outputs are algebraic. This contradicts Schanuel. Thus the retained branches all define exactly $\mathbb Q$. This infinite co-infinite subset of $K$ is not constructible. Relativizing quantifiers to it already interprets the rational field, whose first-order theory is undecidable by [Julia Robinson](https://doi.org/10.2307/2266510).

We can do more with the same observations. Fix one retained value $c$. The list of retained values is finite. For sufficiently large integer $N$, their $\exp(c/N)$ are distinct because their pairwise differences are fixed multiples of $2\pi i$ and division by $N$ separates the nonzero ones modulo $2\pi i\mathbb Z$. All these outputs are algebraic, being $N$th roots of $\alpha$. One additional test against a fixed algebraic constant therefore selects the desired $c$ existentially.

If $\alpha$ is a root of unity, write $c=2\pi i r$ with $r\in\mathbb Q^\times$. Then $\exp(cx/r)=1$ defines exactly $\mathbb Z$. Otherwise take $F=\mathbb Q(\alpha)$. Membership in $F$ is existential by writing a linear combination of a fixed basis with rational coefficients, using the predicate already obtained. The set
$$
 H_c=\{x\in\mathbb Q:\exp(cx)\in F\}
$$
is an additive subgroup containing $\mathbb Z$. Let $S$ contain the archimedean places and the finite prime support of $\alpha$. If $x=a/b$ is in lowest terms with $b>0$, then $y=\exp(cx)$ satisfies $y^b=\alpha^a$, hence is an $S$-unit. In the free abelian group of $S$-units modulo roots of unity the nonzero vector of $\alpha$ has every coordinate divisible by $b$. Thus the denominators are bounded, so $H_c=d^{-1}\mathbb Z$ for some fixed positive integer $d$. Testing $x/d\in H_c$ defines $\mathbb Z$ existentially. This argument uses only existence of the fixed witnesses $N,d$ and the selecting algebraic constant. The Davis–Putnam–Robinson–Matiyasevich theorem now gives existential undecidability. No assertion about the existential theory of the rational field alone is needed.

## A finite base for all remaining dependencies

Assume (H). Among finite tuples $b$ in $E$, minimize the integer
$$
 \delta_A(b)=\operatorname{trdeg}_{K(A)}(b,\exp b)
     -\dim_{\mathbb Q}\langle b\rangle.
$$
Schanuel bounds it below by $-\operatorname{trdeg}_K K(A)$. Passing to a rational basis chosen from the tuple does not change it since the omitted exponentials are algebraic over the remaining ones. Fix a minimizing basis $b=(b_1,\ldots,b_r)$, possibly empty. Write $B=\langle b\rangle_{\mathbb Q}$, $\beta=\exp b$, and $D_0=K(A,b,\beta)$. Minimality on adjoining any tuple $z$ in $E$ gives
$$
 \operatorname{trdeg}_{D_0}(z,\exp z)
 \ge \dim_{\mathbb Q}((B+\langle z\rangle)/B). \tag{1}
$$
The $\beta_j$ are multiplicatively independent modulo $K^\times$, since a nontrivial integer relation modulo constants would contradict (H). We do **not** assume algebraic independence of the $\beta_j$.

In the reduction we can allow auxiliary constants in the union of the fields
$D_0(\exp(b/N))$ over positive integers $N$, with division taken on arguments. They lie in $E$ and are algebraic over $D_0$. Every actual argument $z_i$ belongs to $E$ by finite choice and is algebraic over the coefficient field with the preceding outputs adjoined. Choose a basis $t$ of the arguments modulo $B$ from among them. For rational matrices $M,P$ we have $z=Mt+Pb$. On clearing a common denominator $d$, all outputs are Laurent monomials in $\exp(t/d)$ times rational powers of $\beta$ with their actual coherent choices. Thus (1) is an equality and $\exp(t/d)$ is algebraically independent over the algebraic closure of $D_0$.

## Finite differences of rational exponents

Here is the key function-field observation. Fix a finite extension $D$ of $D_0$ inside $E$ and a finite $K$-linearly independent list of nonzero elements $a_i\in D$. Write $\beta^q=\exp(q\cdot b)$ for $q\in\mathbb Q^r$. Consider a minimally $K$-linearly dependent list of $s\ge2$ terms
$$
 u_j=a_{i_j}\beta^{q_j},\qquad j=1,\ldots,s.
$$
For bounded $s$, every difference $q_j-q_k$ lies in one **finite** set depending only on the fixed data and the bound on $s$. Repeated terms with different indices are allowed.

To prove this choose the partial derivations of a transcendence basis of $D/K$ and extend them to the finite algebraic extension containing these terms. The common constants are $K$, since the field is finitely generated in characteristic zero and $K$ is algebraically closed. The matrix of rows $(\partial^\alpha u_j)_j$ for $|\alpha|\le s-2$ has rank $s-1$. Indeed the row spans start at dimension one. If the dimension stops increasing at a step the span is stable under every partial derivation by the product rule. Its reduced row-echelon basis then has zero derivative, since each derivative belongs to the span and vanishes on the pivot columns. A stable span of dimension below $s-1$ would give two independent constant relations. Minimal dependence gives precisely one, proving the rank assertion.

Choose $s-1$ independent rows and divide each column by $u_j$. All entries now lie in a fixed finite-dimensional $K$-subspace of $D$ regardless of the rational exponents. Indeed first logarithmic derivatives are
$$
 \frac{\partial u_j}{u_j}
 =\frac{\partial a_{i_j}}{a_{i_j}}+
   \sum_h (q_j)_h\frac{\partial\beta_h}{\beta_h},
$$
and each additional derivative of the numerator acts on that ratio by differentiation plus multiplication by the displayed logarithmic derivative. This constructs a finite spanning list by induction. If $\sum \lambda_j u_j=0$ is the constant circuit relation, the divided matrix has kernel generated by $(\lambda_j u_j)_j$, with all $\lambda_j\in K^\times$. Its signed maximal minors therefore express every $u_j/u_k$ as a quotient of nonzero elements of a fixed finite-dimensional $K$-space in $D$. So too for $\beta^{q_j-q_k}$ after absorbing the finitely many $a_i$.

On a normal projective model of $D/K$ the principal divisor map is injective modulo $K^\times$. Consequently some $r$ prime divisors give an invertible integer valuation matrix $V=(v_i(\beta_h))$. At any fixed prime divisor the valuations of nonzero elements of a finite-dimensional $K$-space form a finite set. Distinct valuations force linear independence over $K$. Thus $V(q_j-q_k)$ belongs to a bounded set of **integers**, since the quotient just obtained belongs to $D$. This proves finiteness even though no common denominator of the original exponents was assumed. For $r=0$ there is only the empty difference.

## Elimination on the original data

Apply the induction in [the elimination note](ELIMINATION.md). Constructible tests with auxiliary coefficients evaluated on inputs in $K$ are themselves constructible over $K$. Expand the finitely many coefficients of each polynomial in a basis of their $K$-span and set every component equal to zero.

In the nonidentity case the finite-fiber argument gives an annihilator
$$
 \sum_{u}c_u(x)Y^u=0
$$
with fixed finite support on each constructible input piece and all $c_u(x)\ne0$. All coefficients at all algebraic $x$ in this piece lie in a fixed finite-dimensional $K$-space with a basis $a_i$ in some common field $D$. This follows by using polynomial coefficient tests in the field elimination and clearing any denominators. The input values are algebraic.

For an actual solution write $z=Mt+Pb$ as above. Group the terms by the row $uM$. Algebraic independence of $\exp(t/d)$ forces each group sum $\sum c_u(x)\beta^{uP}$ to vanish. Expand the coefficients in the basis $a_i$, omit zero components and take a minimal $K$-linear circuit among the resulting terms. It must use at least two distinct $u,v$, since the $a_i$ are independent. The finite-difference result gives a finite list of possibilities for $q=(u-v)P$. Hence every accepted branch in this case satisfies a relation from a finite list of the form
$$
 (u-v)\cdot z=q\cdot b,\qquad u\ne v. \tag{2}
$$

Partition by the first satisfied condition, tested on the branch. Solve it for the last argument with nonzero coefficient. As before, divide earlier arguments by a positive integer to make their coefficients integral. The eliminated argument now has one extra additive constant in $B$ and its output one extra multiplicative constant of the form $\exp(q'\cdot b)$ for a fixed rational vector $q'$. Both are permitted auxiliary constants. The specialized branch map remains bijective and all retained fibers remain finite. The identical-polynomial case and the final inclusion-exclusion for Boolean tests are unchanged. This proves constructibility of all counts. Field quantifier elimination on $K$ then handles the external data quantifiers.

## Why a finite presentation suffices

This section concerns algorithm existence for fixed $A$. It does not infer a presentation from approximations to $A$. For $r=0$ no coherent roots are needed. Otherwise take an invertible valuation matrix on a model of $D_0$ as above and let $d$ be the absolute determinant. Fix $v=\exp(b/d)$ and $D_1=D_0(v)$. The actual tuple $(A,b,\beta,v)$ has a finite presentation over the computable algebraic numbers by generators of its polynomial relation ideal. No infinite list of choices of roots needs to be encoded.

Indeed $v_1,\ldots,v_r$ generate a pure subgroup modulo powers in the following sense. If $v^a=w^N$ for $a\in\mathbb Z^r$ and $w\in D_1^\times$, then $a\in N\mathbb Z^r$. The extension $D_1/D_0$ is Galois with group a subgroup of $\mu_d^r$. Since $w^{Nd}=\beta^a$, the ratios $\sigma(w)/w$ form a character of this subgroup. Every such character extends to $\mu_d^r$ by the divisibility of $K^\times$, so $w/v^j\in D_0$ for an integer vector $j$. Then $\beta^{a-Nj}=(w/v^j)^{Nd}$. Applying the valuation matrix and its adjugate gives $a-Nj\in N\mathbb Z^r$.

For any $N$, adjoining the actual $\exp(b/(dN))$ to $D_1$ therefore gives degree $N^r$. Otherwise its Galois group would be a proper subgroup of $\mu_N^r$, killed by some nontrivial character. The corresponding monomial in the roots would belong to $D_1$, contradicting the preceding power property on taking $N$th powers. Thus the equations $T_i^N=v_i$ give the full presentation over $D_1$. Changing to a multiple of $N$ by taking powers respects the actual roots. This supplies exact arithmetic on the needed coefficient fields with no analytic root oracle.

For clarity, the following implements the bounds in the finite-difference step using only fixed divisor data. Fix a normal model and an invertible valuation matrix for the $\beta_h$ on $D_1$. Include affine charts for the chosen prime divisors, their prime ideals and field identifications in the finite presentation. At any stage take $D=D_1(\exp(b/(dN)))$ for a common $N$. Construct the finite spans of logarithmic derivatives and minors above by field arithmetic. For a quotient $\beta^q=S/T\in D$ take norms to $D_1$. The norms of numerator and denominator lie in computable finite-dimensional $K$-spaces by expanding the determinant of multiplication on the known finite basis. If the resulting valuation matrix is denoted by $V_1$, the valuation vector of the norm of the quotient equals $[D:D_1] V_1q$ by clearing a denominator of $q$.

On a fixed affine chart, clear common denominators in a finite span. To bound the valuations of its nonzero numerators, intersect that span with successive symbolic powers of the height-one prime until the intersection is zero. This terminates by finite dimensionality and the discrete valuation. Symbolic powers are computable by taking the isolated primary component of the ordinary power, and intersections with the span by linear algebra on polynomial remainders. The common denominator has an exact valuation by the same method. These operations are over the computable algebraic numbers. They yield a finite box of integer valuation vectors and hence a finite superset of candidate $q$ by matrix inversion. Extraneous possibilities are harmless because (2) is tested. This proves the claimed nonuniform algorithm.

## Context and limitations

The predimension argument and control of coherent roots are related to [Kirby's work on finitely presented exponential fields](https://msp.org/ant/2013/7-4/ant-v7-n4-p07-p.pdf). The derivative argument is in the tradition of [Brownawell and Masser on vanishing sums over function fields](https://doi.org/10.1017/S0305004100066184). [Shkop's result on algebraic roots of exponential polynomials](https://doi.org/10.1080/00927872.2010.489918) concerns the algebraic-coefficient setting. The proposed claim to compare further is the exact parameter boundary for all finite algebraic choices, branch counts and external quantification over the algebraic data field. It concerns a restricted observation language. In particular it says nothing about deciding unrestricted complex exponential equations.
## Exact complexity in the arithmetic case

Even if (H) fails, there is a **nonuniform pointwise algorithm** for each fixed finite complex tuple $A$. Given any of the finite branch descriptions above and an *explicit algebraic input tuple*, it computes the number of accepting branches. The parameter presentation is fixed once for all descriptions. This statement concerns the primitive observations, before unrestricted external data quantification.

Choose a minimizing basis $b$ as in (1), which needed no hypothesis (H). By an integral unimodular basis change split it into $b_0,b_1$ with $\exp b_0$ algebraic and $\exp b_1$ multiplicatively independent modulo $K^\times$. Indeed the lattice of combinations with algebraic exponential is saturated, since a root of a nonzero algebraic number is algebraic. The proof of (1) is unchanged. For $b_1$ the preceding finite presentation and coherent-root argument work over all of $D_0$, including $b_0$. For each coordinate $c$ of $b_0$ supply $\alpha=\exp c$ and a fixed rational isolating rectangle selecting $c$ among the logarithms of $\alpha$, with $c$ in its interior and no logarithm on its boundary. Such a finite choice exists. One can enumerate a computable logarithm of $\alpha$ plus integral multiples of $2\pi i$ and approximate until a value is certified inside. Then $\exp(c/N)$ is specified exactly by refining approximations until they select one of the finitely many distinct algebraic roots of $T^N-\alpha$. The isolating data, the chosen basis and its algebraic presentation are advice depending on $A$, not output from a uniform recognition procedure.

Thus the field $D_\infty=\bigcup_{N\ge1}D_0(\exp(b/N))$ is computable as a directed union along divisibility. Use a computable algebraic closure with a computable embedding of this field, by [Rabin's theorem](https://homepages.math.uic.edu/~mht/papers/valued-fields.pdf#page=4). The image of the embedded field need not be decidable. We will also use this procedure after adjoining finitely many formal independent variables with all their coherent rational powers. Such a tower is again computable by ordinary rational-function arithmetic with common denominators in the exponents.

In each such algebraic closure, rational linear dependence of a given finite list is decidable. Search for a presentation of its elements in a common finite simple extension of a finite stage of the directed union. Enumerate stages, monic irreducible polynomials over them, roots in the closure and expressions in the root. Verify the expressions by equality in the computable closure. This terminates by algebraicity and the primitive element theorem. Irreducibility over a finite stage is effective by polynomial factorization over finitely generated extensions of $K$. Within this presentation, expand in the simple-extension basis and a finite basis over a purely transcendental field over $K$, clear denominators and compare coefficients. The resulting finite algebraic-number linear system over $\mathbb Q$ is effective.

Now process all choices of the finite computation in a single list, including choices on alternative branches. Finite constructible fibers have computable cardinalities by field elimination and their elements can be enumerated until that count is reached. Keep a list $t$ of arguments already encountered that form a rational basis modulo $B$ of the arguments processed so far. The current algebraically closed field is algebraic over $D_\infty$ with independent variables for $\exp t$ and all their coherent rational powers adjoined. Maintain existence of an embedding into $\mathbb C$ over the specified constants, matching all processed exponentials and these powers. Its image lies in $E$ by construction.

* If the next argument $z$ is in the rational span of $b,t$, its exponential and all rational powers with the prescribed arguments are given by the recorded coherent systems.
* Otherwise $\exp z$ is transcendental over the current embedded field. Indeed (1) applied to $(t,z)$ requires at least $|t|+1$ degrees of transcendence, and the current field contributes only $|t|$. Adjoin a fresh indeterminate and all its coherent rational powers, mapping them to $\exp(qz)$ for rational $q$. This extends the embedding, which extends further to an algebraic closure. Computationally take the new tower **over the current computable closure** and apply Rabin again, carrying the previously stored elements through the computable embedding. This new closure is still algebraic over the original directed tower with all the independent variables used so far. Their finite-stage fields remain computably embedded, so the preceding rational-dependence procedure still applies.

Existence of the embedding suffices. All the algebraic choices at each stage are exhausted in an algebraically closed field, and a finite constructible fiber acquires no extra points upon extension. Hence this process counts the actual complex branches without assigning numerical approximations to arbitrary parameters.

When (H) fails, enumeration over the computable data field now shows that the existential theory is recursively enumerable. The existential definition of the integers and the Davis–Putnam–Robinson–Matiyasevich theorem make it recursively enumerable complete under many-one reductions. Moreover the full first-order theory is Turing equivalent to true first-order arithmetic. One direction relativizes to the interpreted integers, with the nonnegative integers definable by sums of four squares. In the other direction, code the computable domain and the uniform pointwise observation algorithm in arithmetic and translate the quantifiers. These bounds are for each fixed $A$ and the specified observation language.
