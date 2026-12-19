# Exact tests of finite algebraic choices and nested exponentials

Willy Nilsson directed this research. ChatGPT performed the mathematical work. This is a written deduction using the [OpenAI Schanuel theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) as input. The [December paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex) states the equivalent rank formulation used below. No kernel replay or independent expert review of the deduction is claimed.

## Elimination theorem

Put $K=\overline{\mathbb Q}\subset\mathbb C$. At input $x\in K^m$ evaluate a finite sequence of rules

$$
C_i(x,z_1,\ldots,z_i,Y_1,\ldots,Y_{i-1}),\qquad Y_i=\exp(z_i),\quad 1\le i\le n.
$$

Each $C_i$ is constructible over $K$ (a Boolean combination of polynomial equations). For every choice of previous coordinates the possible $z_i\in\mathbb C$ form a finite set, possibly empty. Each distinct tuple $z$ is one branch, without multiplicities. Accept it by any constructible test $R(x,z,Y)$ over $K$.

**Claim.** An algorithm returns a finite constructible partition of $K^m$ with the exact number of accepting branches on each part. In particular any first-order combination of such relations on algebraic inputs, including quantification over $K$, reduces effectively to algebraically closed field logic. It gives the same answer whether those final polynomial tests are evaluated on algebraic tuples in $K$ or in $\mathbb C$. The branch variables themselves can be transcendental.

An input description may require finiteness only on the prefix satisfying the preceding rules with the $Y$ coordinates free. Such rules can be made globally finite by excluding the locus where the fiber in $z_i$ is infinite. This locus is computable by ordinary field quantifier elimination. More generally one needs a promise that this exclusion discards no actual exponential prefixes.

## Proof

Use effective quantifier elimination for algebraically closed fields of characteristic zero (ACF) throughout. The number of elements in a constructible finite fiber of the line is uniformly bounded. In a finite disjunction of basic sets any nonempty finite piece must include a nonzero polynomial equality specialized in that line variable, giving a degree bound. Counts up to that bound are first-order tests.

The exponential input states

$$
\operatorname{trdeg}_{K}K(z,Y)\ge \dim_{\mathbb Q}\langle z_i\rangle.
$$

This follows by applying the independent-tuple bound to a basis chosen from the $z_i$. Conversely, each $z_i$ is algebraic over the field of the preceding data, and each $Y_i$ is algebraic over the exponentials of such a basis by clearing denominators. Thus equality holds, including for the transcendence degree of $K(Y)$ alone. In particular any polynomial $F\ne0$ over $K$ with $F(Y)=0$ forces **two distinct monomials of its support to have equal exponent sums**. Indeed choose a rational basis $b_j$ of the arguments and clear denominators by $d>0$. The numbers $\exp(b_j/d)$ are algebraically independent by the same rank equality since their field contains the $Y_i$ as Laurent monomials. Terms can cancel only within the same Laurent monomial. Rank zero is included.

Induct on $n$. With no rule, evaluate $R$ by field logic. By inclusion-exclusion and complements relative to the set of all branches, it suffices to count branches where a finite list of polynomial equations $P=0$ holds. Split by whether every listed polynomial is identically zero **as a polynomial in $Y_n$** after fixing $x,z,Y_{<n}$.

* In the identical case count the $z_n$ satisfying $C_n$ and these coefficient equations by field logic on the prefix. For each possible value $j$ of this count, apply induction to the test that its value is $j$, multiplying the answer by $j$.
* Otherwise temporarily treat every $Y_i$ as a free nonzero coordinate. For fixed $x$, the incidence defined by all $C_i$, the equations and the nonidentity condition has finite fibers over $Y_{<n}$. The $z$ choices are finite successively, then $Y_n$ has only finitely many choices. Thus its projection to $Y$ has dimension at most $n-1$.

In the second case compute a nonzero annihilating polynomial $F_x(Y)$ uniformly on a finite partition of the input. Indeed eliminate $z$, expand in disjunctive normal form and discard empty pieces by ACF. Each surviving piece must contain an equality nonzero as a polynomial in $Y$, or that piece would contain a nonempty open set. Pick one such polynomial per piece by coefficient tests and multiply. Partition by support after specialization. Empty projections need no further work. Coefficients here are algebraic precisely because the inputs are algebraic.

Each actual accepting branch of this second kind must satisfy one of the finite list of nontrivial relations $(u-v)\cdot z=0$ from distinct support exponents of $F_x$. Partition by the first satisfied relation to avoid double counting. Select the **last** nonzero index $j$ and write $d z_j=\sum_{i<j} a_i z_i$ with $d>0$ integral and $a_i$ integers. Use rules with arguments $w_i=z_i/d$ for $i<j$, omit rule $j$, and leave later arguments unchanged. In all formulas substitute

$$
z_i=dw_i,\quad Y_i=\exp(w_i)^d\quad(i<j),\qquad
z_j=\sum_{i<j}a_iw_i,\quad Y_j=\prod_{i<j}\exp(w_i)^{a_i}.
$$

Move the original $C_j$ to the final test along with all case conditions and earlier failed relations. Every retained rule still has finite fibers. Negative powers have nonzero denominators. The substitution is bijective on these actual branches, since the argument $w_i$ is uniquely determined by $z_i$ and we have never chosen an arbitrary root of $Y_i$. Induction now reduces the number of rules. This finishes the algorithm.

## What this covers

* A scalar expression may use field operations with definedness guards, finite polynomial root choices, complex exponential and further algebraic operations at arbitrary fixed depth. Repeated occurrences of the same chosen root must share the same variable. To retain an algebraic choice as data without using its exponential, ignore the extra output of its rule.
* A fixed-size matrix exponential is allowed at any stage. Enumerate a distinct eigenvalue list with multiplicities by factoring the characteristic polynomial as a formal identity. Choose the length by finite cases. At its own rule require each proposed eigenvalue to satisfy the characteristic polynomial, ensuring finite prefix fibers before checking the full factorization. For an eigenvalue $\lambda$ of multiplicity $m$ impose the interpolation equations $p^{(j)}(\lambda)=\exp(\lambda)$ for $0\le j<m$ on a polynomial of degree less than the matrix size. The confluent interpolation matrix is invertible. Jordan normal form gives $\exp(M)=p(M)$ even at eigenvalue collisions. Ordering the distinct eigenvalues duplicates witnesses, harmless for existence, or divide by the factorial of the list length on each case for counts of the original choices. Intermediate matrices at successive stages need not commute.
* In the purely scalar polynomial case flatten a sum to $\sum_j P_j(x)\exp(t_j(x))$ by addition of exponents. Group equal values of the $t_j$ and require each group of coefficients to sum to zero. The collision argument justifies this test, and equality of arguments lowers the nesting depth. For instance $\exp(\exp(x))+\exp(\exp(y))=2\exp(\exp(z))$ holds on algebraic inputs exactly on the diagonal. [Shkop (2011)](https://doi.org/10.1080/00927872.2010.489918) already proves collapse for exponential polynomials in one variable under Schanuel. The extra content proposed here is a uniform count for multivariable finite algebraic correspondences and its use in a decision dichotomy.
* The algebraic proof applies to any homomorphism from an additive algebraically closed field of characteristic zero to its multiplicative group satisfying the same rank bound. For a local $p$-adic exponential with a Schanuel bound on its convergence disk, extend the homomorphism abstractly to the additive group of $\mathbb C_p$ by divisibility of $\mathbb C_p^\times$. For any finite tuple, multiplying by a common $p^m$ into the disk preserves rational rank and transcendence degree of arguments together with outputs. Thus every extension satisfies the same bound. The branch counts on algebraic inputs are therefore extension-independent. For interpretation as ordinary local analytic tests impose that all reachable prefixes are in the disk. Membership in that disk is a separate promise. This statement takes the local bound as an explicit premise.

## Sharp restrictions

Replacing algebraic constants by arbitrary named complex constants fails. A single named period $2\pi i$ gives the test $\exp(2\pi i x)=1$ on $K$, defining precisely the integers. With polynomial equalities this already gives existential undecidability by Hilbert's tenth problem. With unrestricted complex quantification the formula $\forall t\ (\exp(t)=1\Rightarrow\exp(tx)=1)$ also defines the integers. No order, arbitrary logarithm, unrestricted complex witness or chosen analytic root branch is part of the proof. Only final constructible tests have been eliminated. The algorithm does not compute a constructible graph for the transcendental output itself.
