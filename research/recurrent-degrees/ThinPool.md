# A pool of thin recurrence ranges can define multiplication

**Written construction for review, 17 December 2026.** Willy Nilsson directed the research. Claude Fable proposed the thin-branch conjecture considered here. Codex developed the construction and finite checks below. The proof uses a lower bound for linear forms in logarithms due to Baker and Wüstholz. Lean checks the recurrence unconditionally and the multiplication argument given a finite Fourier estimate. The analytic input and the full counterexample remain written arguments. No priority claim is made.

## Statement

For an integer sequence $u$ satisfying a monic homogeneous recurrence with integer coefficients, retain the single predicate $U=\{x\in\mathbb N:\exists n,\ u(n)=x\}$. The available language is $0,1,+,<$ and $U$. In particular the sequence indices and branch labels are unavailable.

Call a normalized branch *thin* here if its dominant exponential scale exceeds one, the largest polynomial degree at that scale is positive, the leading phase function has maximum zero and there are infinitely many nonnegative values in its range. There exists such a recurrence with the following properties.

* After any normalization stride identifying roots whose quotients are roots of unity, **every** branch is exponentially growing in absolute scale with a leading phase function of maximum zero, a repeated dominant root, and infinitely many positive values. Its positive indices have density zero.
* The single predicate defines the graph of squaring by an existential formula. Thus it defines multiplication and its full first-order theory has the degree of true arithmetic.

Conjecture T assigns decidable theory to a range with only thin surviving branches. The construction contradicts this unrestricted version. The proposed rule assigns level zero here since there are no visible branches. The construction uses three independent rotations and lower-order polynomial terms, including repeated roots at 1 on thin branches. It leaves open the example based on just $3+4i$ and the case where every root of unity is simple.

## 1. Three simultaneous visits

Take the Gaussian primes $\pi_0=2+i$, $\pi_1=3+2i$, $\pi_2=4+i$, with norms $d_j=5,13,17$, respectively, and write $\alpha_j=\pi_j/\overline{\pi_j}$. Their six prime factors counting conjugates are pairwise nonassociate. The valuations at the three $\pi_j$ therefore show that the $\alpha_j$ are multiplicatively independent.

By [Baker and Wüstholz, *Logarithmic forms and group varieties*](https://doi.org/10.1515/crll.1993.442.19), there exist $c,C>0$ such that

$$
 \left|1-\prod_{j=0}^2\alpha_j^{h_j}\right|\ge c K^{-C}
 \quad(0<\|h\|_\infty\le K,\quad h\in\mathbb Z^3).
$$

Indeed, sum the principal logarithms with coefficients $h_j$ and add an even multiple of $\log(-1)$ to put the imaginary part in $[-\pi,\pi]$. The coefficients are $O(K)$ and the form is nonzero. On this interval the chord length is at least $2/\pi$ times the arc length.

Fix an integer $L>C+3$ and put $m=2L+2$. Define

$$
 S_j=\{t\in\mathbb N:2t(1-\operatorname{Re}\alpha_j^t)^m<1\}.
$$

**Claim.** For every $x\in\mathbb N$ there are arbitrarily large $n$ such that $n+jx\in S_j$ for $j=0,1,2$. We can also require $n$ to lie in any prescribed residue class.

Write $n=a+s r$ for fixed $s\ge1$, $0\le a<s$, and average

$$
 \prod_{j=0}^2\left(\frac{1+\operatorname{Re}\alpha_j^{n+jx}}2\right)^K
$$

over the $K^L$ integers $K^L<r\le2K^L$. For $|z|=1$ the Laurent polynomial $((1+\operatorname{Re} z)/2)^K=4^{-K}z^{-K}(1+z)^{2K}$ has nonnegative coefficients summing to one, with central coefficient at least $1/(2K+1)$. The product thus has constant contribution at least $(2K+1)^{-3}$. For a nonzero frequency $h$ the absolute value of the averaged oscillating factor is at most

$$
 \frac{2}{K^L\left|1-\prod_j\alpha_j^{s h_j}\right|}
 \le \frac{2s^C}{c}K^{C-L}.
$$

The shifts $a+jx$ contribute only factors of modulus one. Since the absolute coefficient weights sum to one, the same error bound applies to the whole nonconstant part. For all sufficiently large $K$, the average is at least $\tfrac12(2K+1)^{-3}$. At some $r$ the product reaches this lower bound, so each factor does too. Taking logarithms and using $1-z\le-\log z$ for $0<z\le1$ gives $1-\operatorname{Re}\alpha_j^{n+jx}=O(\log K/K)$ simultaneously. As $x,a,s$ are fixed, $t=n+jx=O(K^L)$, and $2t(1-\operatorname{Re}\alpha_j^t)^m=O((\log K)^m/K)$ tends to zero. This proves the claim.

Taking $x=0$ gives infinitely many hits in every progression for each $S_j$. Each $S_j$ has density zero there, since the windows shrink to the point 1 and every positive power of $\alpha_j$ is an irrational rotation. Apply equidistribution first to a fixed arc around 1 and then shrink the arc.

## 2. One integer recurrence

Use the common even base $H=2^{5m+4}$ and put

$$
 Z_j(t)=\operatorname{Re}(\pi_j^{2t}),\qquad
 v_j(t)=d_j^{mt}-2t(d_j^t-Z_j(t))^m,\qquad
 w_j(t)=H^t v_j(t).
$$

Here $Z_j(t)$ is integral, $Z_j(t)/d_j^t=\operatorname{Re}\alpha_j^t$, and $v_j(t)$ is an odd integer, positive exactly on $S_j$. Define the offsets $(b_0,b_1,b_2,b_3,b_4)(t)=(0,t,2t,t^2,2t^2)$ and interleave fifteen rows by

$$
 u(15t+5j+q)=15(w_j(t)+b_q(t))+5j+q,
 \qquad 0\le j\le2,\quad 0\le q\le4 .
$$

Since $2t^2<H^t$, each of the five rows for $j$ contributes all and only the indices in $S_j$. A negative integer inside the parentheses still gives a negative value after tagging.

To see the monic integral equation explicitly, set $\rho_j=Hd_j^m$. In

$$
 w_j(t)=\rho_j^t\bigl[1-2t(1-\operatorname{Re}\alpha_j^t)^m\bigr],
$$

the exponential roots are $\rho_j\alpha_j^k$, $-m\le k\le m$, with coefficient polynomials of degree at most one. For $0\le k\le m$ these are Gaussian integers $Hd_j^{m-k}\pi_j^{2k}$, paired with their conjugates for negative $k$. Thus

$$
 P(X)=(X-1)^3\prod_{j=0}^2\prod_{k=-m}^m(X-\rho_j\alpha_j^k)^2
 \in\mathbb Z[X]
$$

annihilates each row. The full sequence satisfies $P(E^{15})u=0$ for the forward shift $E$.

### Why normalization cannot change the type

Let $\beta_j=\rho_j^{1/15}>1$, let $\zeta$ be a primitive fifteenth root of unity, and let $A>0$ be the constant Laurent coefficient of $(1-(z+z^{-1})/2)^m$ (its mean on the unit circle is positive). In the expansion at full index $N$, the coefficient of $N(\beta_j\zeta^k)^N$ is

$$
 -\frac{2A}{15}\sum_{a=5j}^{5j+4}(\beta_j^{-1}\zeta^{-k})^a .
$$

Indeed on $N\equiv a\pmod{15}$ substitute $t=(N-a)/15$ and expand the indicator as $15^{-1}\sum_k\zeta^{k(N-a)}$. The five-term geometric sum is nonzero since the ratio has modulus below one. The other two groups have different radii, and every nonconstant angular mode has a different fifteenth power because $\alpha_j$ is nontorsion. Hence no other mode contributes to these coefficients. All fifteen roots occur in the minimal polynomial. Indeed on a term $Q(N)\lambda^N$ the difference $E-\lambda$ lowers the polynomial degree, whereas $E-\mu$ with $\mu\ne\lambda$ preserves it, so each nonzero mode can be isolated by annihilating the others. In particular any stride identifying torsion quotients is a multiple of 15.

Every normalized branch is therefore a restriction $t=a+s r$ of one row. Its degree-one leading phase function on the rotation circle is a negative constant times $(1-\operatorname{Re}(\alpha_j^a z))^m$, with maximum zero. The top real root is repeated, and the closure of the powers of $\alpha_j^s$ is the whole circle. Section 1 gives infinitely many positive values on each such restriction, unbounded because $w_j(t)\ge H^t$ there. Thus every branch is thin. There is no affine branch to supply a periodic mask.

## 3. Reading the hidden indices

A residue tag $5j+q$ is available by testing $15a+5j+q\in U$. This recovers the unary predicate $A_{j,q}$ of decoded numbers $a=w_j(t)+b_q(t)$ for $t\in S_j$. No division of variables is required.

For $f(t)=t$ use slots $q=1,2$ and for $f(t)=t^2$ use slots $q=3,4$. Require

$$
 a\in A_{j,0},\qquad b\in A_{j,q},\qquad c\in A_{j,q+1},
 \qquad a\le b\le c\le 2a,\qquad a+c=2b,
$$

where $q$ is the first of the two indicated slots. The intended triple at any one hit satisfies these conditions, since $2t^2<H^t\le w_j(t)$.

Conversely, associate the three values with indices $r,s,t$, respectively, and set $h=\min(r,s,t)$. A positive decoded slot at index $u$ is between $H^u$ and $H^{2u}$. For $u\ge1$ this follows from $H>2d_j^m$ and the bound on the offsets, while at zero the slot is 1. Comparability gives $H^{\max(r,s,t)}\le2H^{2h}$, hence $\max(r,s,t)\le2h$. The progression equation implies

$$
 H^h\mid 2(f(t)-f(s)).
$$

The right side has magnitude at most $8h^2<H^h$, so $t=s$. The progression then implies $w_j(r)=w_j(s)$. Since $v_j$ is odd, the exponent of 2 in $w_j(u)$ at every hit is exactly $(5m+4)u$. Consequently $r=s=t$.

Use both triples with the same anchor $a$ and read the two first offsets by addition. This defines exactly the partial graph $G_j=\{(t,t^2): t\in S_j\}$. Every test so far is existential in the additive language with $U$.

## 4. Squaring on every input

Given $x,y\in\mathbb N$, ask for $n,y_0,y_1,y_2$ with

$$
 G_0(n,y_0),\qquad G_1(n+x,y_1),\qquad G_2(n+2x,y_2),
 \qquad y_0+y_2=2y_1+2y .
$$

The second difference forces $y=x^2$. The simultaneous-visit claim gives witnesses for every $x$. Polarization defines multiplication, also existentially. Conversely $u$ is computable, so its nonnegative range is arithmetically definable. Thus the sentence theory has precisely the Turing degree of true arithmetic.

This counterexample concerns interaction among thin branches. It does not settle the four-row classification away from the thin locus, or contradict the proposed upper bound for survivors with only simple roots of unity. Treating every thin branch as harmless would miss the ability to align three partial graphs.

## 5. Formal verification scope

The four Lean modules below are part of the [combined build](README.md). The counterexample as a whole remains a written result.

* [Extensions.ThinRecurrence.realized](unified/Extensions/ThinRecurrence.lean) establishes a positive-order monic integral recurrence and exact equality of its nonnegative range with the tagged pool, for **every** $m$. The proof constructs a finitely generated $\mathbb Z$-module containing all shifts. The Noetherian property gives a monic relation. This argument does not need the explicit annihilator or its minimality.
* [Extensions.ThinDecoder.concrete_bounds](unified/Extensions/ThinDecoder.lean) proves the marker estimates using integer pairs for the complex powers. The same file proves the tag reading, equality of all three indices and the partial square graphs. Its theorem `Extensions.ThinDecoder.concrete_product` needs just the simultaneous-hit property `Hits (values m)`.
* [Extensions.ThinVisits.hits_of_moments](unified/Extensions/ThinVisits.lean) proves the hits from a finite average inequality on the actual Gaussian powers. It uses Bernoulli's inequality in place of logarithms. For $0\le u\le1$, if $r(1-u)\ge1$ then $(1+(1-u))^r\ge2$ and $u(1+(1-u))\le1$. Hence $u^{r^2}\le 2^{-r}$. A larger product forces all three $1-\operatorname{Re}\alpha_j^t$ below $2/r$.
* [Extensions.ThinFourier.multiplication](unified/Extensions/ThinFourier.lean) combines the geometric series estimate, the visits, the recurrence and the decoder. Its assumption is `Expansion m`. The conclusion is a monic recurrence for the concrete sequence and the equivalence of the displayed existential predicate with multiplication on every triple of naturals.

### Matching the remaining input to Section 1

Use $K=r^2$, $N=K^L$, and average at $n=N+i$ for $0\le i<N$. This changes only the initial phases in Section 1. For each fixed $x$, the finite Laurent expansion has the form

$$
 \mathrm{joint}(r,x,N+i)=a+\operatorname{Re}\sum_j c_j z_j^i.
$$

Here $j$ enumerates the nonzero frequency triples. The constant $a$ is at least $(2K+1)^{-3}$, $\sum_j|c_j|\le1$ and $|z_j|=1$. The Baker–Wüstholz bound gives $2\le E|z_j-1|$ with $E=2K^C/c$. For all sufficiently large $r$ the two numerical requirements of `Expansion` hold,

$$
 N2^{-r}+E<Na,\qquad 2(2N+2x)2^m<r^m.
$$

Indeed $L>C+3$ and $m=2L+2$. Constructing that finite expansion in Lean, including the Diophantine lower bound and choice of scale, remains open. The proof that every normalized branch is thin, the encoding as a first-order syntax tree and the final computability reductions are also written steps. The decoder is a predicate assembled from addition, numeral multiples, comparisons, membership tests and existential quantification.

## 6. What the external Positivity result supplies

The [readable edition of Alpöge, Anonymous and Claude](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14) separates its public [statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/statements/SkolemPositivity.lean) from the [project proof](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/03-effective-mordell-skolem-ridout/src/Statements/SkolemPositivityProved.lean#L55). The public specification uses a placeholder. The project declaration to inspect is `SkolemPositivityProof.theoremProved`, which uses `Arithmetic.Roth.Positivity.signThresholdEffective_unconditional`. This is a source comparison. No external build from that project was imported or replayed here.

The sign threshold compares the original sequence with the **entire** contribution at maximal modulus on each nonempty class on its prescribed stride. It requires a nonzero constant coefficient in the characteristic polynomial and bounds on the coefficients and initial values. It retains lower polynomial degrees at that modulus. This distinction matters because the degree-one term of our example is always nonpositive. The degree-zero term gives all the positive visits. A sign comparison alone does not classify the first-order theory of a union of ranges.

For an individual tangency, one also has to track the exact angular endpoint. Suppose $A>0$ and the dominant bracket is
$\kappa-(At+\kappa-b)(1-\cos\theta)-B\sin\theta$.
For $-\pi<\theta<\pi$ put $y=\tan(\theta/2)$. Multiplication by $1+y^2$ gives $\kappa-2By-(2At+\kappa-2b)y^2$. If $\kappa=0$, $B\ne0$ and $At>b$, positivity is strictly between the angles $0$ and $-2\arctan(B/(At-b))$. The approximation $-2B/(At)$ need not decide a discrete hit. For phases $l^t/z$ the target is generally inhomogeneous. On passing to $t=a+sr$ the coefficient of $r$ is multiplied by $s$, so the numerical critical-window test in the Positivity result must be applied on its own stride.

## Finite checks

Run `python3 -I -S -B thin_pool.py` in this directory. The script tests the displayed recurrence, signs, tagging, both progression tests and all available second differences in the first 256 terms per row. It checks illustrative exponents $m=1,2,4,8$. For $m=8$ it recovers partial graphs of sizes 87, 89 and 86 and checks 663 triples covering 119 distinct inputs. The finite checks do not determine an exponent sufficient for infinitely many simultaneous visits.
