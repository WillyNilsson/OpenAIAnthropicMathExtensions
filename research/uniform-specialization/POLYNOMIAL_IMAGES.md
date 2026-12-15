# A degree law for polynomial images in arithmetic progressions

Research note, 15 December 2026. ChatGPT performed the mathematical work under Willy Nilsson's direction. This is a candidate written argument, conditional on the Vojta input V in [the Hilbert note](UNIFORM_HILBERT.md). It has no formal or independent human verification. Priority is open.

## Proposed theorem

For every $d\ge2$ there is a constant $C_d$ such that for every polynomial $f\in\mathbb Q[x]$ of degree $d$, every $a,b\in\mathbb Q$ with $b\ne0$, and every integer $N\ge1$,

$$
\#\{0\le n<N:a+bn\in f(\mathbb Q)\}\le C_d N^{1/d}.
$$

The exponent is sharp by $f(x)=x^d$. Both the coefficients and the denominators of the input witnesses are unrestricted. The argument also predicts that, if sufficiently many distinct small rational targets of a polynomial admit rational lifts, the polynomial acquires small coefficients after a rational affine change of source.

The geometric step is to differentiate **critical values**, whose number stays bounded as the number of specified lifts grows. A repeated collision at a critical point forces vanishing of one of these differentials. At a degenerate fiber we must account for the collisions that can all happen together. Centering the polynomial prevents the entire critical divisor from concentrating there.

## 1. Simultaneous lifts

Normalize the target by replacing $f$ with $(f-a)/b$. Write

$$
m=d+(d-1)^2(2d^2-d+2).
$$

Suppose there are at least $m$ hits, and choose $m$ distinct targets $t_i$. Translate the source rationally to kill the coefficient of degree $d-1$. There is at least one nonzero translated lift. Rescale rationally so that one such lift, relabeled $X_1$, equals one. Dividing by the new leading coefficient gives

$$
P(X_i)=A t_i+B,\qquad
P(x)=x^d+\sum_{j=2}^{d-1} U_j x^{d-j},\qquad A\ne0,\quad X_1=1. \tag{1}
$$

The normalized polynomial with the same rational image is $(P-B)/A$. We view (1) as an affine family over the open base of ordered distinct target tuples. Its geometric fibers have the following property.

**Geometric claim.** Every positive-dimensional integral subvariety of a fiber of (1) is of general type after smooth projective completion.

We prove the claim over $\mathbb C$. The same result applies over any algebraically closed characteristic-zero field by descent to a finitely generated field and invariance of bigness under field extension. Let $Y$ be a smooth projective model of such a subvariety, with function field $L$. Regard the coordinates of (1) as rational functions on $Y$. Give $X_i,U_j,A,B$ weights $1,j,d,d$, respectively. For each prime divisor $E$ on $Y$ let $v$ be its normalized valuation, and let

$$
h_E=\max_{\text{coordinates }z} \frac{-v(z)}{\mathrm{wt}(z)},
\qquad H=\sum_E h_E E.
$$

Zero coordinates can be omitted. As $X_1=1$, this is an effective rational divisor. It is big. Indeed take a common multiple $l$ of the weights. The sections $z^{l/\mathrm{wt}(z)}$ of $lH$ include one and give a generically finite rational map, since the original coordinates generate $L$ and satisfy power equations over the field of their displayed powers.

We use the order on rational divisors $D\preceq F$ meaning $F-D$ is rationally linearly equivalent to an effective divisor. Set

$$
D_A=\operatorname{div}(A)+dH\sim_{\mathbb Q}dH.
$$

Remove indices $i$ for which $t_i$ equals a constant critical value $(P(c)-B)/A$ with $P'(c)=0$ in $\overline L$. At most $d-1$ indices are lost. For the remaining $s\ge m-d+1$ indices the effective divisors

$$
W_i=\operatorname{div}(P'(X_i))+(d-1)H\sim_{\mathbb Q}(d-1)H
$$

are defined since $P'(X_i)\ne0$. All $W_i$ and $D_A$ are effective by the weights.

## 2. A tensor from the moving critical values

Use one copy of each **distinct critical point** $c$ of $P$, and put $\beta_c=(P(c)-B)/A$. Define

$$
T=\prod_{c:\,\beta_c\ {\rm nonconstant}} d\beta_c
\quad\text{in}\quad
\operatorname{Sym}^{q}\Omega^1_{L/\mathbb C},
$$

where $q$ is the number of factors. Repeated values at different critical points are allowed. The symmetric product is Galois invariant and descends because the splitting extension is separable. It is nonzero since every factor is nonzero and the symmetric algebra is a domain. For $q=0$ use the constant tensor one.

Let $\Delta$ be the discriminant of the monic squarefree part of $P'$, with $\Delta=1$ if there is just one distinct root. Every critical point has $v(c)\ge-h_E$ in any prolongation of $v$ normalized on $L$, by scaling to a monic polynomial with integral coefficients. Hence

$$
D_\Delta=\operatorname{div}(\Delta)+(d-1)(d-2)H\ge0.
$$

Let $D_{\rm bad}$ be the reduced union of the supports of $H,D_A,D_\Delta$. Since positive $h_E$ are at least $1/d$, and away from $H$ the other two divisors are integral,

$$
D_{\rm bad}\le dH+D_A+D_\Delta
 \ \preceq\ (2d^2-2d+2)H. \tag{2}
$$

Write $\operatorname{div}(T)$ for the divisor of minimum valuations of the coefficients in local regular frames of the symmetric cotangent bundle. We will prove

$$
\operatorname{div}(T)\ \ge\
\sum_i W_i-\frac{s(d-2)}{d-1}D_A
             -qD_A-qD_{\rm bad}. \tag{3}
$$

The sum here and below is over the retained indices.

### Differential orders over a finite extension

For clarity, at a divisor with uniformizer $u$ on $Y$, choose lifts of a separating transcendence basis of its residue field, so their differentials together with $du$ form a cotangent frame at the generic point. For an algebraic function $z$ in a finite extension with prolonged valuation still normalized by $v(u)=1$, coefficients of $dz$ in this **base** frame have valuation at least $v(z)-1$. Indeed the normalization upstairs is smooth at the generic point of its prime divisor. With local uniformizer $w$ there, write $u=w^e$ times a unit. The same residue parameters give a frame together with $dw$ by separability. Writing $z=w^n$ times a unit gives orders at least $(n-1)/e$ for the normal coefficient and $n/e$ for the others. Rewriting $dw$ using $du$ loses at most $(e-1)/e$. For an unramified extension and integral $z$ all coefficients are integral. We apply this also to $z=\beta_c-t_i$, whose differential is $d\beta_c$.

### Local collision estimate

Fix $E$, put $h=h_E$, and choose an element of valuation $h$ after a possible finite extension. Multiply the coordinates by its powers according to their weights to get integral coordinates with at least one unit. Denote the scaled polynomial, lifts and critical points by $\widehat P,\widehat X_i,\widehat c$. The values $\beta_c$ are unchanged. Put

$$
\alpha=v(A)+dh,\qquad w_i=v(P'(X_i))+(d-1)h.
$$

These are the orders of the normalized $A$ and $\widehat P'(\widehat X_i)$. Each $v(\beta_c)\ge-\alpha$, so every differential factor has order at least $-\alpha-1$.

If $w_i>0$, choose a critical point nearest to $\widehat X_i$ in the valuation sense, writing
$\rho_i=\max_c v(\widehat X_i-\widehat c)>0$.
Then

$$
v(\beta_c-t_i)\ge w_i+\rho_i-\alpha \tag{4}
$$

for the chosen $c$. Indeed the coefficients of
$\widehat P'(\widehat X_i+z(\widehat c-\widehat X_i))$
as a polynomial in $z$ all have valuation at least $w_i$, by multiplying the linear factors with multiplicities. Integration from zero to one and multiplication by $\widehat c-\widehat X_i$ give the bound, since nonzero rational constants have valuation zero.

When $\alpha>0$, at most $d-2$ critical points counted with multiplicity can reduce to the same point as $\widehat X_i$. Otherwise all $d-1$ do, so the centered derivative forces that common reduction to be zero. The reduced polynomial is then $x^d$, since its constant term is zero. Equation (1) forces the reduced $B$ and all reduced lifts to vanish, contradicting the presence of a unit coordinate. Thus for $d>2$, $\rho_i\ge w_i/(d-2)$ whenever $\alpha>0$ and $w_i>0$. For $d=2$, $\alpha>0$ rules out $w_i>0$ outright.

For each $i$ with $w_i>(d-2)\alpha/(d-1)$, (4) gives positive contact with $t_i$. The chosen critical point has nonconstant value by the removal of indices above. The chosen points are distinct across these indices because the $t_i$ are distinct constants. Each charged differential has order at least $w_i+\rho_i-\alpha-1$, gaining at least $w_i$ over its baseline $-\alpha-1$. At a bad divisor this proves (3), since every uncharged index contributes at most $(d-2)\alpha/(d-1)$ to the sum of the $w_i$.

Outside $D_{\rm bad}$ we have $h=\alpha=0$, and the squarefree critical polynomial is integral with unit discriminant. Its splitting extension is unramified there, so all differential factors have order at least zero. For $w_i>0$ we now have $\rho_i\ge1$, and the corresponding factor has order at least $w_i$ by (4). This proves (3) at good divisors as well. In taking the symmetric product we use only that its order is at least the sum of the lower bounds for the individual factors.


## 3. Bigness and heights

By (2) and (3),

$$
\left(\frac{s}{d-1}-q(2d^2-d+2)\right)H
 \ \preceq\ \operatorname{div}(T).
$$

The gain $1/(d-1)$ per retained index is $(d-1)-d(d-2)/(d-1)$. The coefficient displayed is strictly positive by the choice of $m$ and $q\le d-1$. Hence $\operatorname{div}(T)$ is big. This rules out $q=0$, since the divisor of one cannot be big on a positive-dimensional variety.

The tensor defines an injection
$\mathcal O_Y(\operatorname{div}(T))\hookrightarrow \operatorname{Sym}^q\Omega_Y^1$,
by sending a local rational multiplier to its product with $T$. Regularity in codimension one suffices since $Y$ is smooth. In characteristic zero the symmetric bundle embeds in the tensor power by symmetrization. The empty-boundary case of [Campana–Păun's criterion, stated and proved as Theorem 1 by Schnell](https://epiga.episciences.org/3871/pdf) now implies that $K_Y$ is big. This proves the geometric claim.

Apply the open-locus height lemma of [Section 2 of the Hilbert note](UNIFORM_HILBERT.md) to (1). At rational solutions the logarithmic heights of all normalized coordinates are $O_d(1+\sum_i h(t_i))$. In particular, if the targets are in $\{0,\ldots,N-1\}$, the normalized polynomial has coefficients of naive height at most $(2N)^{O_d(1)}$. If fewer than $m$ targets are hit, the proposed counting theorem already holds.

## 4. A congruence bound without an exponent loss

As in the cubic argument in the Hilbert note, write the normalized polynomial as $P_0(x)/q_0$ with integral coefficients and positive denominator, all polynomially bounded in $2N$ for fixed $d$. Every rational lift of an integer has denominator dividing the absolute leading coefficient $L_0$ of $P_0$. Substitute $x=z/L_0$ and remove common content between numerator and denominator. It suffices to bound the number of integers $z$ with

$$
|R(z)|\le MN,\qquad R(z)\equiv0\pmod M,\qquad M\le(2N)^{O_d(1)},
$$

where $R$ is an integral polynomial of degree $d$ whose coefficients jointly with $M$ have greatest common divisor one. The real inequality confines $z$ to at most $d$ intervals of length $2(MN)^{1/d}$ by factoring over $\mathbb C$.

For $p^k\parallel M$, factor over $\overline{\mathbb Q}_p$, normalizing $v(p)=1$. By multiplicativity of the Gauss norm and the joint primitivity condition, for $z\in\mathbb Z_p$,

$$
v(R(z))=\sum_{\xi:\,v(\xi)\ge0}v(z-\xi),
$$

summing the integral roots with multiplicity. Indeed roots outside the unit ball contribute fixed factors which cancel the leading coefficient. We cover the solutions by at most $d$ residue classes with total normalized measure at most $C_{d,p}p^{-k/d}$, where $C_{d,p}=1$ for every sufficiently large prime depending only on $d$.

If there is a residue class $r\bmod p$ for which **all** $d$ roots satisfy $v(\xi-r)\ge1$, only this class can contribute. Substitute $z=r+pz'$ and $\xi'=(\xi-r)/p$, reducing the required valuation by $d$ at measure cost $1/p$. Repeat until the required valuation is nonpositive, or such a common class no longer exists. When the remaining requirement is nonpositive we have one class of measure at most $p^{-k/d}$.

At the other stopping point write $k'>0$ for the remaining requirement. The integral roots may have fractional valuations. It need not be true that at most $d-1$ roots have *positive* distance valuation from a fixed integer. We therefore separate two cases.

* If the roots meeting a given residue $r$ in the sense $v(\xi-r)>0$ number at most $d-1$ with multiplicities, a hit in that class must have $v(z-\xi)\ge k'/(d-1)$ for some root. Over all such residues at most $d$ balls result. Each meets $\mathbb Z_p$ in at most one class of measure at most $p^{-\lceil k'/(d-1)\rceil}$.
* If all $d$ roots satisfy $v(\xi-r)>0$ for one $r$, no other residue can contribute. Some root satisfies $v(\xi-r)<1$ by the stopping condition. If $k'\le d$, the whole class of measure $1/p$ suffices. If $k'>d$, that root contributes less than one for every $z$ in the class. Some other root must have $v(z-\xi)>(k'-1)/(d-1)$. At most $d$ balls suffice, each of measure at most $p^{-(k'-1)/(d-1)}$ on $\mathbb Z_p$.

In the last subcase $(k'-1)/(d-1)-k'/d\ge1/(d(d-1))$, since $k'\ge d+1$. The first case has at least as large a saving over $k'/d$. Restoring the common descent factors proves the measure assertion with $C_{d,p}=\max(1,d p^{-1/(d(d-1))})$.

The Chinese remainder theorem yields at most $d^{\omega(M)}$ progressions of total density at most $M^{-1/d}\prod_p C_{d,p}\ll_d M^{-1/d}$. Counting their intersections with the real intervals gives

$$
O_d\big(N^{1/d}+d^{\omega(M)}\big)=O_d(N^{1/d}).
$$

The last step uses $d^{\omega(M)}\ll_{d,\delta} M^\delta$ for every $\delta>0$ with $\delta$ chosen small enough in terms of the polynomial bound on $M$. The case $M=1$ uses the unrestricted integer lattice. This finishes the proposed deduction.

## Limitations and checks for reuse

This argument concerns polynomial maps with rational witnesses and a single pole. It does not give the degree exponent for arbitrary covers. Its application of the height lemma is over $\mathbb Q$, so the polynomial-image estimate here does not assert uniformity over varying number fields. The geometry allows any **fixed** number field in the corresponding height argument with suitable field dependence. The main review points are (4) at divisors where the critical points coalesce, descent of the differential orders, and the fractional-valued roots in the local covering estimate.
