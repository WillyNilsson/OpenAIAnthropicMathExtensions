# A two-window converse for completed Euler products

**Research note, 15 December 2026.** ChatGPT derived the argument under Willy Nilsson's direction. Written proof candidate, pending independent review. The criterion does not establish a new case of the generalized Riemann hypothesis. Its purpose is to isolate what a proof from local factors would have to show.

The two December releases give different information on Artin functions. The OpenAI result places strip zeros and poles on one line. The Alpöge, anonymous collaborator and Claude result rules out the poles for nontrivial irreducible representations. This suggests separating **location**, **integer multiplicity** and **sign** before assuming a global function exists.

Here is a converse in that direction. One fixed smooth window and its convolution square suffice. Applied to Euler products, every pointwise inequality uses finitely many prime powers and the given completion data. The full criterion requires infinitely many inequalities. There is also a single averaged limit criterion. Its two terms recover the negative divisor and a measure of failure of integer multiplicity, respectively.

## Input and tests

Center at $s=1/2+z$. Let $F(z)$ be holomorphic and nonvanishing for $\Re z>a$, with $a>0$. Assume only
$$
 K(z)=F'(z)/F(z),\qquad |K(z)|\le C_b\log(2+|z|)\quad(\Re z\ge b>a).
$$
In particular a usual completed Euler product, with any prescribed pole-clearing polynomial, satisfies this sufficiently far to the right if its logarithmic derivative converges absolutely there. No global continuation or symmetry is part of the input.

For any smooth compactly supported $g$ use $G(w)=\int g(x)e^{wx}\,dx$, and define the distribution
$$
 W(g)=\frac{1}{2\pi}\int_{-\infty}^{\infty}
 [K(w)G(w)+\overline{K(\bar w)}G(-w)]\,du,\qquad w=b+iu.
$$
Vertical rapid decay proves continuity on test functions and independence of $b>a$.
For $K(z)=K_\infty(z)-\sum_{n\ge2} c_n n^{-1/2-z}$ with absolute convergence, the finite-place contribution by Fourier inversion is
$$
 -\sum_{n\ge2}n^{-1/2}\left[c_n g(\log n)+\bar c_n g(-\log n)\right].
$$
The term $K_\infty$ includes conductor, gamma and polynomial factors. For Euler products the only $n$ that occur are prime powers.

Fix one nonnegative $f\in C_c^\infty([-1/2,1/2])$ of integral one. Write $v^*(x)=\overline{v(-x)}$, $h=f*f^*$, and for integer $R\ge1$ and $t\in\mathbb R$ set
$$
 h_{R,t}(x)=R^{-1}h(x/R)e^{-itx},\qquad
 X_R(t)=W(h_{R,t}),\qquad Y_R(t)=W(h_{R,t}*h_{R,t}).
$$
Both numbers are real by conjugation. The prime cutoffs are $e^R$ and $e^{2R}$, respectively. Define
$$
 p(x)=\lfloor x\rfloor+\{x\}^2\ (x\ge0),\qquad
 J_R(t)=[|Y_R(t)|-p(|X_R(t)|)]_+,\qquad x^-=\max(0,-x).
$$

## Entire converse

The following three conditions are equivalent.

1. $F$ extends to an entire function of order at most one with all zeros on $i\mathbb R$ and $F(z)=\epsilon\overline{F(-\bar z)}$ for a constant of modulus one.
2. For every integer $R\ge1$ and rational $t$,
   $$
   X_R(t)\ge0,\qquad |Y_R(t)|\le p(X_R(t)).
   $$
3. Along some sequence $R\to\infty$,
   $$
   R\int_{\mathbb R}\frac{X_R(t)^-+J_R(t)}{1+t^2}\,dt\longrightarrow0.
   $$

If the equivalent conditions hold the last integral vanishes at every scale. The statement includes multiplicities. Repeated zeros are allowed.

## Signed converse

Assume the following bounds along one sequence $R\to\infty$, for each $\delta>0$,
$$
 \sup_R R\int (1+|t|)^{-1-\delta}|X_R(t)|\,dt<\infty. \tag{V}
$$
Then $R\int J_R(t)/(1+t^2)\,dt\to0$ along this sequence if and only if $F$ extends to a quotient of entire functions of order at most one, with the same symmetry and all zeros **and poles** on $i\mathbb R$. Conversely every such quotient fulfilling the input assumptions satisfies (V) at all scales. In this case the poles including multiplicity can be recovered as the vague limit
$$
 \frac{R}{c_1}X_R(t)^-\,dt \ \longrightarrow\
 \sum_{\gamma}\max(0,-\operatorname{ord}_{i\gamma}F)\delta_\gamma,
 \qquad
 c_j=\int_{\mathbb R} B(v)^j\,dv,\quad B(v)=\left|\int f(x)e^{ivx}dx\right|^2.
$$
Integrating against compactly supported continuous functions is the meaning of vague convergence here. A pole can cancel against a zero in a finite-resolution window. This is why the signed criterion uses a limit.

## Proof

### Recovering a measure

Under (V), take a vaguely convergent subsequence of $R X_R(t)\,dt/c_1$ by local boundedness of total variation. Its real signed limit $\mu$ has $\int(1+|t|)^{-1-\delta}d|\mu|(t)<\infty$ for every $\delta>0$ by lower semicontinuity. For any test $g$, Fourier inversion gives
$$
 \frac1{2\pi}\int G(it) R X_R(t)\,dt
   =W(g(\cdot)h(\cdot/R))\longrightarrow h(0) W(g).
$$
Here $c_1=2\pi h(0)$. Rapid decay of $G(it)$ and (V) control the tails, so
$$
 W(g)=\int G(i\gamma)d\mu(\gamma). \tag{1}
$$
The measure is unique by Fourier injectivity on tempered distributions.

For the entire converse, condition 3 alone gives (1) with a positive measure. Indeed take $g=\phi*\phi^*$, so $G(it)\ge0$. Its rapid decay and the bound on $X_R^-$ give $W(g)\ge0$ by the same inversion identity, independently of any upper bound on the positive part. The Bochner–Schwartz theorem now gives (1) with a positive tempered measure. To check growth, fix a smooth compactly supported $\phi$ whose Fourier transform has modulus at least one on $[-1,1]$, obtainable by dilation and multiplication. Modulate by $e^{-itx}$ and test its autocorrelation. On the contour this translates rapidly decaying factors, giving $O_b(\log(2+|t|))$ by the bound on $K$. Thus $\mu([t-1,t+1])\ll \log(2+|t|)$, sufficient for every weighted integral just used.

### The limit of the two measurements

For *any* real signed measure as in (1) with the weighted bounds, write $\mu=\nu+\sum_a m_a\delta_a$, where $\nu$ is atomless. By (1),
$$
 X_R(t)=\int B(R(\gamma-t))\,d\mu(\gamma),\qquad
 Y_R(t)=\int B(R(\gamma-t))^2\,d\mu(\gamma).
$$
Here $B$ is even and rapidly decreasing, $0\le B\le1$ and $B(0)=1$. We claim the following vague limits for the whole sequence:
$$
 \begin{split}
 R X_R^-\,dt &\longrightarrow c_1\mu^-,\\
 R J_R\,dt &\longrightarrow c_2|\nu|+\sum_a D(|m_a|)\delta_a,\\
 D(m)&=\int_{\mathbb R}[mB(v)^2-p(m B(v))]_+\,dv.
 \end{split} \tag{2}
$$
Here $\mu^-$ is the negative part in the Jordan decomposition. The convergence also holds against $(1+t^2)^{-1}$.

First $R X_R\,dt\to c_1\mu$ by the approximate identity. Absolute values converge vaguely to $c_1|\mu|$ by lower semicontinuity of weighted total variation for compact nonnegative continuous tests and the matching upper bound from convolving $|\mu|$. This proves the first assertion. The same proof works with $Y_R,c_2$.

For atomless finite $\nu$, $0\le |Y_R|-J_R\le p(|X_R|)\le X_R^2$. Moreover
$$
 R\int X_R(t)^2\,dt\le
 \iint (B*B)(R(u-v))\,d|\nu|(u)d|\nu|(v)\to0,
$$
by dominated convergence since the diagonal has product measure zero. This proves the second limit for that case. For a single atom, substitute $v=R(t-a)$ directly.

For finitely many atoms plus a finite atomless measure, restrict first to disjoint intervals $|t-a|\le R^{-1/2}$ about the atoms. The other atomic profiles have vanishing scaled integrals there by rapid decay. So do the diffuse profiles by domination with the convolution of $|\nu|$, since the intervals shrink to points of zero diffuse mass. Outside the intervals the atomic profiles have vanishing scaled integrals. These replacements are justified by the Lipschitz bound
$$
 |[|y|-p(|x|)]_+-[|y'|-p(|x'|)]_+|
 \le |y-y'|+2|x-x'|.
$$
For general $\mu$, truncate in space, then keep finitely many atoms on each compact interval. The error is uniformly small in the weighted integrals because for $j=1,2$, $w(t)=(1+|t|)^{-1-\delta}$,
$$
 R\int w(t)B(R(t-u))^j dt
 \le w(u)\int (1+|v|)^{1+\delta} B(v)^j dv.
$$
This bound also proves (V) whenever (1) holds with the stated weights. Finally $0\le D(m)\le c_2 m$, so the truncations converge on the right as well. This proves (2), including the claimed weight by comparison with $\delta=1$.

The decisive fact is $D(m)=0$ exactly for $m\in\mathbb Z_{\ge0}$. If $m$ is nonintegral, the integrand at zero is $\{m\}(1-\{m\})>0$. For any finite or summable family $0\le b_j\le1$,
$$
 \sum_j b_j^2\le p\left(\sum_j b_j\right).
$$
Indeed moving mass from the smaller of two fractional entries to the larger until one is zero or one increases the square sum. Pass to limits for infinite families. Applying this to $m$ copies of $B(v)$ settles the integer case. This inequality is also the Yamada variance bound for the count after independent Bernoulli thinning.

Consequently vanishing of the averaged $J_R$ forces $\mu$ to be a locally finite signed sum of point masses of integer weights. In the positive case the same packing inequality gives the pointwise condition 2. Condition 2 implies 3 by continuity in $t$.

### Recovering $F$ and its symmetry

Suppose now that (1) holds with these integer weights. Form
$$
 P(z)=z^{m_0}\prod_{\gamma\ne0}
 \left[\left(1-\frac{z}{i\gamma}\right)\exp(z/(i\gamma))\right]^{m_\gamma}.
$$
Take $m_0=0$ when there is no atom at zero. Positive and negative weights give separate genus-one products of order at most one, since $\sum_{\gamma\ne0}|m_\gamma||\gamma|^{-1-\delta}<\infty$ for every $\delta>0$. Equivalently bound each log modulus above by $C_\delta|z/\gamma|^{1+\delta}$ for $0<\delta<1$. Put $H=P'/P$. The distribution formed from $H$ is exactly the right side of (1). For a term $1/(w-i\gamma)$ the two integrals become the right upward and left downward sides of a contour enclosing $i\gamma$. The regularizing constants $1/(i\gamma)$ are imaginary and cancel. Interchanging the sum and integrals is valid on $\Re w=b>0$, since for $\gamma\ne0$
$$
 \left|\frac{1}{w-i\gamma}+\frac1{i\gamma}\right|
 \le \frac{|w|(1+|w|/b)}{|\gamma|^2}.
$$
Thus $A=K-H$ has zero distribution, is holomorphic on the original half-plane and is $O_b((1+|w|)^2)$ for $\Re w\ge b$.

To identify its kernel, test against $g(x)=\mathbf1_{x>0}x^5e^{-zx}$, $\Re z>b$. This is legitimate by approximation in the norms $\sum_{j=0}^4\|(e^{\pm bx}g)^{(j)}\|_1$ by cutoff and mollification. These norms control the vertical integrands via four integrations by parts. The transforms at $\pm w$ are $5!/(z\mp w)^6$. Closing both rightwards gives $-A^{(5)}(z)=0$ by clockwise residues. Thus $A$ is polynomial. Along the positive real axis $H(x)=o(x)$, since after division by $x$ each regularized nonzero term is bounded by $|m_\gamma|/|\gamma|^2$ and tends to zero. Also $K(x)=o(x)$. Hence $A$ is constant. Its distribution is $2\Re A$ times evaluation at zero, so $A=i\eta$ for real $\eta$.

It follows that $F(z)=C e^{i\eta z}P(z)$ on the initial half-plane, giving the required continuation and symmetry since $\overline{P(-\bar z)}=(-1)^{m_0}P(z)$. In the positive case this extension is entire.

Conversely, given such an extension, Hadamard factorization of numerator and denominator, followed by cancellation, gives $F=C e^{Az}P$. The stated symmetry forces $\Re A=0$. The contour calculation gives (1), and (2) and the packing inequality finish both converses.

## How fast the negative part detects an off-line divisor

A stronger conclusion is possible when a meromorphic continuation is available. Require the fixed bump $f$ to be positive on $(-1/2,1/2)$, so $h>0$ on $(-1,1)$. Use $w(t)=(1+t^2)^{-3}$. If $F$ is a quotient of entire functions of order at most one satisfying the original right half-plane hypotheses, then
$$
 \boxed{
 \limsup_{R\to\infty}\frac1R\log\left(1+R\int w(t)X_R(t)^-\,dt\right)
 =
 \sup\bigl(\{0\}\cup\{\Re z:\operatorname{ord}_z F\ne0\}\bigr).
 } \tag{3}
$$
The limsup uses integer $R$. No symmetry, zero spacing, attainment of the supremum or simplicity is required. With the functional equation the right side is the largest absolute displacement, interpreted as a supremum. If it vanishes and the functional equation holds, (2) detects the remaining poles on the line. Thus the same measurement detects horizontal displacement by its growth rate and distinguishes poles by its limiting mass on the line.

**Upper bound.** Write $\theta$ for the right side. For $b>\theta$, Hadamard factorization of numerator and denominator and cancellation give $K(w)=O_b((1+|w|)^2)$ on $\Re w\ge b$. In fact each regularized nonzero divisor term satisfies
$$
 \left|\frac{1}{w-\rho}+\frac1\rho\right|
 \le |w|\left(1+\frac{|w|}{b-\theta}\right)|\rho|^{-2},
$$
and the divisor is summable with this weight away from zero. The contour in $W$ can be shifted to $b$. The two transforms of $h_{R,t}$ there are bounded by $C_b e^{bR}(1+|u\mp t|)^{-4}$, respectively, by four integrations by parts in $x$ on the amplitudes $R^{-1}h(x/R)e^{\pm bx}$. Thus $|X_R(t)|\ll_b e^{bR}(1+|t|)^2$. Let $b\downarrow\theta$.

**Lower bound.** Write $\lambda$ for the left side. First the same rate bounds the weighted absolute value. Indeed put $l(x)=e^x\mathbf1_{[0,1]}(x)$, $v=l^{*3}*(l^{*3})^*$, with $l^{*3}$ denoting the third convolution power. Then
$$
 q(t)=\int v(x)e^{itx}dx
     =\left|\frac{e^{1+it}-1}{1+it}\right|^6\asymp w(t).
$$
Since $v$ has compact support and is $C^4$ by Fourier inversion,
$$
 \frac R{2\pi}\int q(t)X_R(t)dt=W(v(\cdot)h(\cdot/R))=O(1).
$$
Indeed $W$ on fixed compact supports is bounded in the $C^2$ norm by its original logarithmic growth hypothesis. Fourier inversion here converges with two derivatives. As $|X|=X+2X^-$, we have $R\int w|X_R|\ll_\epsilon e^{(\lambda+\epsilon)R}$ for each $\epsilon>0$.

For a smooth function $\psi$ supported in $[-1,1]$, take $T$ large, $R=\lceil(1+\epsilon)T\rceil$, and set $g(x)=\psi(x-T)/h(x/R)$ on its support and zero elsewhere. The denominator is bounded away from zero there for fixed $\epsilon$. Six integrations by parts give $|G(it)|\ll_\epsilon\|\psi\|_{C^6} w(t)$. Inversion now yields
$$
 |W(\psi(\cdot-T))|
 =\left|\frac R{2\pi}\int G(it) X_R(t)\,dt\right|
 \ll_{\sigma} \|\psi\|_{C^6}e^{\sigma T}
 \qquad(\sigma>\lambda),
$$
choosing $\epsilon$ sufficiently small.

It follows that $K$ has no poles on $\Re z>\lambda$. To see this, pair $W$ with $\mathbf1_{x>0}x^7e^{-zx}$, using a smooth partition of unity by translates supported within distance one of the nonnegative integers on $x\ge0$. The resulting series is locally uniformly convergent and holomorphic for $\Re z>\lambda$ by the last bound, since the localized $C^6$ norms on compact $z$-sets are $O((1+T)^7e^{-T\Re z})$. The origin term is legitimate by $C^2$ continuity. For $\Re z>b>a$ this pairing equals $-K^{(7)}(z)$ by the same right-closing contour computation as above, now with transforms $7!/(z\mp w)^8$. The equality initially follows by cutoff in the exponentially weighted derivative norms. By meromorphic uniqueness $K^{(7)}$ has no poles to the right of $\lambda$, so neither does $K$. Every uncancelled zero or pole of $F$ gives a pole of $K$, proving (3).

The lower-bound proof needs no prior continuation up to the last step. For raw right half-plane data it gives a holomorphic continuation of $K^{(7)}$, hence of $K$ by integrating on the simply connected half-plane and matching the initial jet. Consequently $F$ extends holomorphically and without zeros throughout $\Re z>\lambda$. Conversely, the upper-bound proof needs only quadratic growth of $K$ in each closed half-plane to the right of the proposed threshold.

## Tests that separate the obstructions

* **Positive continuum from genuine unit local parameters.** Put $F(z)=Q^{s/2}\Gamma_{\mathbb R}(s)^3\zeta(3s)$, $s=1/2+z$, with $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. Each Euler polynomial $1-T^3$ has three unit roots. The logarithmic derivative is regular up to $\Re z=0$. Shifting both integrals to that line gives spectral density $\Re K(it)/\pi$. This is strictly positive for sufficiently large $Q$, since $\zeta'/\zeta$ is bounded at real part $3/2$ and the real gamma logarithmic derivative is bounded below and increases asymptotically like a positive multiple of $\log |t|$. Every $X_R$ is positive. Yet $F$ has a pole at $s=1/3$, and the entire positive continuous density survives in the second limit of (2). This example concerns raw Euler data before a functional equation is assumed.
* **Fractional atom.** On the right half-plane let $F(z)=(z-i\gamma)^{3/2}$ using a fixed branch. The first test passes and the second fails, since its limiting weight is $D(3/2)>0$.
* **Integer pole.** For $F(z)=1/(z-i\gamma)$ the second defect vanishes identically. The negative part records one pole at $\gamma$.
* **Coincident zeros.** For $F(z)=(z-i\gamma)^m$ with integer $m>0$, both defects vanish even for repeated zeros.

## Scope and sources

For an irreducible nontrivial Artin representation, use the standard completed function. For a trivial summand clear its completed poles at $0,1$ with $s(s-1)$ per copy. Standard Brauer induction gives the quotient of order-at-most-one functions and functional equation. The location conclusion of [OpenAI, family 384, Corollary on divisors and the section on cyclic restriction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex), together with the standard boundary and trivial-factor cancellations, gives the signed criterion. The [Alpöge, anonymous collaborator and Claude holomorphy statement](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/Statements/ArtinHolomorphy.lean) and [proof entry](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/Statements/ArtinHolomorphyProved.lean) remove the negative part. These are applications taking the source results as inputs. Neither is used in the converse proof.

Weil positivity already relates the explicit formula to zero location. [Booker's distributional formulation](https://arxiv.org/abs/1308.3067) includes spectral data among its axioms. The integer variance inequality is classical, see [Kuna, Lebowitz and Speer, equation (2.7)](https://cmsr.rutgers.edu/images/people/lebowitz_joel/publications-archived/jll_pub_529.pdf#page=5), citing Yamada. For a related growth law, [SRFP311T1, Theorem 8.1](https://srfp311t1.com/certificate_hierarchy), discussing a Gaussian criterion of Gatesberg, recovers the rightmost zeta zero abscissa from the absolute growth of a Gaussian sum. Equation (3) instead measures one signed part after compactly supported testing and includes uncancelled poles. The proposed contribution to check against prior work is the two-window recovery of the signed integer divisor from the right half-plane alone and the exact defect limits (2). No priority claim is made.

A decisive next step would be to control the two defects directly for a genuinely infinite-image family. In already continued families with the functional equation, the nonnegative part can be as hard as the original zero-location problem. The converse does not bypass this obstacle.

## A finite grid per scale

For Euler data, the averages in the entire converse and (3) can be replaced by a deterministic finite sum. Fix $b>a$, put $L_R=(R+4)^2,\ \Delta_R=2\pi/L_R,\ w(t)=(1+t^2)^{-3}$, and write
$$
 S_R(U)=R\Delta_R\sum_{\substack{t\in\Delta_R\mathbb Z\\ |t|\le e^{bR}}}w(t)U(t).
$$
Then condition 1 of the entire converse is equivalent to $S_R(X_R^-+J_R)\to0$ along some sequence. Equivalently, both pointwise inequalities need only hold everywhere on these grids at an unbounded sequence of scales. Equation (3) remains true with $S_R(X_R^-)$ in place of its integral. The grid has $O_b(R^2 e^{bR})$ points. These statements concern exact real values, with no numerical precision guarantee.

To prove this, the initial contour gives $|X_R(t)|+|Y_R(t)|\ll_b e^{2bR}\log(2+|t|)$ using the smooth amplitudes on supports of radii $R,2R$. Thus the weighted grid tails beyond $e^{bR}$, including the factor $R$, are $O_b(R^2 e^{-3bR})$. For any fixed compactly supported smooth $g$, Fourier series on a period of length $L_R$ give the identity
$$
 W(g(\cdot)h(\cdot/R))
   =\frac{R\Delta_R}{2\pi}
     \sum_{t\in\Delta_R\mathbb Z}G(it)X_R(t)
$$
for large $R$. No other translate of $g$ meets $[-R,R]$. This remains true for the compact $v$ used in (3), since the series converges with two derivatives, and for the translated test in the proof of (3) whose support lies inside $[-R,R]$. Consequently vanishing of the negative grid sum gives (1) with a positive measure exactly as before. In the proof of (3), the grid sum with $q(t)\asymp w(t)$ again bounds the absolute values by the negative part plus $O(1)$. The translated-test argument is unchanged, and the contour upper bound is summable on the grid.

After (1) has been obtained, the discrete integral of $J_R$ differs from its $w$-weighted continuous counterpart, both scaled by $R$, by $O(R\Delta_R)+o(1)$. Indeed convolution with $B(R\cdot)$ and its square gives
$$
 \int w(t)(|X_R'|+|Y_R'|)\,dt=O(1),\qquad
 \int w(t)(|X_R|+|Y_R|)\,dt=O(R^{-1})
$$
by the weighted estimate in (2), also applied to the absolute derivatives of the kernels. The Lipschitz bound and $|w'|\ll w$ therefore give bounded total variation of $w J_R$. The rectangular-rule error is at most $\Delta_R$ times that variation before scaling, and the omitted tails tend to zero. Since $R\Delta_R\to0$, (2) forces integer multiplicities. The converse follows from the pointwise condition at every real $t$.
