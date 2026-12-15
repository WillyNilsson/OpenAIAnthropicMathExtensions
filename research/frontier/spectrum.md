# Distinguishing Artin characters from distorted lists of high zeros

Candidate argument, 15 December 2026. ChatGPT performed the mathematics under Willy Nilsson's direction. The two analytic inputs are explicit below. There is no claim of formal verification, independent human review or priority.

## What survives a change of height?

Consider two finite-image complex representations of the absolute Galois group of $\mathbb Q$, with characters $\chi,\psi$. Use the ordinary character inner product on any common finite quotient, and write $\|\cdot\|$ for its norm. Let $d_\chi,q_\chi$ denote degree and Artin conductor. Write $Z_\chi$ for the multiset of nontrivial zero ordinates of the corresponding Artin function, with multiplicity.

We take as inputs the critical-line assertion for Artin divisors in [OpenAI, Corollary 1.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L113-L122) and the [Artin holomorphy assertion of Alpöge, anonymous collaborator and Claude](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/Statements/ArtinHolomorphy.lean#L34-L58), also for constituents of the tensor products below. Standard Artin formalism supplies the functional equation and the nonvanishing at the strip boundaries after removing the trivial poles. **For permutation characters, the extended Riemann hypothesis for Dedekind zeta functions alone suffices.** The relevant tensor products are themselves permutation representations.

Fix $0<a\le1\le b$, $A\ge 2$ and $0<\kappa\le1$. Put $I=[T,2T]$, $L=\log T$. Allow any absolutely continuous map $f:I\to[T^{1/2},T^A]$ with
$$
 a\le f'\le b\quad\text{a.e.},\qquad \operatorname{Var}_I(f')\le T^{1-\kappa},
$$
where the derivative has a representative of the indicated total variation. The map can depend on both lists. Compare
$$
 Z_\chi\cap I,\qquad f^{-1}(Z_\psi\cap f(I)).
$$
Match entries by any partial bijection. Each unmatched entry of either list costs one. A matched pair $x,y$ costs $\min(1,L|x-y|)$. Denote the minimum total cost by $M$.

**Theorem.** There are $c,\eta>0$ depending only on the fixed parameters such that uniformly for
$d_\chi+d_\psi+\log(q_\chi q_\psi)\le T^\eta$,
$$
 \frac{M}{TL}\ \ge\
 c\left(\|\chi-\psi\|+
 \max(\|\chi\|,\|\psi\|)\frac1T\int_I\min(1,L|f(t)-t|)\,dt\right)-o(1).
 \tag{1}
$$

In particular, two different irreducibles cost at least a constant times $T\log T$, uniformly even when their degrees vary within this range. This gives a fixed positive fraction of the entries when the degrees are bounded and $\log(q_\chi q_\psi)=O(\log T)$. Outside that range we assert the absolute bound. For a nonzero character compared with itself, cost $o(TL)$ forces $f(t)-t=o(1/L)$ in measure with respect to $dt/T$.

For number fields $K,F$ use their permutation characters on embeddings, whose conductors are the absolute discriminants. The squared norm of the difference is
$$
 r(K,K)+r(F,F)-2r(K,F),
$$
where $r(K,F)$ counts field factors of $K\otimes_{\mathbb Q} F$. Indeed field factors correspond to orbits on pairs of embeddings. For Galois fields $r(K,F)=[K\cap F:\mathbb Q]$. Unequal characters have distance at least one, and equality of characters is equivalent to equality of Dedekind zeta functions by Artin formalism and Chebotarev. Thus windows at heights polynomial in degrees and log discriminants distinguish arithmetically inequivalent fields even with these distortions. This is an existence bound for sufficiently large $T$, with a large exponent. It cannot distinguish arithmetically equivalent fields.

[Bombieri and Perelli](https://doi.org/10.4064/aa-83-3-271-281) studied positive proportions of distinct zeros given hypotheses on pairs of $L$-functions. The issues here are partial matching at a nonzero tolerance, height changes chosen after observing the lists, and control uniform in the arithmetic data. We use a one-sided version of the explicit-formula windows from the repository's spectral converse.

## Explicit-formula estimates

Set
$$
 h=\kappa/8,\quad U=h/20,\quad B=aU,\quad \ell=B/(2b),\qquad
 \eta=\ell/1000.
$$
The choices leave slack. Constants may depend on the fixed parameters and test functions. Write $\tau$ for a character in use and $m_\tau=\langle\tau,1\rangle$. For a compactly supported smooth $g$ on the positive half-line put $G(z)=\int g(x)e^{zx}\,dx$. The centered [Weil explicit formula](https://denisevellachemla.eu/transc-Weil-1952.pdf) in this convention reads
$$
 \sum_{\gamma\in Z_\tau}G(i\gamma)
 = m_\tau\big(G(1/2)+G(-1/2)\big)
 -\sum_{n\ge2}\frac{\Lambda(n)c_\tau(n)}{\sqrt n}g(\log n)
 -\sum_{j=1}^{d_\tau}\int_0^\infty
 \frac{e^{-(1/2+\mu_j)x}}{1-e^{-2x}}g(x)\,dx .
 \tag{2}
$$
Here $\mu_j\in\{0,1\}$, $\Lambda$ is the von Mangoldt function and $c_\tau(p^j)$ is the trace of the $j$th Frobenius power on inertia invariants. It is bounded by $d_\tau$. The gamma term follows by inserting the integral for the logarithmic derivative of $\Gamma_{\mathbb R}(s+\mu_j)$, with $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. Constant terms vanish since $g(0)=0$. This also fixes the Fourier convention for complex characters.

We use the uniform local bound
$$
 \#(Z_\tau\cap[y-1,y+1])\ll \log q_\tau+d_\tau\log(3+|y|).
 \tag{3}
$$
For example apply the two-sided formula to a fixed smooth autocorrelation times $e^{-iyx}$, choosing the underlying bump sufficiently narrow that its squared Fourier modulus is bounded below on $[-1,1]$. Positivity bounds the count. The prime sum has bounded support and is $O(d_\tau)$, the poles cost $O(d_\tau)$ and the gamma integral has the stated bound by the vertical-line digamma estimate and Schwartz decay. For $\tau=\chi\overline\psi,\chi\overline\chi,\psi\overline\psi$, both degree and log conductor are $O(T^{2\eta})$. The conductor bound follows from
$$
 \log q_{\chi\overline\psi}\le d_\chi\log q_\psi+d_\psi\log q_\chi.
$$
For each ramification subgroup the tensor product of its fixed spaces is contained in the fixed space of the tensor product. Apply the resulting codimension inequality in the Artin conductor formula.

Let $F$ range over a bounded smooth family supported in $[\ell,U]$. For $|v|\le 3T^A$, (2) gives
$$
 \sum_{p\ \mathrm{unram.}}
 \frac{(\log p)^2}{pL^2}\tau(\operatorname{Frob}_p)
 F(\log p/L)e^{-iv\log p}
 =
 m_\tau \int u F(u)e^{-ivLu}\,du +O(T^{-\ell/4}).
 \tag{4}
$$
Exclude all primes ramified in either original representation. To see the estimate insert $g(x)=xL^{-2} e^{-x/2-ivx}F(x/L)$. The positive pole gives the integral. The transform on the line is $\ll_N T^{-\ell/2}(1+|\gamma-v|)^{-N}$ by integration by parts. Equation (3) bounds the total zero contribution by $O(T^{2\eta-\ell/2}L)$. The other pole and the gamma term are smaller. Powers with exponent at least two contribute $O(T^{2\eta-\ell/2} L^2)$ by dyadic counting, and $O(T^\eta)$ excluded primes contribute $O(T^{3\eta-\ell})$. This proves (4). In particular (4) holds by subtraction for $\tau=|\chi-\psi|^2$.

## Local calculation

First work on $J=[t_0,t_0+H]\subset I$ with $T^h\le H\le 2T^h$. Let $f_0(t)=y_0+s(t-t_0)$ have $a\le s\le b$ and values between $T^{1/2}/2$ and $2T^A$ there. Extend it affinely to the line. Use a smooth probability weight $w(r)$ supported in $(1/4,3/4)$, positive on an interval, with $r=(t-t_0)/H$. Write $\mathbb E$ for integration against $w(r)\,dr$. Choose a real, nonnegative, nonzero $P\in C_c^\infty((B/2,B))$, and let $\phi(z)=\int P(u)e^{izu}\,du$. For any such affine map $g_0$ with slope $s_0$, define
$$
 S_{\tau,g_0}(t)=\sum_{\gamma\in Z_\tau}
 \phi\left(L\left(g_0^{-1}(\gamma)-t\right)\right),\qquad
 P_{s_0}(u)=s_0P(s_0u).
$$
Apply (2) to $g(x)=L^{-1}P_{s_0}(x/L)e^{-ig_0(t)x}$. The pole terms decay faster than any power of $T$ by integration by parts and the height lower bound. The gamma integral does too. Therefore
$$
 S_{\tau,g_0}(t)=
 -\sum_{T^\ell\le n\le T^U}
 \frac{\Lambda(n)c_\tau(n)}{L\sqrt n}
 P_{s_0}(\log n/L)e^{-ig_0(t)\log n}+O_N(T^{-N}).
 \tag{5}
$$
Only $\chi,\psi$ and their difference are required here. We use the difference by linearity.

For a polynomial of this form with coefficients $b_n$, its second moment is $\sum |b_n|^2+O_N(T^{-N})$ and its fourth is bounded by
$$
 2\left(\sum|b_n|^2\right)^2+
 \sum_p\left(\sum_j |b_{p^j}|\right)^4+O_N(T^{-N}).
 \tag{6}
$$
Indeed, distinct products of two integers up to $T^U$ have log separation $\gg T^{-2U}$. Smooth averaging removes them since $H\ge T^h$. Equal products of two prime powers on either side give the permutations or a common base prime. The second sum in (6) is $o(1)$ uniformly, since the maximum squared inner sum is $O(L^2T^{2\eta-\ell})$ and the sum of their squares is $O(L^2T^{2\eta})$ by Cauchy and the harmonic series. These estimates also apply to any bounded smooth family in place of $P_s$. Terms with exponent at least two or ramified primes have squared coefficient sum $O(T^{2\eta-\ell/2}L^2+T^{3\eta-\ell})$ and may be dropped in second moments, including mixed moments by Cauchy. By (4) the remaining squared sum for a weight $Q$ is
$$
 \|\tau\|^2\int u|Q(u)|^2\,du+o(1).
 \tag{7}
$$

### Removing different primes under arbitrary dilations

For the mixed second moment of $S_{\chi,\mathrm{id}}$ and $S_{\psi,f_0}$, smooth averaging removes all pairs except possibly
$$
 |\log p-s\log q|\le T^{-h/2}.
 \tag{8}
$$
The discarded sum is $O_N(T^{-N})$ since $w$ is smooth. We show that all $p\ne q$ satisfying (8) together contribute $o(1)$ in absolute value, uniformly in $s$.

On $q\asymp X$, put $Y=X^s$. Then $p\asymp Y$ and
$|p-q^s|\ll Y T^{-h/2}$, so for each $q$ there is at most one $p$ and conversely. Let $D=\max(X,Y)$ and $E=\min(X,Y)$. The larger coordinate can be treated as the independent one, by interchanging variables and using exponent $1/s$ if necessary. Thus write the integer points as $(x,y)$ with $x\asymp D$, $y\asymp E$, and
$$
 |y-x^\alpha|\le C E T^{-h/2},\qquad
 \alpha\in[\min(a,1/b),1],\qquad D^\alpha=E.
$$
Here dyadic comparability constants are fixed. If there is a pair with $p\ne q$, the mean value theorem gives $1-\alpha\gg 1/(D\log T)$. On this range the absolute curvature of $x^\alpha$, meaning the absolute value of its second derivative, is comparable to $(1-\alpha)E/D^2$. No three points are collinear. Indeed a middle point on the chord of the outer two would have vertical error, allowing also the endpoint errors, at least a constant times $(1-\alpha)E/D^2$ because distinct integer abscissae are separated by one. This exceeds $2CE T^{-h/2}$ for large $T$, as $D\ll T^U$.

Partition the abscissae into intervals of length $c_0(D^2/E)^{1/3}$ with $c_0$ a sufficiently small fixed constant. Any triangle in one such interval has area
$\ll c_0^3 + D E T^{-h/2}<1/2$
by Taylor's formula and the error bound. Three integer points would therefore be collinear. This proves an upper bound $O(1+(DE)^{1/3})$ for the number of pairs. Their weighted contribution on this block is
$$
 \ll T^{2\eta}(DE)^{-1/6}.
$$
Both $D$ and $E$ are $\gg T^\ell$ for nonempty blocks. Summation over $O(L)$ blocks completes the proof.

### Lower bound on the packet difference

Write $Z=S_{\chi,\mathrm{id}}-S_{\psi,f_0}$, $\Delta(t)=L(f_0(t)-t)$,
$D_0=\min(1,\sup_J|\Delta|)$ and $N_0=\max(\|\chi\|,\|\psi\|)$. For the common-prime terms we keep the full diagonal $p=q$, including its rapidly oscillating terms. Apply (4) for each $t$ with $v=f_0(t)-t$ or its negative. Equations (5)–(8) give
$$
 \mathbb E|Z|^2
 =C_P\|\chi-\psi\|^2+
 \langle\chi,\psi\rangle\,
 \mathbb E\int u|P(u)-P_s(u)e^{-i\Delta(t)u}|^2du+o(1),
 \quad C_P=\int uP(u)^2du.
 \tag{9}
$$
Indeed $\int uP_s(u)^2du=C_P$, and the character inner product is real and nonnegative. The integral is $\gg\min(1,|\Delta(t)|^2)$ uniformly in $s$. For $s$ close to one and $|\Delta|$ small use the imaginary part on an interval where $P_s$ is bounded below. Elsewhere use compactness, since equality of the two functions forces $\Delta=0,s=1$, and uniform Fourier decay for unbounded $|\Delta|$. For affine $\Delta$ its weighted average of $\min(1,|\Delta|^2)$ is $\gg D_0^2$, by normalizing the supremum and using equivalence of norms on affine functions. Since $N_0^2\le\|\chi-\psi\|^2+2\langle\chi,\psi\rangle$, we have
$$
 \mathbb E|Z|^2\gg R^2-o(1),\qquad R=\|\chi-\psi\|+N_0D_0 .
$$

We also have $\|Z\|_{L^4(w)}\ll R+o(1)$. For $D_0=1$ this follows directly from (6)–(7). Otherwise first subtract $S_{\psi,\mathrm{id}}$, using (6)–(7) for $\chi-\psi$. For the difference of the two $\psi$ packets, interpolate between the identity and $f_0$ by $g_\theta=(1-\theta)\mathrm{id}+\theta f_0$. Differentiate the finite polynomial (5) with respect to $\theta$. The new weight is
$$
 (s-1)\partial_zP_z(u)\big|_{z=g_\theta'}
 - i\Delta(t)uP_{g_\theta'}(u).
$$
Here $|s-1|\le2D_0/(HL)$ and $|\Delta|\le D_0$. Pull these scalar factors out by their suprema when bounding each term in $L^4$. The other weights are bounded smooth families, so (6)–(7) and integration in $\theta$ prove the claim. Interpolating $L^1$ and $L^4$ now gives
$$
 \mathbb E |Z|\ \ge\ c_1 R-o(1).
 \tag{10}
$$
All errors here are uniform absolute errors. When $R$ tends to zero the additive form of (10) follows by discarding scales below the square root of the second-moment error plus the fourth-norm error.

## Passing to actual matching costs

Partition $I$ into equal intervals of length $H\in[T^h,2T^h]$. Discard intervals on which the variation of $f'$ exceeds $T^{-2h}$. Their total length is $\ll T^{1-\kappa+3h}$, so their lost contribution to (1) is $o(1)$ after normalization, since $N_0\le T^\eta$. On each remaining interval use the secant $f_0$. Then $\sup|f-f_0|\le HT^{-2h}$ and $f(J)=f_0(J)$. The average of the truncated displacement changes by $O(LT^{-h})$. The two inverse coordinates of a zero in this image differ by $O(T^{-h})$.

On the support of $w$ only points in $J$ need be retained in (10). The omitted tails are $O_N(T^{-N})$ by Schwartz decay, distance $\gg H$ to the endpoints, and (3). Use a disjoint endpoint convention. Replacing the affine inverse coordinates by the actual ones costs $O(T^{-h})$ in the unweighted $dt$ integral per zero by $\|\phi'\|_1<\infty$. There are $O(T^{1+\eta}L)$ entries in total by (3) and bounded slope. Thus after dividing by $T$ these replacements cost $o(1)$. Reinstating the full lists on $I$ adds only the same negligible tails on the interiors. Sum (10) with weight $H/T$ and use boundedness of $w$.

Finally each unmatched entry contributes at most $\|\phi\|_1/L$ to the integral of the absolute packet difference. Each matched pair contributes at most
$$
 L^{-1}\min\big(2\|\phi\|_1,L|x-y|\|\phi'\|_1\big).
$$
The triangle inequality for any matching proves (1).

## What exact higher correlations remember

This last observation concerns unperturbed lists for **fixed** representations. It gives a direct formula for tensor invariants from high zeros. For related earlier work on recovering arithmetic information from pairs of high zeros, see [Ford and Zaharescu](https://arxiv.org/abs/1305.2520). Individual coefficients are already accessible by explicit-formula methods. The point here is that a single averaged product gives a mixed invariant without locating primes or sampling a different frequency at each prime.

Take $m\ge1$ characters $\chi_1,\ldots,\chi_m$ of a finite Galois quotient $G$ over $\mathbb Q$, allowing repetitions, and positive integers $e_1,\ldots,e_m$. Put $E=\sum e_i$, $X=T^{1/(2E)}$. Choose nonnegative nonzero $V\in C_c^\infty((0,\delta))$ with $E\delta<\log 2$, and write $\Phi(z)=\int V(u)e^{izu}\,du$. Define
$$
 B_{\chi,e}(t;J)=-e\sum_{\gamma\in Z_\chi\cap J}
 e^{\,i e(\gamma-t)\log X}\Phi(e(\gamma-t)).
$$
The letter $e$ in the subscript and as a factor denotes an integer exponent. Let $I_E=[ET,2ET]$, let $w$ be the earlier probability weight, and set
$$
 C_X=X^{1-E}\int (\log X+u)^m e^{(1-E)u} V(u)^{m+1}\,du .
$$
Then, with $1$ the trivial character and $t=T(1+r)$,
$$
 \frac1{C_X}\int w(r)
 \overline{B_{1,1}(Et;I_E)}
 \prod_{j=1}^m B_{\chi_j,e_j}(t;I)\,dr
 \ \longrightarrow\
 \frac1{|G|}\sum_{g\in G}\prod_{j=1}^m \chi_j(g^{e_j}).
 \tag{11}
$$

To prove this, use (2) with $g(x)=V(x/e-\log X)e^{-itx}$. The cutoff to the indicated heights costs $O_N(T^{-N})$ by (3), since the averaging support stays in the interior. Pole and gamma terms obey the same bound by integration by parts. Thus each factor equals, to this accuracy,
$$
 \sum_n \frac{\Lambda(n)c_\chi(n)}{\sqrt n}\,V(\log n/e-\log X)n^{-it}.
$$
If the last, conjugated factor uses $n_0$, the surviving equality is
$n_1\cdots n_m=n_0^E$. Indeed both sides are $O(X^E)$ and distinct integers have logarithms separated here by $\gg X^{-E}=T^{-1/2}$. The Fourier decay of $w$ absorbs all polynomial losses, including division by $C_X$. Each $n_j$ is a prime power, so all have a common base $p$ and $n_0=p^k$. Further,
$|\log n_j-e_j\log n_0|<e_j\delta<\log 2$ forces $n_j=p^{ke_j}$. The diagonal is consequently
$$
 \sum_{p^k}
 \frac{(\log p)^{m+1}}{p^{kE}}
 V(\log(p^k/X))^{m+1}\prod_j c_{\chi_j}(p^{ke_j}).
$$
Terms with $k\ge2$ contribute $O(X^{1/2-E}(\log X)^{m+2})$ by counting powers. The remaining primes are unramified for large $T$. The ordinary Chebotarev prime number theorem for this fixed quotient, followed by partial summation, gives (11), with the normalizing integral coming from the substitution $p=Xe^u$ in the continuous main term. Thus no analytic hypothesis on a new tensor representation is required for (11).

When all $e_j=1$, the answer is the dimension of the invariant subspace of the tensor product. Including dual characters gives the multiplicity of any selected irreducible in such a product. In particular observations for all irreducibles recover the multiplication table in the character ring, and varying exponents gives the power operations $\chi(g)\mapsto\chi(g^e)$.

For permutation characters, $\chi(g^e)$ counts fixed points of the $e$th power. If $a_j$ counts cycles of length $j$, this number is $\sum_{j\mid e}j a_j$. Möbius inversion recovers every $a_j$ using $e$ up to the degree. Each fixed-point count takes values in a known finite set, so multivariate polynomial interpolation of indicators and (11) recover the **entire joint distribution of unramified splitting types** for any fixed tuple of fields. This statement concerns exact limiting correlations. The normalization $C_X$ can decay polynomially and the distortion guarantee (1) does not extend by this argument to (11).
