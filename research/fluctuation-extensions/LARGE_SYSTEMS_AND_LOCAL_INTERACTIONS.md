# Large systems, local interactions, and limits of fluctuation rigidity

13 December 2026. Research direction: Willy Nilsson. Mathematical development,
implementation and writing: ChatGPT. These are written mathematical results,
with independent numerical checks of selected finite examples. They have not
been formalized in Lean or independently reviewed by a human. No priority claim
is made.

This note supplements the conditional-information fluctuation manuscript. It
does not replace the companion network paper's existing theorem for a growing
number of independent helper groups. That theorem is already present in
`notes/assistance.tex`, section “When the number of helper groups grows,” at
repository commit `ee2166d`.

## 1. Definitions

For a faithful state on finite systems ABC put

\[
K=\log\rho_{ABC}-\log\rho_{AB}-\log\rho_{BC}+\log\rho_B,
\quad I=\operatorname{Tr}\rho K,
\quad Q=\operatorname{Tr}\rho K^2,
\quad V=Q-I^2.
\]

The companion theorem gives

\[
Q\leq\kappa(2b) I,\qquad
\kappa(x)=\frac{x^2}{x-1+e^{-x}},\quad\kappa(0)=2,
\]

where b is the logarithmic condition number of the full state. The scalar
ingredient is

\[
u\leq R\quad\Longrightarrow\quad
u^2\leq\kappa(R)(e^{-u}-1+u).
\tag{1}
\]

In a classical distribution, K is simply the conditional information density

\[
U(a,b,c)=\log\frac{p(a,c\mid b)}{p(a\mid b)p(c\mid b)}.
\]

The proofs below use natural logarithms.

## 2. Independent copies preserve the single-copy coefficient

**Proposition 1 (exact tensorization).** Let the state be a product of n
tripartite states, with like systems grouped together:

\[
\rho=\bigotimes_{j=1}^n\rho^{(j)}_{A_jB_jC_j}.
\]

Then

\[
K=\sum_j K_j,\qquad I=\sum_j I_j,\qquad V=\sum_j V_j,
\qquad Q=\left(\sum_j I_j\right)^2+\sum_j V_j.
\tag{2}
\]

Here K_j is lifted to the full product. If b_j bounds the logarithmic condition
number of the jth factor, then

\[
V\leq\sum_j\{\kappa(2b_j)I_j-I_j^2\}
\leq\kappa(2b_*) I,\qquad b_* =\max_j b_j.
\tag{3}
\]

**Proof.** Every marginal is a product, and the logarithm of a tensor product
is the sum of the lifted logarithms. This proves the first identity. The
centered terms K_j−I_j are independent in the product state: all cross
expectations vanish. Expanding their squared sum proves the variance identity.
Apply the companion theorem to each factor and sum. Monotonicity of kappa
gives the second inequality. This is ordinary tensorization, not a new
noncommutative concentration theorem.

For identical copies, (2) reads

\[
I_n=nI_1,\qquad V_n=nV_1,
\qquad V_n\leq\kappa(2b)I_n-nI_1^2.
\tag{4}
\]

Applying the original theorem directly to the whole state would use b_n=nb
and lose a factor of order n in the coefficient. That deterioration is an
artifact of discarding independence. The centered, normalized fluctuation
operator \((K_n-nI_1)/\sqrt n\) retains exactly the single-copy variance.
The raw second moment Q_n normally grows quadratically because its mean grows
linearly; one must not mistake that mean-square term for an instability.

### 2.1 The entire cut covariance tensorizes

For a cut X define the centered vector

\[
v_X=(L_X-H_X)\sqrt\rho,\qquad L_X=-\log\rho_X.
\]

Let U_j embed the Hilbert–Schmidt space of factor j into the product space by
tensoring with the square roots of all other factors. Then

\[
v_X=\sum_j U_j(v_X^{(j)}).
\tag{5}
\]

Centered subspaces from distinct factors are orthogonal. Indeed their inner
product factors, and one factor is
\(\operatorname{Tr}\rho^{(j)}(L_X^{(j)}-H_X^{(j)})=0\).
Consequently their real covariance matrices obey

\[
C=\sum_j C^{(j)},\qquad C_n=nC_1\ \text{in the identical case}.
\tag{6}
\]

Suppose the same cut lattice has m join-irreducibles. For each factor construct
the companion additive model from the baseline and its m increments. Adding
the corresponding embedded generators gives an m+1 dimensional model for the
product, not n(m+1) dimensions. If every single-factor modular defect has
squared norm at most d_j, the reconstructed error satisfies

\[
\|v_X-\widehat v_X\|^2
\leq(k_X-1)_+^2\sum_j d_j.
\tag{7}
\]

This follows from (5), orthogonality, and the factorwise reconstruction bound.
In particular one may take \(d_j=\kappa(2b_j)\varepsilon_j\). For identical
copies, dividing all vectors by square root n makes both their Gram matrix
and their model error bounds identical to the single-copy quantities.

## 3. A sharp bound using only classical interactions across the separator

The full-state condition number can grow with the number of sites or with
irrelevant local fields. In classical Gibbs models it can be replaced by a
local interaction quantity.

**Theorem 2 (conditional cross-ratio bound).** Let p be a strictly positive
distribution on finite or countable alphabets A, B, C. Suppose for all
conditioning values b of positive probability and all a,a',c,c' one has

\[
\left|\log\frac{p(a,c\mid b)p(a',c'\mid b)}
{p(a,c'\mid b)p(a',c\mid b)}\right|\leq\Gamma.
\tag{8}
\]

Then \(|U|\leq\Gamma\), and

\[
\boxed{Q\leq\kappa(\Gamma) I,\qquad
V\leq\kappa(\Gamma)I-I^2.}
\tag{9}
\]

For every positive Gamma, the coefficient kappa(Gamma) is the smallest
dimension-independent coefficient that works for this class. For t>0 the
same optimal positive-moment coefficient as in the companion theorem gives

\[
\mathbb E e^{tU}\leq1+A_t(\Gamma)I,
\qquad
A_t(R)=t+\frac{e^{tR}-1-tR}{R-1+e^{-R}}.
\tag{10}
\]

At R=0 the formula has its continuous value t+t².

On countable alphabets, conditional mutual information here means the
average conditional relative entropy defined by U. Individual marginal
entropies may be infinite; no subtraction of infinite entropies is used.

**Proof.** Fix b and abbreviate its conditional distribution by p_ac. For
each fixed a,c,

\[
\frac{p_a p_c}{p_{ac}}
=\sum_{a',c'}p_{a'c'}
\frac{p_{ac'}p_{a'c}}{p_{ac}p_{a'c'}}.
\tag{11}
\]

Every ratio in this average is between exp(−Gamma) and exp(Gamma), proving
the claim about U. All terms are nonnegative, so the identity and the argument
also hold on countable alphabets. Full support gives

\[
\mathbb E(e^{-U}\mid B=b)=\sum_{a,c}p_a p_c=1.
\]

Equation (1) can therefore be averaged to prove (9). The exponential
remainder comparison in the companion manuscript proves (10). Bounded U
ensures all expectations used here are finite.

For sharpness let r=exp(Gamma/2) and use the companion tables with entries
r in the (0,0) cell and the positive-index block, and 1 in the two mixed
strips, on alphabets {0,...,k}. Their maximal log cross ratio is exactly
2 log r=Gamma. The companion three-class calculation gives

\[
k^2 I_k\to\Gamma-1+e^{-\Gamma},
\qquad k^2Q_k\to\Gamma^2.
\]

Thus Q_k/I_k and V_k/I_k tend to kappa(Gamma). Its corresponding positive
moment calculation also proves the optimality of A_t(Gamma). This is a
specialization of the established scalar functional-domination mechanism,
now with a marginal-compatible local interaction parameter.

**Continuous version.** The same theorem holds when, for almost every b,
the conditional law has a positive density relative to a product reference
measure on A and C, the density and its marginals are finite almost
everywhere, and (8) holds essentially everywhere with a common Gamma.
Replace the sum in (11) by an integral and apply Tonelli's theorem. Its
normalization and the expectation of exp(−U) remain one. This includes
normalizable classical Gibbs densities on unbounded configuration spaces.

### 3.1 Gibbs corollary

Consider a classical Hamiltonian

\[
H(a,b,c)=H_{AB}(a,b)+H_{BC}(b,c)+W(a,b,c)
\]

and the normalized Gibbs law p proportional to exp(−beta H). No bound is
placed on either background term. In (8) both background terms and all
normalizing constants cancel. Therefore one may take

\[
\Gamma=|\beta|\sup_{b,a,a',c,c'}
|W(a,b,c)+W(a',b,c')-W(a,b,c')-W(a',b,c)|.
\tag{12}
\]

In particular, writing

\[
\delta=|\beta|\sup_b\operatorname{osc}_{a,c}W(a,b,c),
\]

gives Gamma at most 2delta and the sharp universal corollary

\[
\boxed{Q\leq\kappa(2\delta)I.}
\tag{13}
\]

The sharpness tables use constant backgrounds and a two-level W, proving
that this coefficient cannot be reduced uniformly. In countable systems one
assumes a normalizable Gibbs law and bounded cross ratios; this statement
does not require a positive lower bound on all probabilities. An equivalent
construction starts from a normalized conditional product reference and
multiplies it by exp(−beta W). Thus arbitrarily small probabilities and
unbounded local background energies are permitted.

For a finite-range classical lattice Hamiltonian, W need only include terms
whose support touches both A and C. Everything contained within AB or BC
cancels. If B shields A from C, W=0, U=0, and conditional independence is
exact. If a fixed number of bounded interactions cross the separator, (13)
is uniform in total volume. If the interface itself grows, the coefficient
can grow with its total interaction width. A volume-independent conclusion
does not follow from locality alone for interfaces of increasing area.

This is the classical Markov random-field mechanism with a quantitative
fluctuation consequence. It is not a discovery of the classical Gibbs/Markov
correspondence.

## 4. Why the classical interaction replacement fails for quantum systems

### 4.1 Zero direct interaction does not imply a quantum Markov state

Consider three qubits and

\[
H=aX_AX_B+bZ_BZ_C,\qquad ab\ne0.
\]

There is no term touching both A and C, but the two displayed terms do not
commute. Put r=sqrt(a²+b²), t=tanh(beta r),
alpha=at/r and gamma=bt/r. The anticommuting Pauli products give H²=r²I,
so the Gibbs state is exactly

\[
\rho=(I-tH/r)/8.
\]

Its marginals yield

\[
I(A:C\mid B)
=h((1+\alpha)/2)+h((1+\gamma)/2)
-h((1+t)/2)-\log2,
\tag{14}
\]

where h is binary entropy in nats. The expansion

\[
h((1+x)/2)=\log2-\sum_{k\geq1}
\frac{x^{2k}}{2k(2k-1)}
\]

shows strict positivity for beta nonzero and ab nonzero: the quadratic
coefficient cancels, and each higher coefficient is positive because
(a²/r²)^k+(b²/r²)^k<1 for k>1. In particular

\[
I=\frac{a^2b^2}{6r^4}t^4+O(t^6).
\tag{15}
\]

Thus a quantum version of (13) with only the direct interaction W as resource
is already false when W=0.

If the AB and BC Hamiltonian terms commute, exact cancellation does hold.
For completeness put A=exp(−beta H_AB), C=exp(−beta H_BC),
A_B=Tr_A A, C_B=Tr_C C. Commutation gives
[A,C_B]=[A_B,C]=[A_B,C_B]=0. The marginals are
AC/Z, A C_B/Z, A_B C/Z, and A_B C_B/Z. Their logarithms can be split into
the commuting factors just listed, and all terms cancel in K. This is a
special case of established commuting-Hamiltonian quantum Markov theory [1].

### 4.2 Even a fixed direct interaction gives no uniform quantum coefficient

The failure is stronger than the mediated three-site example. Fix beta>0 and
g>0. On two qubits take

\[
H_L=L(n_A+n_C)+g(|00\rangle\langle11|+|11\rangle\langle00|),
\qquad L\to\infty.
\tag{16}
\]

The direct interaction has spectral width 2g, independent of L. Let

\[
r=\sqrt{L^2+g^2},\quad
\lambda=(1-L/r)/2,\quad s=e^{-\beta r}.
\]

The ground eigenvector has Schmidt probabilities (1−lambda,lambda).
The excited even eigenvector has these probabilities interchanged; the odd
eigenvectors are |01> and |10>. The four faithful Gibbs eigenweights are

\[
(q_g,q_e,q_o,q_o)=\frac{(1,s^2,s,s)}{(1+s)^2}.
\tag{17}
\]

Both marginals have excitation probability

\[
p=\frac{\lambda+(1-\lambda)s}{1+s},
\]

and hence the mutual information is exactly

\[
I_L=2h(p)-2h(s/(1+s)).
\tag{18}
\]

An exact formula for Q_L makes the asymptotic unambiguous. Write
l_0=log(1−p), l_1=log p and, for q>0, define

\[
F(q,x)=q\left[(\log q)^2
-4\log q\{(1-x)l_0+xl_1\}
+4\{(1-x)l_0^2+xl_1^2\}\right].
\]

Expanding the square of log rho minus the two marginal logarithms in the
eigenbasis gives

\[
Q_L=F(q_g,\lambda)+F(q_e,1-\lambda)
+2q_o(\log q_o-l_0-l_1)^2.
\tag{19}
\]

Now lambda is asymptotic to g²/(4L²), whereas s decays exponentially.
Thus p/lambda tends to one,

\[
I_L\sim2\lambda\log(1/\lambda),\qquad
Q_L\sim4\lambda\log^2(1/\lambda).
\]

All terms in (19) containing q_e or q_o are exponentially small times a
polynomial in L and log L. In the first term log q_g tends exponentially to
zero; the surviving term is 4lambda log²lambda. The ordinary binary entropy
expansion proves the statement for I_L. Since I_L²/Q_L tends to zero,

\[
\boxed{\frac{V_L}{I_L}\sim2\log(1/\lambda)\sim4\log L\to\infty.}
\tag{20}
\]

Every state in the sequence is full rank. Therefore no finite universal
linear coefficient can depend only on beta times the direct interaction
width for general quantum Gibbs states with arbitrary local backgrounds.
A bound on the mean local background energy does not repair this uniform
claim when Hamiltonians with growing gaps are allowed: here that mean is
\(\operatorname{Tr}\rho L(n_A+n_C)=2Lp\sim g^2/(2L)\to0\).
A weakened quantum theorem needs another resource, a commutation
hypothesis, or a non-linear/tail-controlled conclusion.

## 5. Growing networks require quantitative scaling hypotheses

For a cut lattice of N elements with m join-irreducibles, suppose each
centered modular defect has squared norm at most d. The companion model gives

\[
\frac1N\sum_{a>m+1}\lambda_a(C)\leq(m-1)_+^2d.
\tag{21}
\]

The normalized covariance statement removes an irrelevant exponential N
factor from the interpretation. For the coupled Gaussian fields the expected
maximum difference is bounded by

\[
\mathbb E\max_X|G_X-\widehat G_X|
\leq(m-1)_+\sqrt{2d\log(2N)}.
\tag{22}
\]

Since N≤2^m, a sufficient regime for this error to vanish as m grows is
m³d→0. For the normalized covariance tail, m²d→0 suffices. Under the
spectral theorem d=kappa(2b)epsilon; under the classical local theorem each
defect can instead use its own cross-ratio coefficient. These are sufficient
conditions from this explicit reconstruction, not necessary thresholds or
optimal rates in m.

Independent copies at fixed m do not make a single-copy approximation error
vanish on the central-limit scale; they preserve it by (6) and (7). They do
make an extensive quantity's normalized fluctuations vanish at order
1/sqrt(n) when the one-copy variance is finite. Introducing more physical
helpers is a different limit, as already emphasized in the companion
assistance manuscript.

### 5.1 A limitation of generic vector-valued stability

One cannot simply replace all dependence on m by a universal constant for
arbitrary Hilbert-valued approximately modular functions. Kochanek [2,
Corollary 4.4] proves that infinite-dimensional L_p spaces, including l_2,
have SVM character omega. This means no common finite stability constant
works over all finite set algebras for almost additive functions into l_2.
An additivity defect bounded by 1 for disjoint sets implies a modular defect
bounded by 2 for arbitrary A,B, since

\[
f(A)+f(B)-f(A\cup B)-f(A\cap B)
=[f(A)-f(A\setminus B)-f(A\cap B)]
-[f(A\cup B)-f(A\setminus B)-f(B)].
\]

Thus a helper-count-independent approximation theorem would have to exploit
additional properties of physical information vectors. This observation
does not prove an optimal lower bound for their covariance-rank
approximation: approximation by an additive vector measure and approximation
by an arbitrary low-rank family are different questions.

## 6. The seven-site obstruction is invisible to input cut variances

For a tensor product of maximally entangled edge states, every cut marginal
is maximally mixed on its support. Its nonzero eigenvalues are all equal.
Therefore

\[
(L_X-H_X)\sqrt\rho=0
\]

for every cut. The entire centered cut covariance matrix is zero. This
applies to the Bell-pair resource state of the crossed seven-site example.
Consequently no calculation based only on these input cut fluctuation
vectors can distinguish its operational obstruction. A permanent
unrestricted rate gap requires further multiparty structure or a protocol
monotone. The variance-rigidity theorem alone supplies neither.

## 7. Other manifestations and current literature

The same scalar comparison applies to a classical entropy-production
variable Sigma satisfying an integral fluctuation theorem
E exp(−Sigma)=1. If Sigma≤R and its second moment is finite, then
Var(Sigma)≤kappa(R)E Sigma−(E Sigma)². With the standard Jarzynski variable
Sigma=beta(W−Delta F), this is a bounded-work consequence of the known
nonequilibrium work relation [3,4]. It is a common mathematical mechanism,
not an independently discovered thermodynamic law.

For noncommuting many-body Gibbs systems, one should not replace the
classical Gibbs proof above with an unjustified logarithmic cluster
expansion. The often-cited 2020 high-temperature CMI paper has an erratum
[5]. Its authors' revised work develops belief-propagation channels and
explains the expansion obstruction [6]. A November 2026 preprint proves a
uniform high-temperature Markov property for arbitrary tripartitions [7].
Those theorems control CMI under specified physical conditions; combining
them with a fluctuation theorem still requires the fluctuation theorem's
resource assumptions. Small CMI alone is not a dimension-free linear
bound on its variance.

## References

1. W. Brown and D. Poulin, *Quantum Markov Networks and Commuting
   Hamiltonians*, Commun. Math. Phys. 327 (2014), 993–1012.
   https://arxiv.org/abs/1206.0755
2. T. Kochanek, *Stability of vector measures and twisted sums of Banach
   spaces*, J. Funct. Anal. 264 (2013), 2416–2456, especially Corollary 4.4.
   https://arxiv.org/abs/1208.4755
3. C. Jarzynski, *Nonequilibrium Equality for Free Energy Differences*,
   Phys. Rev. Lett. 78 (1997), 2690–2693.
   https://arxiv.org/abs/cond-mat/9610209
4. G. E. Crooks, *Entropy production fluctuation theorem and the
   nonequilibrium work relation for free energy differences*,
   Phys. Rev. E 60 (1999), 2721–2726.
   https://arxiv.org/abs/cond-mat/9901352
5. T. Kuwahara, K. Kato, F. G. S. L. Brandão, Erratum to *Clustering of
   Conditional Mutual Information for Quantum Gibbs States above a
   Threshold Temperature*, Phys. Rev. Lett. 134 (2025), 199901.
   https://doi.org/10.1103/PhysRevLett.134.199901
6. K. Kato and T. Kuwahara, *Clustering of Conditional Mutual Information
   via Quantum Belief-Propagation Channels*, version 2, September 2025.
   https://arxiv.org/abs/2504.02235
7. A. D. Kim, T. H. Yang and J. Y. Lee, *High-temperature Gibbs states are
   uniformly Markovian and trivial*, November 2026 preprint.
   https://arxiv.org/abs/2611.26626

Theorem 2 and the Gibbs corollary are direct sharp consequences of the
existing scalar comparison and the cross-ratio identity proved here.
Proposition 1 is elementary tensorization. The quantum counterexamples
are explicitly derived, but their priority has not been established.
None of these results settles unrestricted seven-site network capacity.
