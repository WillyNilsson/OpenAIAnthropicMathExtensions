# A sharp quantum fluctuation bound for energy-conserving interactions

13 December 2026. Research direction: Willy Nilsson. Mathematical development,
implementation and writing: ChatGPT. Complete written proofs are provided.
The statements below have not yet been formalized in Lean or independently
reviewed by a human. Priority remains unestablished.

## 1. The positive result and its physical meaning

Let three finite quantum systems have arbitrary internal Hamiltonians
H_A,H_B,H_C. Set

\[
H_0=H_A+H_B+H_C,\qquad
\rho=\frac{e^{-\beta(H_0+W)}}{\operatorname{Tr}e^{-\beta(H_0+W)}},
\qquad\beta>0.
\]

Operators are lifted to the full tensor product. Suppose only that the
interaction conserves the total uncoupled energy:

\[
[H_0,W]=0.
\tag{1}
\]

The separate terms of W need not commute, W may exchange energy between the
systems, and its eigenvectors inside a degenerate H_0 energy space may be
entangled. Define delta=beta osc(W), with osc the largest eigenvalue minus
the smallest. For the conditional-information operator and moments

\[
K=\log\rho-\log\rho_{AB}-\log\rho_{BC}+\log\rho_B,
\quad I=\operatorname{Tr}\rho K,
\quad Q=\operatorname{Tr}\rho K^2,
\quad V=Q-I^2,
\]

we prove

\[
\boxed{Q\leq\kappa(2\delta)I,\qquad
V\leq\kappa(2\delta)I-I^2,}
\quad
\kappa(x)=\frac{x^2}{x-1+e^{-x}},\quad\kappa(0)=2.
\tag{2}
\]

This is the same optimal coefficient as the classical bounded-interaction
theorem. It is independent of the dimensions and of the energy widths of
H_A,H_B,H_C. The global Gibbs state can therefore be arbitrarily poorly
conditioned while this coefficient stays fixed.

The hypothesis concerns equilibrium states and an exact conservation law.
It does not assert that preparing the interacting Gibbs state is free. In
particular, applying an H_0-conserving unitary to its product Gibbs state
leaves that product state unchanged; preparing the Gibbs state for H_0+W
is a different operation.

## 2. A more general state theorem

**Theorem 1.** Let rho be a faithful finite tripartite state. Suppose there
is a faithful product state

\[
\tau=\tau_A\otimes\tau_B\otimes\tau_C
\]

commuting with rho. Define

\[
F=\tau^{-1}\rho,\qquad
a=\log\lambda_{\min}(F),\quad
b=\log\lambda_{\max}(F),\quad\delta=b-a.
\]

Then (2) holds. More strongly, with

\[
T=\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B),
\quad z=\operatorname{Tr}T\leq1,
\]

one has

\[
Q\leq\kappa(2\delta)(I+z-1).
\tag{3}
\]

For every t>0, the positive Petz moment obeys

\[
\operatorname{Tr}\rho^{1+t}T^{-t}
\leq1+A_t(2\delta)I,
\qquad
A_t(R)=t+\frac{e^{tR}-1-tR}{R-1+e^{-R}}.
\tag{4}
\]

The coefficient kappa(2delta), and each coefficient A_t(2delta), is optimal
for every delta>0 uniformly over finite dimensions. Rho and T are not
required to commute with one another.

### Proof: marginal symmetry

The assumption [rho,tau]=0 implies [rho,log tau]=0. Since tau is a product,
log tau is the sum of its local logarithms. Partial tracing the commutator
gives

\[
[\rho_S,\log\tau_S]=0
\]

for every subsystem S, because the partial trace of the commutator with an
operator on the discarded subsystem is zero. Thus rho_S and tau_S commute.

The spectral bounds on F give

\[
e^a\tau\leq\rho\leq e^b\tau.
\]

Partial trace preserves these inequalities. Therefore

\[
F_S=\tau_S^{-1}\rho_S>0,
\qquad e^aI\leq F_S\leq e^bI,
\qquad aI\leq\log F_S\leq bI.
\tag{5}
\]

Since the factors commute,

\[
\log\rho_S=\log\tau_S+\log F_S.
\tag{6}
\]

Each lifted log F_S commutes with log tau, by the already established local
commutation and the product form of tau.

### Proof: a common energy space removes the background

The product logarithms cancel in the conditional reference:

\[
\log T=\log\tau+J,
\qquad J=\log F_{AB}+\log F_{BC}-\log F_B.
\tag{7}
\]

Equation (5) gives

\[
(2a-b)I\leq J\leq(2b-a)I.
\tag{8}
\]

Both rho and T commute with tau. Choose eigenbases of rho and T separately
inside each common tau eigenspace. If tau has eigenvalue q on such a space,
the corresponding logarithmic eigenvalues satisfy

\[
\log p_i\in\log q+[a,b],\qquad
\log t_j\in\log q+[2a-b,2b-a].
\]

Eigenvectors from distinct tau eigenspaces have zero overlap. Therefore every
atom with nonzero weight in the Nussbaum–Szkoła law has

\[
\boxed{-2\delta\leq U_{ij}=\log p_i-\log t_j\leq2\delta.}
\tag{9}
\]

This is stronger than merely controlling the operator norm of K. It bounds
the actual scalar law whose first and second moments reproduce I and Q.
It does not identify higher moments of that law with Tr rho K^k.

For completeness, its weights are
w_ij=p_i |<u_i,v_j>|². They sum to one and obey

\[
\mathbb E U=I,\quad\mathbb E U^2=Q,
\quad\mathbb E e^{-U}=z\leq1.
\]

The scalar comparison
u²≤kappa(R)(exp(−u)−1+u) for u≤R gives (3) with R=2delta.
Since z≤1, this proves (2). The scalar positive-exponential comparison
already proved in the parent work gives (4). The inequality z≤1 is the
established exponential formulation of strong subadditivity, not a new
ingredient in this proof.

### Gibbs specialization

Take tau to be the product Gibbs state for H_0. Under (1), rho and tau commute,
and

\[
F=\frac{e^{-\beta W}}{\operatorname{Tr}(\tau e^{-\beta W})}.
\]

The scalar denominator changes no logarithmic spectral width, so
osc(log F)=beta osc(W). Theorem 1 proves (2) with the stated physical delta.
For B one-dimensional this gives the mutual-information theorem for
H_A+H_C+W. No separate commutation of W with H_A or H_C is assumed.

## 3. Sharpness with a fixed, explicit decomposition

Fix delta>0, let r=exp(delta), and use alphabets {0,...,k} for A,C with B
one-dimensional. Set H_A=H_C=0 and assign the interaction exactly as follows:

\[
W_{ij}=\begin{cases}
-\delta/\beta,&i=j=0\text{ or }i,j>0,\\
0,&\text{exactly one index is zero}.
\end{cases}
\]

Then [H_0,W]=0, beta osc(W)=delta, and the Gibbs probabilities are the
previous sharpness tables with weights r and 1. This is an explicit admissible
Hamiltonian decomposition; no local background is absorbed during the
comparison. Their exact three-class formulas give

\[
k^2I_k\longrightarrow2\delta-1+e^{-2\delta},
\qquad k^2Q_k\longrightarrow4\delta^2.
\]

Thus Q_k/I_k and V_k/I_k tend to kappa(2delta). The existing positive-moment
calculation proves the sharpness of (4). Classical states suffice to attain
the quantum supremum in the limit. Sharpness is over growing dimensions;
no positive-information equality state at a fixed dimension is asserted.

## 4. The theorem includes genuinely quantum correlations

Take A to be a qubit, C a qutrit, H_A=E diag(0,1), and
H_C=E diag(0,1,2). Let

\[
W=g_1(|0,1\rangle\langle1,0|+|1,0\rangle\langle0,1|)
+g_2(|0,2\rangle\langle1,1|+|1,1\rangle\langle0,2|).
\tag{10}
\]

This is a pure exchange interaction with [H_A+H_C,W]=0 and
osc(W)=2 max(|g_1|,|g_2|). It need not commute with the product of the actual
marginals. To see the distinction, put
x=exp(−beta E), y=x cosh(beta g_1), z=x² cosh(beta g_2), w=x³.
The diagonal entries of the unnormalized Gibbs state in the basis
00,01,02,10,11,12 are 1,y,z,y,z,w, with the two exchange coherences supplied
by −x sinh(beta g_1) and −x² sinh(beta g_2).

The product-marginal diagonal entries at 01 and 10 differ by

\[
\frac{z(y+z)-w(1+y)}{(1+2y+2z+w)^2}.
\]

For beta=E=1, g_1=1.2, g_2=0.4 this is nonzero, as is the corresponding
coherence. Hence [rho,rho_A tensor rho_C] is nonzero. The state is also
entangled: the 00,11 principal minor of its partial transpose is negative
because sinh²(beta g_1)>cosh(beta g_2). Therefore Theorem 1 has content beyond
simultaneous diagonalization of the state and its conditional reference.

For quantum B, a resonant three-qubit exchange chain also satisfies (1).
Its overlapping AB and BC interactions need not commute; the proof above
nevertheless applies. Delta includes the full perturbation W across the
three regions. It does not count only terms touching A and C directly.
The earlier noncommuting-separator example shows why that stronger claim
would fail.

## 5. A distinct extension with classical conditioning

Let B be classical and

\[
\rho_{ABC}=\bigoplus_b p_b\rho^b_{AC}.
\]

For each b, allow its own local Hamiltonians and interaction:

\[
\rho^b_{AC}\propto
e^{-\beta_b(H_A^b+H_C^b+W_b)},\qquad
[H_A^b+H_C^b,W_b]=0.
\]

Set delta_b=beta_b osc(W_b). The conditional-information operator is the
direct sum of the mutual-information operators of rho^b, because all log p_b
terms cancel. Hence

\[
I=\sum_b p_b I_b,\qquad Q=\sum_b p_b Q_b
\leq\sum_b p_b\kappa(2\delta_b)I_b
\leq\kappa(2\delta_*)I,
\tag{11}
\]

where delta_*=max_b delta_b. This allows conditioning-dependent backgrounds.
It is separate from Theorem 1's full quantum-B result, which uses a single
product reference. No analogous assertion for an arbitrary nonproduct
quantum Markov background is proved here.

## 6. Why small ordinary commutators cannot replace exact conservation

The original two-qubit counterexample becomes more decisive when its
interaction tends to zero. Fix beta>0 and let

\[
H_{0,L}=L(n_A+n_C),\qquad
W_L=g_L(|00\rangle\langle11|+|11\rangle\langle00|),
\quad g_L=e^{-\sqrt L}.
\tag{12}
\]

For every fixed integer k≥0,

\[
\|\operatorname{ad}_{H_{0,L}}^k(W_L)\|
=(2L)^k e^{-\sqrt L}\longrightarrow0.
\tag{13}
\]

Here k=0 means the interaction itself. Nevertheless, for its faithful Gibbs
state,

\[
\boxed{\frac{V_L}{I_L}
=4\sqrt L+4\log L+2\log4-2+o(1)\longrightarrow\infty.}
\tag{14}
\]

**Proof.** The exact formulas in the previous local-interaction note remain
valid with variable g. Set

\[
r_L=\sqrt{L^2+g_L^2},\quad
\lambda_L=\frac{g_L^2}{2r_L(r_L+L)},\quad
s_L=e^{-\beta r_L}.
\]

Then lambda_L is asymptotic to exp(−2 sqrt L)/(4L²), and s_L is smaller than
every fixed positive power of lambda_L. The thermally excited terms are
therefore negligible even for the more precise pure-state expansion. With
u_L=log(1/lambda_L),

\[
I_L=2\lambda_L(u_L+1)(1+o(1/u_L)),
\quad
V_L=4\lambda_L u_L^2(1+o(1/u_L)),
\]

and direct expansion of binary entropy and binary varentropy gives

\[
V_L/I_L=2u_L-2+o(1).
\]

Since u_L=2 sqrt L+2 log L+log4+o(1), (14) follows. Formula (13) is immediate
because the two matrix units change the uncoupled energy by ±2L.

All I_L,Q_L,V_L tend to zero in this example. The conclusion is failure of a
uniform **linear ratio bound** from vanishing interaction and fixed-order
ordinary commutator controls, not failure of continuity of the fluctuations.

### Imaginary-time amplification in this particular example

For real t the same example has the exact norm

\[
\|e^{tH_{0,L}}W_Le^{-tH_{0,L}}\|
=e^{-\sqrt L+2L|t|}.
\]

Consequently

\[
\int_0^{\beta/2}\|e^{tH_{0,L}}W_Le^{-tH_{0,L}}\|\,dt
=\frac{e^{-\sqrt L}(e^{\beta L}-1)}{2L}
\longrightarrow\infty.
\tag{15}
\]

This particular example has large imaginary-time amplification. That fact
must not be promoted to a sufficient explanation of all failures of a linear
bound. The following stronger construction has vanishing absolute
imaginary-time perturbation norms on every fixed interval and still has an
unbounded variance-to-information ratio.

### A stronger obstruction, with marginals fixed within each background family

**Theorem 2.** There is a sequence of faithful two-qubit Gibbs states with
additive local backgrounds H_0 and interactions W such that all the following
hold simultaneously:

- Every state in the sequence is separable.
- The interaction norm tends to zero.
- For every fixed integer k, the norm of ad(H_0)^k(W) tends to zero.
- For every fixed T<infinity,
  sup over |t|≤T of ||exp(t H_0) W exp(−t H_0)|| tends to zero.
- The ordinary mutual-information variance divided by mutual information
  tends to infinity.
- The canonical mutual-information variance divided by mutual information
  tends to two.

Consequently no finite uniform linear coefficient for ordinary variance can
depend only on positive upper budgets for finitely many of the first three
types of absolute perturbation norm. Exact conservation remains a distinct
hypothesis.

**Proof.** Fix B>0 for the moment and put

\[
p=(1+e^{B/2})^{-1},\qquad
\tau=\operatorname{diag}(1-p,p)\otimes\operatorname{diag}(1-p,p).
\]

Write a=(1−p)², c=p² and b=p(1−p), so a/c=exp(B). For
0<theta<sqrt(ac)=b, set

\[
\rho_\theta=\tau+
\theta(|00\rangle\langle11|+|11\rangle\langle00|).
\tag{16}
\]

For this fixed B, both marginals are exactly the marginals of tau as theta
varies, so the actual mutual-information reference rho_A tensor rho_C is tau.
The background and its marginals do change later when B_n grows in the
diagonal sequence; the assertion of fixed marginals concerns each fixed-B
family separately.

Every state in (16) is separable. To see this directly, set

\[
|\psi_j\rangle=\sqrt{1-p}|0\rangle+i^j\sqrt p|1\rangle,
\qquad
\Omega_p=\frac14\sum_{j=0}^3
|\psi_j\rangle\langle\psi_j|\otimes
|\overline{\psi_j}\rangle\langle\overline{\psi_j}|.
\]

The four product-vector amplitudes are
\((1-p,\sqrt{p(1-p)}(-i)^j,\sqrt{p(1-p)}i^j,p)\).
Averaging the four phases cancels every off-diagonal entry except the
00,11 pair. Thus

\[
\Omega_p=\tau+b(|00\rangle\langle11|+|11\rangle\langle00|),
\qquad
\rho_\theta=(1-\theta/b)\tau+(\theta/b)\Omega_p.
\]

Both coefficients are positive for 0<theta<b, proving separability without
an appeal to a partial-transpose criterion. The obstruction therefore does
not require entanglement.

Define

\[
H_0=-\log\tau,\quad H_\theta=-\log\rho_\theta,
\quad W_\theta=H_\theta-H_0=-K_\theta.
\]

The background H_0 is a sum of local Hamiltonians and rho_theta is its
perturbed Gibbs state at inverse temperature one. Its normalization is
already one.

Only the 00,11 block changes. Its eigenvalues are

\[
\lambda_\pm=\frac{a+c\pm\sqrt{(a-c)^2+4\theta^2}}2.
\]

For fixed B they are analytic even functions of theta near zero. The larger
eigenvalue is a+theta²/(a−c)+O_B(theta⁴), and the smaller is
c−theta²/(a−c)+O_B(theta⁴). Because the diagonal of rho is fixed, its relative
entropy is S(tau)−S(rho). Expanding these two scalar eigenvalues gives

\[
I_\theta=\frac{B}{a-c}\theta^2+O_B(\theta^4).
\tag{17}
\]

The off-diagonal entry of its logarithm is exactly

\[
(K_\theta)_{00,11}
=\theta\frac{\log\lambda_+-\log\lambda_-}
{\sqrt{(a-c)^2+4\theta^2}}
=\frac{B}{a-c}\theta+O_B(\theta^3),
\]

while both changed diagonal entries of K_theta are O_B(theta²). Squaring K
and tracing against rho gives

\[
Q_\theta=\frac{(a+c)B^2}{(a-c)^2}\theta^2+O_B(\theta^4).
\tag{18}
\]

The quantities are even in theta, as can also be seen by conjugating by a
local diagonal unitary. Therefore no odd remainder term is needed. Equations
(17) and (18), together with I_theta²=O_B(theta⁴), imply

\[
\lim_{\theta\to0}\frac{V_\theta}{I_\theta}
=B\frac{a+c}{a-c}=B\coth(B/2).
\tag{19}
\]

For the canonical variance, use its definition

\[
V_{\rm can}(\rho,K)=
\int_0^1\operatorname{Tr}\rho^s(K-I)\rho^{1-s}(K-I)\,ds.
\]

To leading order, the two off-diagonal entries above contribute the
logarithmic mean of a and c. Its value is
\(\int_0^1a^s c^{1-s}ds=(a-c)/B\). Thus

\[
V_{\rm can}(\rho_\theta,K_\theta)
=\frac{2B}{a-c}\theta^2+O_B(\theta^4),
\qquad
\lim_{\theta\to0}V_{\rm can}/I_\theta=2.
\tag{20}
\]

This explicitly realizes the main project's local canonical-versus-ordinary
comparison inside the subclass of mutual information with its own
marginals; it does not claim that comparison as newly discovered.

For each fixed B, W_theta tends to zero in operator norm. Every fixed-order
commutator is a continuous linear map of W. Also, for fixed T,

\[
\sup_{|t|\leq T}
\|e^{tH_0}W_\theta e^{-tH_0}\|
\leq e^{2T\|H_0\|}\|W_\theta\|\longrightarrow0.
\]

Now take B_n=n, allowing the background and the common marginal within
each family to vary with n. Choose theta_n small enough that the ratio in (19) is at
least n/2, the ratio in (20) differs from two by at most 1/n, and all
commutator norms through order n and the imaginary-time supremum over
|t|≤n are at most 1/n. For each n these are finitely many conditions obtained
from established fixed-B limits, so such a positive theta_n exists. This
diagonal choice proves every assertion. It also proves unboundedness under
any prescribed finite collection of strictly positive upper budgets.

All ordinary moments themselves tend to zero: since K_theta=−W_theta,
Q_theta≤||W_theta||². The theorem concerns the ratio of two vanishing
quantities and makes no discontinuity claim for Q or V at zero information.

The explicit choice theta=exp(−B²) is useful numerically. Its behavior agrees
with the theorem, but the existence proof just given does not rely on an
unproved uniform remainder estimate for that particular diagonal choice.

## 7. Physical consequences and boundaries

For a fixed interaction width satisfying (1), conditional-information
fluctuations are linear in conditional information even in arbitrarily large
local background fields. For several independent copies, the previous exact
variance tensorization retains the same single-copy coefficient. A fixed
number of bounded interface terms can therefore give a volume-independent
coefficient when their sum conserves the uncoupled regional energy.

If the interface grows, osc(W) can grow with it. Nor does (1) hold for generic
interacting Hamiltonians. The theorem is an exact conservation-law subclass,
not an unrestricted many-body result or a network capacity formula.

The thermal mutual-information area law itself is established: the Gibbs
variational argument of Wolf and coauthors gives

\[
I(A:C)\leq\beta\operatorname{Tr}W
(\rho_A\otimes\rho_C-\rho)\leq\beta\operatorname{osc}(W)
\]

without assumption (1). The positive theorem here addresses the more
sensitive second moment and positive Petz moments. The counterexamples show
why an interaction bound on the mean does not automatically control their
ratio.

## 8. Prior art and verification scope

The proof combines established ingredients: product modular covariance,
spectral comparison within a common commuting decomposition, the
Nussbaum–Szkoła representation, strong subadditivity, and scalar
functional-domination inequalities. The proposed result is their sharp
specialization to a common product background and energy-conserving Gibbs
interactions. A targeted search did not identify this exact specialization;
that is not a proof of novelty.

Relevant primary sources:

1. M. M. Wolf, F. Verstraete, M. B. Hastings and J. I. Cirac, *Area laws in
   quantum systems: mutual information and correlations*, Phys. Rev. Lett.
   100 (2008), 070502, especially equation (3).
   https://arxiv.org/abs/0704.3906
2. M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum
   hypothesis testing*, Ann. Statist. 37 (2009), 1040–1057.
   https://arxiv.org/abs/quant-ph/0607216
3. I. Sason and S. Verdú, *f-Divergence Inequalities*, IEEE TIT 62 (2016),
   5973–6006. https://arxiv.org/abs/1508.00335
4. M. Berta, K. P. Seshadreesan and M. M. Wilde, *Rényi generalizations of the
   conditional quantum mutual information*, J. Math. Phys. 56 (2015), 022205.
   https://arxiv.org/abs/1403.6102
5. W. Brown and D. Poulin, *Quantum Markov Networks and Commuting
   Hamiltonians*, Commun. Math. Phys. 327 (2014), 993–1012.
   https://arxiv.org/abs/1206.0755

The publication's portable `diagnostics/verify.py` computes actual
noncommuting density matrices and marginal logarithms, tests the
common-background spectral endpoint and moment identities, evaluates the
entangled exchange example, checks the sharpness tables, and evaluates both
counterexample families with high precision. It separately checks canonical
mutual-information moments for arbitrary Gibbs interactions by logarithmic
means and numerical integration, and tests the explicit separable
decomposition above. The JSON report records dependencies, random seeds,
precision, and runtime. It is printed to standard output; a report is saved
only when an output path is supplied explicitly. These diagnostics detect
mistakes and illustrate the proofs; they do not establish novelty or replace
formal verification.
