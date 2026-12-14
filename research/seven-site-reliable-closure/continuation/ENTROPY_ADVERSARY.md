# Entropy continuation: a monomial theorem and sharp Rényi obstructions

14 December 2026. Research directed by Willy Nilsson. Mathematical work and
technical implementation by ChatGPT, with independent agent review.

## Status and scope

This note adds four analytic results for actual locally encoded GHZ states:

1. The corrected Shannon inequality
   \(S(L)+2S(W)\ge3\log_2K-2\log_2D\) holds for **every monomial local
   codeword family**, at every target size \(K\le D^2\). The proof gives a
   mixed-order Rényi family as well. This covers monomial patterns not
   restricted to the previous controlled form, and every smaller target
   in this subclass. The previous controlled theorem also permits
   nonmonomial codewords, so the two scope statements are complementary.
2. There are explicit full-size monomial encodings that saturate the
   Shannon inequality with **nonflat** L and W spectra. They disprove
   \(S_\alpha(L)+2S_\alpha(W)\ge4\log_2D\) for **every \(\alpha>1\)**,
   including collision and min entropy. Their failure can grow linearly
   in \(\log D\). Fixed-error smoothing of both min entropies does not
   remove that failure.
3. The existing first-power factorization implies the valid asymmetric
   inequality
   \(S_{1/2}(L)+2S_2(W)\ge3\log_2K-2\log_2D\) for **arbitrary** local
   codeword families. The new nonflat examples saturate it exactly.
   Integer powers give further asymmetric inequalities.
4. Monomial comparison states obey a **sharp overlap bound** against the
   two helper rank constraints:
   \(|\langle\phi,\Gamma\rangle|^2\le
   (D^2/K)(\chi/D^2)^{1/3}\). Its exponent and constant one are attained
   for compatible integer dimensions in the rank relaxation. This gives
   exponential decay near rate four within the stated comparison class.

The general Shannon inequality for quantum codeword families is still
unproved. These results do not prove an unrestricted reliable-capacity
gap or a rate-four protocol. The previously certified interval
\([23/6,4]\) is unchanged. The arguments here are written proofs and exact
finite certificates, not Lean formalizations.

All logarithms and entropies below are in bits. Define
\(S_\alpha(\rho)=(1-\alpha)^{-1}\log_2\operatorname{Tr}\rho^\alpha\),
with continuous limits at \(\alpha=1\) and \(\alpha=\infty\).

## 1. Actual GHZ encodings and notation

Each of the six ports \(A_r,A_s,B_s,B_q,C_p,C_r\) has dimension D.
For three orthonormal codeword families of size K, put

\[
 |\Gamma\rangle=\frac1{\sqrt K}\sum_{i=1}^{K}
 |a_i\rangle_{A_rA_s}|b_i\rangle_{B_sB_q}|c_i\rangle_{C_pC_r}.
\]

Let \(L=A_rB_qC_r\), \(R=A_sB_sC_p\), \(W=B_qC_p\), and
\(X=\mathcal M(\Gamma)\), where \(\mathcal M\) flattens L against R.
Then the squared singular values of X are the eigenvalues of
\(\rho_L\). Define

\[
 T=(K/D)\rho_W.
 \tag{1}
\]

The source manuscript, `../../../notes/advantage.tex`, subsection
“An unrestricted finite-block converse”, proves

\[
 0\le T\le I,\qquad
 \|\mathcal M(T^j\Gamma)\|_\infty\le K^{-1/2}
 \quad(j=1,2,\ldots).
 \tag{2}
\]

Here \(\|\cdot\|_p\) denotes a Schatten norm; \(p=\infty\) is the
operator norm. Formula (2), its use in this note, and the obstruction in
`../RATIONAL_FILTER_NO_GO.md` are compatible. No unproved rational-filter
estimate is used below.

## 2. A theorem for every monomial encoding, including smaller K

**Definition.** A monomial encoding means that, in the designated product
coordinates of each recipient's two ports, every codeword is a distinct
computational-basis vector times a phase. The chosen pairs may be arbitrary
subsets or permutations. The three recipients need not use the same
permutation or the same subset. Each codeword family is separately
orthonormal.

**Theorem 1.** Every monomial encoding satisfies

\[
 \boxed{\quad
 S_{1/\alpha}(L)+2S_\alpha(W)
 \ge3\log_2K-2\log_2D,
 \qquad1\le\alpha\le2.
 \quad}
 \tag{3}
\]

In particular,

\[
 \boxed{S(L)+2S(W)\ge3\log_2K-2\log_2D.}
 \tag{4}
\]

For K=D² this is the proposed full-size bound \(4\log_2D\).
The theorem permits arbitrary codeword phases, not only positive
coefficients.

The companion continuation `ENTROPY_GENERAL.md` now proves a Shannon
inequality when one recipient has a controlled product basis, allowing
arbitrary A and C families and arbitrary label weights. Relabeling by
the distinct B coordinate pair places every monomial encoding in that
theorem. Thus (4) is also covered by that stronger Shannon result;
the mixed-order family (3) and its explicit interpolation proof remain
separate additional conclusions.

### 2.1 Positivity gives a dimension-independent imaginary boundary

Write \(n_w\) for the number of labels whose W coordinate is w.
The orthogonality of the untouched A family makes \(\rho_W\) diagonal,
with entries \(n_w/K\). Thus T has diagonal entries \(t_w=n_w/D\).
Since the B pairs are distinct, a fixed \(B_q\) occurs for at most D
labels. Hence \(n_w\le D\), and every t occurring in Γ lies in (0,1].

Let \(\Gamma_{\rm abs}\) be obtained by removing all codeword phases.
It is a valid monomial GHZ encoding with the same T. Define the analytic
matrix family

\[
 F(z)=\mathcal M(T^z\Gamma),\qquad0\le\operatorname{Re}z\le1.
 \tag{5}
\]

Only positive eigenvalues on the support of Γ are needed. Consequently
\(\|F(iy)\|_2=1\) for real y. Each matrix entry contains at most one
codeword coefficient, so

\[
 |F(1+iy)|_{\rm entrywise}
   =H:=\mathcal M(T\Gamma_{\rm abs})\ge0.
 \tag{6}
\]

For any complex matrix A, \(\|A\|_\infty\le
\||A|_{\rm entrywise}\|_\infty\), because
\(|Av|\le |A|\,|v|\) coordinatewise. Applying (2) to
\(\Gamma_{\rm abs}\) gives

\[
 \|F(1+iy)\|_\infty\le K^{-1/2}.
 \tag{7}
\]

There is also an elementary proof of (7) within the monomial subclass.
Every nonzero entry of H equals \(n_w/(D\sqrt K)\). In a fixed L row,
\(B_q\) is fixed and distinct incident labels have distinct \(C_p\),
because their \(C_pC_r\) pairs are distinct while \(C_r\) is fixed.
The row sum of H is therefore at most

\[
 \frac1{D\sqrt K}\sum_{c_p}n_{(b_q,c_p)}
 \le\frac1{\sqrt K}.
\]

In a fixed R column, \(C_p\) is fixed and the incident \(B_q\) values
are distinct, so the column sum obeys the same bound. The square root of
the product of the maximum row and column sums bounds the operator norm.
This proves (7) without borrowing the general matrix factorization.

### 2.2 The interpolation step, with its boundary justified

The two bounds just established imply

\[
 \boxed{
 \|\mathcal M(T^t\Gamma)\|_{2/(1-t)}\le K^{-t/2},
 \qquad0\le t\le1.}
 \tag{8}
\]

For completeness, this finite-dimensional Schatten interpolation can
be seen directly from the scalar three-lines theorem. Fix 0<t<1,
put \(p=2/(1-t)\), \(q=2/(1+t)\), and choose a dual matrix
\(Y=U\operatorname{diag}(s_j)V^*\) with \(\|Y\|_q=1\) and
\(\operatorname{Tr}Y^*F(t)=\|F(t)\|_p\). Omit zero singular values
and define

\[
 G(z)=V\operatorname{diag}\!\left(s_j^{q(1+z)/2}\right)U^*.
\]

Then G(t)=Y*, \(\|G(iy)\|_2=1\), and
\(\|G(1+iy)\|_1=1\). Hölder's inequality bounds the analytic scalar
\(\operatorname{Tr}G(z)F(z)\) by 1 on the left boundary and
\(K^{-1/2}\) on the right. The three-lines theorem gives (8).
All matrices are finite and bounded on the closed strip.

This is the point at which the monomial hypothesis is essential. For
general quantum codewords, taking an entrywise absolute value does not
produce another admissible GHZ encoding with the same T. The negative
complex-power results in `../RATIONAL_FILTER_NO_GO.md` therefore do not
contradict (8), and (8) must not be extended to arbitrary bases without
another argument.

### 2.3 Extracting mixed-order and Shannon entropies

Use the dual exponent \(q=2/(1+t)\) in Hölder's inequality:

\[
 \begin{aligned}
 (K/D)^t\operatorname{Tr}\rho_W^{1+t}
 &=\langle\Gamma,T^t\Gamma\rangle\\
 &=\operatorname{Tr}X^*F(t)\\
 &\le\|X\|_{2/(1+t)}K^{-t/2}.
 \end{aligned}
 \tag{9}
\]

Since

\[
 \log_2\|X\|_{2/(1+t)}=\frac t2S_{1/(1+t)}(L),
\]

the logarithm of (9), divided by t/2, gives (3) at
\(\alpha=1+t\). Continuity at t=0 proves (4). Equivalently, the
right derivative of the logarithm in (8) at zero is
\(\log(K/D)-S(W)\ln2-\tfrac12S(L)\ln2\), with natural logs in
that derivative. The \(K/D\) normalization produces exactly the
\(3\log K-2\log D\) correction.

### 2.4 Sharpness, including asymptotically full targets

The full Latin encoding

\[
 a_{r,s}=|r,s\rangle,
 \quad b_{r,s}=|s,r+s\rangle,
 \quad c_{r,s}=|r+s,r\rangle
\]

(addition modulo D) has flat L spectrum of rank D² and flat W spectrum
of rank D. It saturates (3) for every allowed order.

At K=D, take

\[
 a_i=|i,0\rangle,\qquad b_i=|i,0\rangle,
 \qquad c_i=|0,i\rangle.
\]

Here W is pure and L is flat of rank D, so (3) is again an equality.
Tensoring this example at dimension \(D_2\) with the full Latin example
at dimension \(D_1\) gives

\[
 D=D_1D_2,\qquad K=D_1^2D_2,
\]

and equality in (3) for every \(1\le\alpha\le2\). This proves the
sharpness of the correction already identified in
`../CQ_ENTROPY_BRIDGE.md`. Taking
\(\log D_2=o(\log D)\) gives asymptotically full-rate examples.

## 3. Coherent mode sharing: exact nonflat Shannon equality

Let \(D=hd\), with \(h,d\ge2\), and choose an integer k with
\(0<k<h\). Write

\[
 r=(a,x),\quad s=(b,y),\quad
 a,b\in\mathbb Z_h,\quad x,y\in\mathbb Z_d,
 \quad w=a+b\pmod h.
\]

Choose any k flag values w to be in the Latin mode; the remaining h−k
values are in the split mode. Set

\[
 \begin{aligned}
 a_{r,s}&=|r\rangle_{A_r}|s\rangle_{A_s},\\
 b_{r,s}&=|s\rangle_{B_s}|f(r,s)\rangle_{B_q},\\
 c_{r,s}&=|g(r,s)\rangle_{C_p}|r\rangle_{C_r},
 \end{aligned}
 \tag{10}
\]

where

\[
 (f(r,s),g(r,s))=
 \begin{cases}
 ((w,x),(w,y)),&w\text{ in split mode},\\
 ((w,x+y),(w,x+y)),&w\text{ in Latin mode}.
 \end{cases}
 \tag{11}
\]

Internal addition is modulo d. For every fixed s, r↦f(r,s) is a
permutation; for every fixed r, s↦g(r,s) is a permutation. Thus (10)
specifies three full orthonormal bases and a normalized actual
\(\mathrm{GHZ}_{D^2}\) encoding. It also belongs to the controlled
product-basis class of the previous checkpoint.

### 3.1 Exact spectra

The crossed matrix is block diagonal in (a,b), since L knows a and w,
whereas R knows b and w. A split block is an all-ones d-by-d matrix
divided by hd, with one squared singular value 1/h². A Latin block is
a permutation matrix of size d² divided by hd, with d² squared singular
values 1/(h²d²). The exact nonzero spectra are therefore

| Reduced state | Eigenvalue | Multiplicity |
|---|---:|---:|
| \(\rho_L\) | \(1/h^2\) | \(h(h-k)\) |
| \(\rho_L\) | \(1/(h^2d^2)\) | \(hkd^2\) |
| \(\rho_W\) | \(1/(hd^2)\) | \((h-k)d^2\) |
| \(\rho_W\) | \(1/(hd)\) | \(kd\) |

The W marginal is diagonal. For a split flag each W value has h
preimages among the labels; for a Latin flag it has hd preimages.
Let \(\lambda=k/h\). Directly,

\[
 S(L)=2\log_2h+2\lambda\log_2d,
 \qquad
 S(W)=\log_2h+(2-\lambda)\log_2d.
 \tag{12}
\]

Consequently

\[
 S(L)+2S(W)=4\log_2D.
 \tag{13}
\]

The two other helper pairs, \(U=A_rC_r\) and \(V=A_sB_s\), are both
flat of rank D. Their Rényi entropies equal \(\log_2D\) at every
order. Thus the counterexamples below already retain this extra
structure on U and V.

### 3.2 Failure of every same-order Rényi strengthening

Both spectra in (12) are nonflat whenever d>1 and 0<k<h. Rényi entropy
strictly decreases from Shannon entropy on a nonflat finite spectrum.
Therefore, for **every** fixed \(\alpha>1\), including infinity,

\[
 \boxed{S_\alpha(L)+2S_\alpha(W)<4\log_2D.}
 \tag{14}
\]

The smallest member has h=d=2, k=1, D=4 and K=16. Its spectra are

\[
 \rho_L:\quad (1/4)^{\times2},\ (1/16)^{\times8},
 \qquad
 \rho_W:\quad (1/4)^{\times2},\ (1/8)^{\times4}.
\]

Thus \(S(L)=3\), \(S(W)=5/2\), and the Shannon sum is 8 bits.
The exact collision-entropy certificate is

\[
 \operatorname{Tr}\rho_L^2=\frac5{32},\quad
 \operatorname{Tr}\rho_W^2=\frac3{16},\quad
 D^4\operatorname{Tr}\rho_L^2(\operatorname{Tr}\rho_W^2)^2
 =\frac{45}{32}>1.
 \tag{15}
\]

The Rényi-2 slack equals \(-\log_2(45/32)\), approximately
−0.491853 bits. This is an exact construction, not a local optimization
result.

### 3.3 The defect can be extensive

For general order, the exact moments are

\[
 \begin{aligned}
 \operatorname{Tr}\rho_L^\alpha
 &=h^{2-2\alpha}
   [(1-\lambda)+\lambda d^{2(1-\alpha)}],\\
 \operatorname{Tr}\rho_W^\alpha
 &=h^{1-\alpha}
   [(1-\lambda)d^{2(1-\alpha)}+\lambda d^{1-\alpha}].
 \end{aligned}
 \tag{16}
\]

At fixed h,k and fixed \(\alpha>1\), as d grows,

\[
 S_\alpha(L)+2S_\alpha(W)-4\log_2D
 =-2\log_2d
 -\frac{\log_2(1-\lambda)+2\log_2\lambda}{\alpha-1}
 +o(1).
 \tag{17}
\]

For min entropy the slack is exactly \(-2\log_2d\). Taking
h=2 and \(d=2^{2n-1}\) puts the examples on the physical dimension
sequence \(D=4^n\). The failure is therefore not a finite additive
error that vanishes per network copy.

This is a sequence of different dimension-growing encodings. It should
not be confused with many independent copies of one fixed state.

### 3.4 Fixed-error smoothing does not repair same-order min entropy

Define the normalized trace-distance smoothing

\[
 H_{\min}^{\delta}(\rho)=
 \sup_{\substack{\sigma\ge0,\ \operatorname{Tr}\sigma=1\\
       \frac12\|\rho-\sigma\|_1\le\delta}}
       -\log_2\|\sigma\|_\infty.
\]

Fix \(0\le\delta<\min\{\lambda,1-\lambda\}\). The large-eigenvalue
L subspace has rank \(h^2(1-\lambda)\) and mass \(1-\lambda\).
Any allowed σ still puts at least \(1-\lambda-\delta\) mass there.
Its maximum eigenvalue is at least the mass divided by that rank.
Similarly, the large-eigenvalue W subspace has rank \(h\lambda d\)
and mass λ. Hence

\[
 \begin{aligned}
 H_{\min}^{\delta}(L)
 &\le2\log_2h+
   \log_2\frac{1-\lambda}{1-\lambda-\delta},\\
 H_{\min}^{\delta}(W)
 &\le\log_2h+\log_2d+
   \log_2\frac{\lambda}{\lambda-\delta}.
 \end{aligned}
 \tag{18}
\]

Their weighted sum is at most
\(4\log_2h+2\log_2d+O_{\lambda,\delta}(1)\), while the proposed
right side is \(4\log_2h+4\log_2d\). Thus bounded smoothing at such
an error does not remove the extensive defect. The same upper bounds
hold for normalized purified-distance smoothing, whose allowed set is
contained in the trace-distance ball used here. No claim is made about
an arbitrary change of order or a different operational smoothing task.

## 4. The valid asymmetric inequalities for arbitrary quantum bases

**Theorem 2.** For arbitrary orthonormal local codeword families and every
integer j≥1,

\[
 \boxed{
 S_{1/2}(L)+2jS_{j+1}(W)
 \ge(2j+1)\log_2K-2j\log_2D.}
 \tag{19}
\]

**Proof.** By (2) and trace/operator-norm Hölder duality,

\[
 \begin{aligned}
 (K/D)^j\operatorname{Tr}\rho_W^{j+1}
 &=\operatorname{Tr}X^*\mathcal M(T^j\Gamma)\\
 &\le K^{-1/2}\|X\|_1.
 \end{aligned}
\]

Use \(2\log_2\|X\|_1=S_{1/2}(L)\) and
\(\log_2\operatorname{Tr}\rho_W^{j+1}=-jS_{j+1}(W)\).
This gives (19). □

For j=1, (19) is

\[
 S_{1/2}(L)+2S_2(W)\ge3\log_2K-2\log_2D.
 \tag{20}
\]

Both the full Latin and K=D examples in Section 2.4 saturate (19)
for every j, as do their tensor products. The full split encoding
\(a_{r,s}=|r,s\rangle\), \(b_{r,s}=|s,r\rangle\),
\(c_{r,s}=|s,r\rangle\) has \(S_\alpha(L)=0\) and
\(S_\alpha(W)=2\log_2D\). It saturates (20), while the slack in
(19) is \(2(j-1)\log_2D\).

The nonflat mode-sharing family also saturates (20), since

\[
 \|X\|_1=(h-k)+kd,
 \qquad
 \operatorname{Tr}\rho_W^2=
 \frac{(h-k)+kd}{h^2d^2}.
 \tag{21}
\]

Consequently (20) cannot be interpreted as a same-order collision
inequality. Nor does it imply the Shannon inequality by Rényi
monotonicity: its L entropy lies above Shannon, whereas its W entropy
lies below Shannon. These two changes have opposing directions.

### 4.1 A necessary order condition

The mode-sharing family supplies a useful boundary for a prospective
mixed-order full-size inequality
\(S_\beta(L)+2S_\alpha(W)\ge4\log_2D\), with
\(0<\beta<1<\alpha\). At fixed h,k and d→∞ its slack tends to

\[
 \log_2\lambda
 \left[\frac1{1-\beta}-\frac2{\alpha-1}\right].
\]

Since \(\log_2\lambda<0\), a necessary condition is

\[
 \alpha+2\beta\le3.
 \tag{22}
\]

This is only a necessary condition, not a sufficiency claim. The
monomial family of orders \(\beta=1/\alpha\), \(1\le\alpha\le2\),
and the arbitrary-state endpoint \((\beta,\alpha)=(1/2,2)\) obey it.

## 5. A sharp overlap theorem under the two helper ranks

**Theorem 3.** Let Γ be any monomial GHZ encoding as in Theorem 1.
Let φ be any normalized six-port vector whose Schmidt rank is at most
D across W versus its complement and at most χ across L:R. Then

\[
 \boxed{
 |\langle\phi,\Gamma\rangle|^2
 \le\frac{D^2}{K}\left(\frac\chi{D^2}\right)^{1/3}.}
 \tag{23}
\]

The right side may exceed one, in which case the normalized-state
bound one is stronger. No assumption that φ is physically realizable
by the helpers is needed for this upper bound.

### 5.1 Clipped linear filter proof

For any τ>0, define

\[
 f_\tau(t)=\min\{t/\tau,1\},\qquad
 g_\tau(t)=(1-t/\tau)_+.
\]

They sum to one on the support of Γ. The entrywise argument from
Section 2 and the first-power bound give

\[
 \begin{aligned}
 |\mathcal M(f_\tau(T)\Gamma)|_{\rm entrywise}
 &\le\tau^{-1}\mathcal M(T\Gamma_{\rm abs}),\\
 \|\mathcal M(f_\tau(T)\Gamma)\|_\infty
 &\le(\tau\sqrt K)^{-1}.
 \end{aligned}
 \tag{24}
\]

As \(\|\mathcal M(\phi)\|_1\le\sqrt\chi\), the f term in the
overlap is at most \(\sqrt{\chi/K}/\tau\).

Let P be the W-support projector of φ, with rank at most D. Using
\(\rho_W=(D/K)T\) and the elementary maximum
\(\max_{t\ge0}t(1-t/\tau)_+^2=4\tau/27\), the other term obeys

\[
 \begin{aligned}
 |\langle\phi,g_\tau(T)\Gamma\rangle|^2
 &\le\operatorname{Tr}\!\left[P g_\tau(T)^2\rho_W\right]\\
 &\le\frac{4D^2\tau}{27K}.
 \end{aligned}
 \tag{25}
\]

Write \(\xi=D^2/K\), \(r=\chi/D^2\). The triangle inequality gives

\[
 |\langle\phi,\Gamma\rangle|
 \le\frac2{3\sqrt3}\sqrt{\xi\tau}
       +\frac{\sqrt{\xi r}}\tau.
\]

At \(\tau=3r^{1/3}\), these terms are respectively
\((2/3)\sqrt\xi\,r^{1/6}\) and
\((1/3)\sqrt\xi\,r^{1/6}\). Squaring proves (23). This argument
uses positivity specific to the monomial subclass. It does not repair
the rejected arbitrary-encoding rational-filter estimate.

### 5.2 Exact attainment in the rank relaxation

Choose positive integers \(D_1,D_2\) with \(D_2\mid D_1\), and
let \(D=D_1D_2\). Take Γ to be the tensor product of the full Latin
encoding on \(D_1\) and the full split encoding on \(D_2\). In labels
\(r=(r_1,r_2)\), \(s=(s_1,s_2)\), its codewords are

\[
 \begin{aligned}
 a_{r,s}&=|r\rangle|s\rangle,\\
 b_{r,s}&=|s\rangle|(r_1+s_1,r_2)\rangle,\\
 c_{r,s}&=|(r_1+s_1,s_2)\rangle|r\rangle.
 \end{aligned}
\]

Choose a subset J of \(\mathbb Z_{D_1}\) with
\(|J|=D_1/D_2\). Define φ by retaining only labels for which
\(r_1+s_1\in J\), then normalizing. This retains a fraction
\(1/D_2\) of all labels, so

\[
 |\langle\phi,\Gamma\rangle|^2=1/D_2.
\]

The W marginal of φ is flat on
\(|J|D_2^2=D\) basis vectors. Its U and V marginals are also flat
of rank D: every r and every s occurs equally often after restricting
\(r_1+s_1\) to J, and the complementary coordinates distinguish all
retained labels, so these pair marginals are diagonal. Across L:R, its Latin component has
\(D_1|J|=D_1^2/D_2\) flat Schmidt coefficients, while its split
component has rank one. Thus

\[
 \operatorname{rank}_U\phi=
 \operatorname{rank}_V\phi=
 \operatorname{rank}_W\phi=D,\qquad
 \operatorname{rank}_{L:R}\phi=\chi=D_1^2/D_2,
\]

and

\[
 (\chi/D^2)^{1/3}=1/D_2.
\]

This attains (23) at K=D², including its constant, while satisfying
all three pair-rank constraints as well as the crossed-rank constraint.
It establishes sharpness within that rank relaxation; it does not
establish that this φ is obtainable from the actual helper network.

For the seven-site dimensions \(D=4^n\), \(\chi=2^{3n}\), take
\(D_1=2^{5n/3}\), \(D_2=2^{n/3}\) when n is a multiple of three.
The exact squared overlap is \(2^{-n/3}\).

### 5.3 Operational meaning and limitation

For every monomial comparison Γ, (23) gives

\[
 |\langle\phi,\Gamma\rangle|^2
 \le2^{4n-\log_2K}\,2^{-n/3}
\]

on the physical dimension sequence. In particular it decays
exponentially when \(\log_2K=4n-o(n)\).
The companion `OPERATIONAL_BRIDGE.md` examines the additional branch
normalization and terminal-map restrictions needed to turn such a
comparison-state bound into a protocol theorem. General terminal
contractions can rotate the comparison state outside the monomial
class, so (23) alone is not an unrestricted-capacity converse.

## 6. Reproducible checks and their limits

Run the exact checker from the repository root:

```bash
python research/seven-site-reliable-closure/continuation/adversary_mode_sharing_check.py
```

The standard-library script constructs the actual six-coordinate
codewords and verifies all three local orthonormality conditions. It
certifies the crossed matrix's complete-bipartite or matching blocks,
their disjoint row and column supports, the diagonal W/U/V marginals,
the exact spectral multiplicities, the exact Shannon coefficient
identity, and the rational purity product. Ten cases, including D=4,
6 and 16 and both unmixed endpoints, pass. Its JSON output is
`adversary_mode_sharing_check.json`. Floating-point logarithms appear
only in supplemental readable entropy summaries; the structural and
purity checks use integers and `fractions.Fraction`. Five further cases
verify exact attainment of the helper-overlap bound, including the
physical n=3 case D=64, χ=512. They certify all U/V/W ranks, the crossed
rank through disjoint all-ones blocks, and the exact overlap identity.

Before finding the construction, a finite targeted search perturbed
the full Latin and split families at D=2,3,4, six starts per dimension,
and minimized the same-order collision-entropy sum. None of those
18 trajectories found a negative slack. The script and output are
`adversary_renyi_search.py` and `adversary_renyi_search.json`. The exact
counterexample shows why that negative search was not evidence of a
global inequality. No additional generic random sweep is needed to
certify (14).

## 7. Consequences for the seven-site project

The positive result settles the smaller-target correction for all
monomial codeword families and identifies precisely why interpolation
works there: imaginary powers only change scalar coordinate phases,
and entrywise absolute values preserve an admissible positive encoding.
The negative result rules out the most direct same-order Rényi and
smooth-min replacements, even inside the controlled classical-basis
subclass and even with flat U and V helper marginals.

The unresolved step is a genuinely quantum extension, or another
quantity that controls reliable protocol branches without replacing
the actual compatible structure by entropy-cone constraints. A bound
on a comparison state Γ alone must also be transferred through the
allowed terminal contractions and high-fidelity approximation. Neither
an unrestricted transfer nor a permanent unrestricted rate gap is
established by this note. The monomial helper overlap, in contrast,
is now bounded sharply and decays exponentially at asymptotically full
target size.
