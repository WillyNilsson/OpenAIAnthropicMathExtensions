# A sharp interaction bound for canonical mutual-information fluctuations

13 December 2026. Research direction: Willy Nilsson. Mathematical development and writing: ChatGPT. This is a complete written argument using established operator Jensen and BMV theorems. It has been independently checked by separate AI analyses, but is not a new Lean theorem and has not received independent human review. Priority is unestablished.

## 1. Statement

Let \(\rho_{AC}\) be a faithful state on finite-dimensional systems, and let
\(\tau=\tau_A\otimes\tau_C\) be any faithful product state. Put
\[
E=\log\rho-\log\tau,\qquad
a=\lambda_{\min}(E),\quad b=\lambda_{\max}(E),\quad \delta=b-a.
\]
Let the comparison state be the product of the **actual marginals**,
\[
\sigma=\rho_A\otimes\rho_C,\quad
K=\log\rho-\log\sigma,\quad I=\operatorname{Tr}\rho K=I(A:C)_\rho.
\]
All logarithms are natural. Define the canonical raw second moment and its centered variance by
\[
Q_{\mathrm{can}}
 =\int_0^1\operatorname{Tr}(\rho^tK\rho^{1-t}K)\,dt,\qquad
V_{\mathrm{can}}=Q_{\mathrm{can}}-I^2.
\]
The usual information variance is
\[
V_{\mathrm{ord}}=\operatorname{Tr}\rho(K-I\mathbf1)^2.
\]

**Theorem.** With
\[
\kappa(x)=\frac{x^2}{x-1+e^{-x}}\quad(x>0),\qquad \kappa(0)=2,
\]
one has
\[
\boxed{Q_{\mathrm{can}}\le\kappa(2\delta)I,\qquad
V_{\mathrm{can}}\le\kappa(2\delta)I-I^2.}
\tag{1}
\]
The coefficient \(\kappa(2\delta)\) is optimal uniformly over finite dimensions for every \(\delta>0\). No commutation of \(\rho\) with \(\tau\), or of \(K\) with \(\rho\), is assumed.

The theorem bounds a canonical covariance, rather than the ordinary spectral variance of a measurement of \(K\). The latter can have unbounded ratio to \(I\) at fixed interaction width.

## 2. A one-sided marginal logarithm inequality

**Lemma.** For faithful \(\rho_{AC}\) and product \(\tau_A\otimes\tau_C\),
\[
\log\rho_A
\ \ge\
\log\tau_A+
\operatorname{Tr}_C[(\mathbf1_A\otimes\tau_C)
(\log\rho-\log\tau_A-\log\tau_C)].
\tag{2}
\]
In particular, \(E\ge a\mathbf1\) implies
\[
\log\rho_A\ge\log\tau_A+a\mathbf1_A.
\tag{3}
\]
The analogous statement holds for \(C\).

**Proof.** Diagonalize \(\tau_C=\sum_jp_j|j\rangle\langle j|\), where \(p_j>0\) and \(\sum_jp_j=1\). Let \(J_jx=x\otimes|j\rangle\), an isometry, and put \(X_j=J_j^*\rho J_j>0\). Then \(\rho_A=\sum_jX_j\). Operator concavity of the logarithm and its compression Jensen inequality give, in order,
\[
\begin{aligned}
\log\rho_A
&=\log\left(\sum_jp_j\frac{X_j}{p_j}\right)\\
&\ge\sum_jp_j\log(X_j/p_j)\\
&=\sum_jp_j\log X_j-\sum_jp_j\log p_j\,\mathbf1_A\\
&\ge\sum_jp_jJ_j^*(\log\rho)J_j
     -\sum_jp_j\log p_j\,\mathbf1_A\\
&=\log\tau_A+\sum_jp_jJ_j^*EJ_j.
\end{aligned}
\]
The last sum is the weighted partial trace in (2), a positive unital map applied to \(E\). This proves both statements.

The operator Jensen inequalities used here are standard; a primary reference is Hansen and Pedersen [1]. The proof does not exponentiate a Loewner inequality, and does not assume that the exponential is operator monotone.

## 3. Bounding the actual mutual-information operator from above

Normalization implies \(a\le0\le b\). For example,
\[
\operatorname{Tr}\tau E=-D(\tau\Vert\rho)\le0,\qquad
\operatorname{Tr}\rho E=D(\rho\Vert\tau)\ge0,
\]
and expectations lie between the extreme eigenvalues of \(E\).

Applying (3) to both marginals gives
\[
\begin{aligned}
K
&=\log\rho-\log\rho_A-\log\rho_C\\
&\le \log\tau+E-\log\tau_A-\log\tau_C-2a\mathbf1\\
&=E-2a\mathbf1
 \le(b-2a)\mathbf1
 \le2(b-a)\mathbf1=2\delta\mathbf1.
\end{aligned}
\tag{4}
\]
Only the last inequality uses \(b\ge0\). Equation (4) is a one-sided bound. The negative spectrum of \(K\) can be arbitrarily large in magnitude; consequently it does not give a dimension-independent bound on \(\operatorname{osc}K\).

A stronger state-dependent version of (1) is obtained by replacing \(2\delta\) with \(b-2a\), or with the actual \(\lambda_{\max}K\). The uniform coefficient in (1) is nevertheless optimal.

## 4. The canonical transfer, and its external dependency

For completeness the transfer used in the main manuscript is reproduced here. This step uses Stahl's BMV theorem and its bounded support representation [2]; it is not an elementary consequence of the operator bound \(K\le2\delta\).

For faithful normalized \(\rho,\sigma\), let \(K=\log\rho-\log\sigma\), \(m=\lambda_{\min}K\), and \(M=\lambda_{\max}K\). The BMV representation gives a positive measure \(\mu\) supported on \([m,M]\) such that
\[
Z(t)=\operatorname{Tr}\exp(\log\sigma+tK)
=\int e^{tu}\,d\mu(u),\qquad t\ge0.
\tag{5}
\]
Indeed, apply BMV to \(M\mathbf1-K\ge0\), multiply its Laplace transform by \(e^{tM}\), and shift the representing variable.

Because \(Z(0)=Z(1)=1\), \(dP(u)=e^u\,d\mu(u)\) is a probability law satisfying
\[
\mathbb E_Pe^{-U}=1,\qquad \mathbb E_P U=Z'(1)=I.
\]
The Duhamel derivative formula gives
\[
\mathbb E_P U^2=Z''(1)
=\int_0^1\operatorname{Tr}(\rho^tK\rho^{1-t}K)\,dt
=Q_{\mathrm{can}}.
\tag{6}
\]
Its bounded support justifies differentiation. For every \(u\le R\), \(R\ge0\),
\[
u^2\le\kappa(R)(e^{-u}-1+u).
\]
Average this inequality with \(R=2\delta\), using (4) and the exponential normalization. It yields (1). When \(\delta=0\), normalization gives \(E=0\), \(\rho=\tau\), and \(K=0\), so the conclusion is also immediate at the endpoint.

The BMV law in (5) is **not** the Nussbaum–Szkoła law. The latter reproduces the ordinary second moment and may have large atoms despite (4). This distinction is essential to the theorem.

The main theory's written argument in MAIN_RESULT.md, section 4.1, already establishes this generic BMV transfer. Its audited Canonical.form_eq_spectral theorem establishes the actual-matrix logarithmic-mean representation used to interpret the resulting covariance. The BMV transfer itself remains a written dependency, not an audited Lean result in the inspected source snapshot.

## 5. Gibbs consequence

Let
\[
H=H_A+H_C+W,\qquad
\rho=\frac{e^{-\beta H}}{\operatorname{Tr}e^{-\beta H}},\quad\beta>0,
\]
and take \(\tau=\tau_A\otimes\tau_C\) to be the Gibbs state of \(H_A+H_C\). Then
\[
\log\rho-\log\tau=-\beta W+c\mathbf1
\]
for a scalar \(c\). Thus \(\delta=\beta\operatorname{osc}W\), and
\[
\boxed{V_{\mathrm{can}}(A:C)_\rho
\le
\kappa(2\beta\operatorname{osc}W)\,I(A:C)_\rho
-I(A:C)_\rho^2.}
\tag{7}
\]
No restriction is placed on either local energy width, and \([H_A+H_C,W]\) may be nonzero. The decomposition \(H=H_A+H_C+W\) is part of the specified physical data; the statement is valid for each such decomposition.

This conclusion complements the separate ordinary-variance theorem under exact energy conservation. It is not a preparation-cost or work-extraction theorem.

## 6. Sharpness

Fix \(\delta>0\), set \(r=e^\delta\), and let \(A,C\) each have alphabet \(\{0,\ldots,k\}\). Assign positive weights
\[
w_{ij}=
\begin{cases}
r,&i=j=0\ \text{or}\ (i>0,\ j>0),\\
1,&\text{exactly one of }i,j\text{ equals }0,
\end{cases}
\qquad
p_{ij}=\frac{w_{ij}}{rk^2+2k+r}.
\tag{8}
\]
Take \(\rho\) diagonal with these probabilities and \(\tau\) uniform product. Then \(\operatorname{osc}(\log\rho-\log\tau)=\delta\). The actual marginals define \(K\), and \([\rho,K]=0\), so \(Q_{\mathrm{can}}=Q_{\mathrm{ord}}\) and \(V_{\mathrm{can}}=V_{\mathrm{ord}}\).

The existing exact three-class calculation for these tables gives
\[
k^2 I_k\longrightarrow2\delta-1+e^{-2\delta},\qquad
k^2 Q_{\mathrm{can},k}\longrightarrow4\delta^2.
\]
Hence \(Q_{\mathrm{can},k}/I_k\) and \(V_{\mathrm{can},k}/I_k\) converge to \(\kappa(2\delta)\). This proves optimality. For the Gibbs formulation, take zero local Hamiltonians and \(W_{ij}=-\delta/\beta\) on the \(r\)-weighted cells and zero elsewhere. Its specified interaction width is exactly \(\delta/\beta\).

Sharpness is a supremum over growing dimensions with \(I_k\to0\); no positive-information equality state at a fixed dimension is asserted.

## 7. A valid conditional extension with classical B

Suppose \(B\) is a classical register and
\[
\rho_{ABC}=\bigoplus_b p_b\,\rho^b_{AC},
\]
with \(p_b>0\) and each \(\rho^b_{AC}\) faithful. Suppose for each \(b\) there is a faithful product reference \(\tau_A^b\otimes\tau_C^b\) such that
\[
\operatorname{osc}(\log\rho^b_{AC}-\log\tau_A^b-\log\tau_C^b)
\le\delta_*.
\]
The actual conditional-information operator is \(K=\bigoplus_bK_b\), where
\(K_b=\log\rho^b-\log\rho_A^b-\log\rho_C^b\). Consequently
\[
I=\sum_b p_b I_b,\qquad
Q_{\mathrm{can}}=\sum_b p_b Q_{\mathrm{can},b}.
\]
Applying (1) in each block yields
\[
Q_{\mathrm{can}}\le\kappa(2\delta_*)I,\qquad
V_{\mathrm{can}}\le\kappa(2\delta_*)I-I^2.
\tag{9}
\]
The between-block fluctuation of \(I_b\) is included: in centered form,
\[
V_{\mathrm{can}}=\sum_b p_bV_{\mathrm{can},b}
+\operatorname{Var}_{p}(I_b).
\]
Thus it must not be discarded when combining conditional bounds.

In particular, (9) holds for a block-diagonal Gibbs Hamiltonian
\(H_b=H_A(b)+H_C(b)+W_b\), with arbitrary local backgrounds and
\(\delta_*=\beta\sup_b\operatorname{osc}W_b\). The endpoints can remain quantum and noncommuting within every block.

No extension of this argument to a fully quantum conditioning register is asserted. For general quantum \(B\), the CMI operator includes \(+\log\rho_B\), whose upper bound is not supplied by (2). The distinct energy-conserving theorem does control that general case through common spectral sectors.

## 8. The two-qubit model shows the precise distinction

For fixed \(\beta,g>0\), let
\[
H_L=L(n_A+n_C)+g(|00\rangle\langle11|+|11\rangle\langle00|).
\]
The ordinary variance satisfies \(V_{\mathrm{ord}}/I\sim4\log L\), even though \(\operatorname{osc}W=2g\). Here is an exact canonical decomposition.

Write
\[
r=\sqrt{L^2+g^2},\quad
\lambda=(1-L/r)/2,\quad s=e^{-\beta r},\qquad
(q_g,q_e,q_o,q_o)=\frac{(1,s^2,s,s)}{(1+s)^2},
\]
\[
p=\frac{\lambda+(1-\lambda)s}{1+s},\quad
\ell_0=\log(1-p),\quad\ell_1=\log p,
\]
and
\[
d_g=\log q_g-2[(1-\lambda)\ell_0+\lambda\ell_1],\quad
d_e=\log q_e-2[\lambda\ell_0+(1-\lambda)\ell_1],\quad
d_o=\log q_o-\ell_0-\ell_1.
\]
Define
\[
v_{\mathrm{diag}}
=q_g(d_g-I)^2+q_e(d_e-I)^2+2q_o(d_o-I)^2,
\]
\[
v_{\mathrm{off}}
=(q_g+q_e)\,4\lambda(1-\lambda)(\ell_0-\ell_1)^2.
\]
Then exactly
\[
V_{\mathrm{ord}}=v_{\mathrm{diag}}+v_{\mathrm{off}},\qquad
V_{\mathrm{can}}
=v_{\mathrm{diag}}+
\frac{\tanh(\beta r)}{\beta r}\,v_{\mathrm{off}}.
\tag{10}
\]
Only the ground/excited even-sector off-diagonal matrix entry contributes. Its logarithmic-mean to arithmetic-mean ratio is
\(2(q_g-q_e)/[(q_g+q_e)\log(q_g/q_e)]
=\tanh(\beta r)/(\beta r)\).
This is a direct specialization of the main theory's audited canonical spectral formula.

As \(L\to\infty\), \(v_{\mathrm{diag}}\) is exponentially small, while
\(v_{\mathrm{off}}\sim4\lambda\log^2(1/\lambda)\) and
\(I\sim2\lambda\log(1/\lambda)\). Therefore
\[
\frac{V_{\mathrm{can}}}{V_{\mathrm{ord}}}\sim\frac1{\beta L},\qquad
\frac{V_{\mathrm{can}}}{I}\sim\frac{4\log L}{\beta L}\to0,\qquad
\frac{V_{\mathrm{ord}}-V_{\mathrm{can}}}{V_{\mathrm{ord}}}\to1.
\tag{11}
\]
The divergent ordinary-variance ratio is dominated by the established skew-information contribution.

For comparison with the main theory's resource parameters, set
\(c=-\beta L-\log Z-\ell_0-\ell_1\) and
\(u=\sqrt{(\beta L+\ell_1-\ell_0)^2+(\beta g)^2}\).
The spectrum of \(K\) is exactly \(\{c-u,c,c,c+u\}\). Thus
\(\operatorname{osc}K=2u\sim2\beta L\), while the direct interaction width remains \(2g\). The one-sided upper bound (4) is compatible with a diverging two-sided width.

## 9. Status and literature boundaries

The new step developed here is the explicit combination of the marginal Jensen bound with the existing BMV information inequality, together with the actual-marginal interaction interpretation and inherited sharpness. A focused primary-source search did not establish priority; no novelty claim follows from that search.

The ingredients are established: operator Jensen [1], the BMV representation [2], ordinary versus canonical variance and their coherence difference [3], and thermal mutual-information area bounds [4]. The two-qubit low-temperature mechanism is related to established anisotropic spin models [5]. The pure-state identity \(V(A:C)=4V(A)\) is explicit in Ramakrishnan, Tomamichel and Berta [6, Lemma IV.2]; it already implies the small-Schmidt-weight divergence of the ordinary variance-to-information ratio. The faithful Gibbs realization and sharp canonical interaction comparison are the specific statements to compare with further literature.

### Primary references

1. F. Hansen and G. K. Pedersen, *Jensen's Operator Inequality*, Bull. London Math. Soc. 35 (2003), 553–564. https://arxiv.org/abs/math/0204049
2. H. R. Stahl, *Proof of the BMV Conjecture*, Acta Mathematica 211 (2013), 255–290. https://arxiv.org/abs/1107.4875
3. J. Lambert and E. S. Sørensen, *From Classical to Quantum Information Geometry: A Guide for Physicists*, New J. Phys. 25 (2023), 081201, especially Appendix B.1. https://arxiv.org/abs/2302.13515
4. M. M. Wolf, F. Verstraete, M. B. Hastings and J. I. Cirac, *Area laws in quantum systems: mutual information and correlations*, Phys. Rev. Lett. 100 (2008), 070502, equation (3). https://arxiv.org/abs/0704.3906
5. G. Lagmago Kamta and A. F. Starace, *Anisotropy and Magnetic Field Effects on the Entanglement of a Two Qubit Heisenberg XY Chain*, Phys. Rev. Lett. 88 (2002), 107901. Author-hosted abstract: https://digitalcommons.unl.edu/physicsstarace/83/ . This audit inspected the abstract, not the full paper.
6. N. Ramakrishnan, M. Tomamichel and M. Berta, *Moderate deviation expansion for fully quantum tasks*, IEEE Trans. Inf. Theory 69 (2023), 5041–5059. https://arxiv.org/abs/2112.07167

## 10. Exact project sources

The following sources were read from the main theory checkout. Hashes identify the actual files; the checkout is under active development. Formal evidence certifies the named saved snapshot, not subsequent edits.

- Source: /workspace/scratch/4ddddc2177e3/info-unification/research/information-unification/MAIN_RESULT.md
  SHA-256: 8be0fdc16ff4043be32c95e9787c8d8bb5bde9a9e44933bb101e30b9c204d7a3.

- Source: /workspace/scratch/4ddddc2177e3/info-unification/research/information-unification/lean/InformationUnification/Canonical.lean
  SHA-256: df85bcabbed43ef376805cad8041c5ec9c249c40975b94fd046e4f69230ed4d8.

- Source: /workspace/scratch/4ddddc2177e3/info-unification/research/information-unification/evidence/hosted-ci-receipt.json
  SHA-256: ef93eed0684ad3b3fa209104b388f31892f5810c094835d32db69fa16b24b991.

- Source: /workspace/scratch/4ddddc2177e3/info-unification/research/information-unification/evidence/theorems.json
  SHA-256: b9494133fdaeadee5552d332e167aaf1ac4d65855f3775ab2b25de88494ceaad.

The saved hosted receipt names verified commit e5900af18b338b9b95fa8eee762286a640919f43 and reports strict compilation, compiled axiom audit, and fresh kernel replay. The actual compiled declarations Canonical.form_eq_spectral and Canonical.relativeVariance_bounds depend only on the standard Lean axioms. The BMV finite-contrast information step is explicitly written, so this new interaction theorem has no implied formal certification.

The full interface snapshot and theorem statements are recorded in interface_snapshot.json and RESEARCH_INTERFACE.md in this directory.
