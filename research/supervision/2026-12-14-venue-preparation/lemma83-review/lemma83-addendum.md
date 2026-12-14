# Focused addendum: Lemma 83 and the centered insertion step

**Source:** ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3, observation.tex.  
**Review type:** bounded additional AI mathematical review and independent finite diagnostics.  
**Relationship:** supplements the original flagship audit; does not replace or edit it.

## Finding

**The suspected noncommutativity problem does not occur in the reviewed step.** An exact weighted monomial identity establishes the \(\|\dot\psi\|^2\) bound with the correct \(K^*K\) ordering, without assuming that \(R\) commutes with \(K\). It also explains why disjoint word supports have exactly zero centered covariance although the global state \(\Omega\) is correlated.

The same identity, applied to two-slot side operators, validates the covariance estimate in the centered insertion extension used by Theorem 84. The finite inverse remainders have the stated asymptotic scales, and the prescribed weak-bit path has a uniform derivative bound. No counterexample or additional commutation assumption was found.

This narrows the original audit's O3 review concern: the weighted covariance, disjoint-support cancellation and centered order-two insertion mechanism now have an explicit independent derivation. It does not certify all of Theorem 84, the general higher-order Lemma 80, or the two-way channel construction.

## 1. Exact identity behind the weighted bound

Use the manuscript's notation
\[
 R_m=R^{\otimes m},\quad
 D(\alpha)=\alpha\otimes U_\alpha,\quad
 \Omega=\sum_{\delta\in S_m}L^{-|\delta|}D(\delta)(1\otimes R_m),
\]
where \(\operatorname{tr}R=1\) and \(\tau\) on the regular algebra extracts the identity coefficient. Write \(\mathbb E_\Omega A=(\tau\otimes\operatorname{tr})(A\Omega)\).

For **arbitrary side operators** \(V,W\), with no commutation assumption on them,
\[
 \boxed{
 \mathbb E_\Omega\!\left[(V D(\alpha))^*
                              (W D(\beta))\right]
 =L^{-|\alpha^{-1}\beta|}
      \operatorname{tr}(R_m V^*W).
 }\tag{1}
\]
Also
\[
 \mathbb E_\Omega[V D(\alpha)]
 =L^{-|\alpha|}\operatorname{tr}(R_m V). \tag{2}
\]

To prove (1), the regular trace selects exactly
\(\delta=\beta^{-1}\alpha\). The remaining side trace is
\[
 \operatorname{tr}
 \left(U_\alpha^*V^*W U_\beta U_{\beta^{-1}\alpha}R_m\right)
 =
 \operatorname{tr}(U_\alpha^*V^*W U_\alpha R_m)
 =
 \operatorname{tr}(V^*W R_m).
\]
The last equality uses only \(U_\alpha R_m U_\alpha^*=R_m\), which holds because every tensor factor is the same \(R\). It never moves \(R\) through \(V\), \(W\) or \(K\). Formula (2) follows by selecting \(\delta=\alpha^{-1}\).

For Lemma 83, every monomial of its polynomial \(P\) has the form
\(K_iD(\alpha)\) times its scalar coefficient. Put
\[
 \mu=\operatorname{tr}(RK),\qquad
 v=\operatorname{tr}(RK^*K)=\|\dot\psi\|^2.
\]
Then the side factor in (1) is exactly
\[
 \operatorname{tr}(R_mK_i^*K_j)
 =
 \begin{cases}
 v,&i=j,\\
 |\mu|^2,&i\ne j.
 \end{cases}
\]
Weighted Cauchy–Schwarz gives \(|\mu|^2\le v\). This proves the claimed two-insertion bound in [lines 13199–13209](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L13199-L13209), including singular \(R\). Replacing \(RK^*K\) by \(RKK^*\) would be invalid in general; the manuscript's argument uses the correct order.

## 2. Disjoint covariance and the connected bound

Suppose the two word graphs have disjoint vertex sets. Their marked slots differ, their side traces factor in \(R_m\), and their permutation lengths add:
\[
 |\alpha^{-1}\beta|=|\alpha|+|\beta|.
\]
Equations (1)–(2) therefore give **exactly zero covariance**. This is the required restricted factorization for disjointly supported words; it is not an assertion that \(\Omega\) is a product state.

For an intersecting pair, let \(t_1,t_2\) count the extra transpositions from the finite inverse polynomials. Each original word contains a connected \(j\)-cycle, and every extra edge touches one of its specified slots. The pair's graph is connected, uses \(v_{\rm graph}\ge j\) vertices, and has
\[
 d=2(j-1)+t_1+t_2
\]
transpositions including the two original cycles. The prefactors supply \(L^{-d}\). Equations (1)–(2), weighted Cauchy–Schwarz and
\(|\alpha^{-1}\beta|\le|\alpha|+|\beta|\)
bound its covariance in modulus by
\[
 2\|\dot\psi\|^2 L^{-d-|\alpha^{-1}\beta|}.
\]
The connected word inequality gives
\[
 d+|\alpha^{-1}\beta|\ge2(v_{\rm graph}-1).
\]
After choosing the vertices, each equality pattern costs at most
\[
 C\,\|\dot\psi\|^2
       \frac{m^{v_{\rm graph}}}{L^{2(v_{\rm graph}-1)}}
 \le
 C\,\|\dot\psi\|^2\frac{m^j}{L^{2(j-1)}}
 \quad(m\le L^2).
\]
There are finitely many patterns because \(j,H\) are fixed. These constants do not depend on the dimension, rank or conditioning of \(R\), or on \(\|K\|\).

The finite inverse remainder also has the correct weighted norm. For its first factor,
\[
 \|K_iD(\gamma)\Omega_{\bar S}^{1/2}\|_2^2
 =\operatorname{tr}(RK^*K),
\]
by the identity coefficient and permutation invariance of \(R_m\). The second factor is controlled by the manuscript's Jucys–Murphy moment estimate. Relative to the desired bound, the remainder costs
\[
 m^{j/2}(\sqrt m/L)^H
 \le C^{(j+H)/2}
 L^{(j(r-1)-H)/r}\longrightarrow0
\]
when \(m\le C L^{2-2/r}\) and \(H>j(r-1)\).

Every retained permutation moves its marked slot, so the exact pre-trace \(X\) has trace zero. The polynomial's mean is therefore bounded by that remainder. Combining its mean and centered variance with trace Cauchy–Schwarz yields the Lemma 83 scale. Bounded remaining \(L,m\) can be absorbed into the constant using the finite permutation sum and \(\|K_iR_m\|_1\le\sqrt v\). This also retains dimension independence.

## 3. Centered two-slot insertion

For the order-two insertion in [lines 13326–13347](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds/observation.tex#L13326-L13347), rewrite each monomial as
\[
 (\gamma\otimes T_\gamma)D(\beta)
   =V_\gamma D(\gamma\beta),
 \qquad V_\gamma=T_\gamma U_\gamma^{-1}.
\]
Here \(V_\gamma\) acts on the two purifying-side slots and
\(\|V_\gamma\|=\|T\|\). The full side permutation includes \(F\); \(T\) acts trivially there. The assumed self-adjointness and exchange invariance make the score self-adjoint.

Formula (1) now bounds every joint side factor by \(\|T\|^2\). Disjoint word graphs again factor exactly. No assumption \([R,T]=0\) is needed for this estimate.

After subtracting the zeroth inverse term \(K_2(T)\), every remaining monomial has at least one extra transposition. For a covariance pair with \(v'\) vertices and \(d'\) extra transpositions, the normalization contributes \(O(m^{-2})\), and the connected inequality becomes
\[
 d'+|\pi|\ge2(v'-2).
\]
If \(v'>2\), the contribution is bounded by
\((m/L^2)^{v'-2}\le m/L^2\).
If \(v'=2\), the pair has at least two extra transpositions, so its contribution is \(O(L^{-2})\). Thus, for fixed \(H\),
\[
 \operatorname{Var}_\Omega(P-K_2(T))
 \le C_H\|T\|^2\left(m/L^2+L^{-2}\right)=o(1).
\]
The source's weaker \(d'\ge1\) bound also suffices.

The exact insertion has trace zero, so its polynomial replacement has mean \(o(1)\). This fixes the centering even when \(\mathbb E K_2(T)\) diverges. Trace Cauchy–Schwarz and partial trace then give the claimed centered insertion formula. The finite inverse remainder is
\(O_H(\|T\|m(\sqrt m/L)^H)\), which vanishes for
\(H>2(r-1)\). All estimates are uniform for bounded \(T\), including the compact family \(T(s)\) used in the theorem.

## 4. Uniformity for the specified weak bit

In the report channel, \(z_i=\sigma_i-\mathbb E\sigma\), \(\sigma_i\in\{-1,1\}\). Hence \(|z_i|\le2\), \(\mathbb E z_i^2\le1\), and for \(0\le s\le1/4\),
\[
 \|\dot\psi_s\|^2
 =\sum_i\frac{p_i z_i^2}{4(1-s^2z_i^2)}
 \le\frac13.
\]
This slightly strengthens the manuscript's sufficient bound \(\|K_s\|\le2\). Integrating the \(j=2\) estimate uniformly along the path gives \(O(\epsilon m/L)\).

At the crossover \(s=uL/m\), \(u\) lies in a fixed bounded interval and \(m/L\to\infty\). The order-three derivative contribution, including \(L/m\), is
\[
 O(\sqrt m/L)=o(1).
\]
The underlying state is affine in \(s\), so its second open moment is quadratic and \(T(s)-S_i=O(s)\) uniformly. The centered score variance bound makes replacing \(T(s)\) by \(S_i\) cost \(O(s)\). Its mean is \(uv_i/\sqrt2+o(1)\), yielding the displayed derivative in Theorem 84.

This validates the reviewed path and centered-derivative steps under the stated fixed-family/fixed-\(r\) assumptions. The later global likelihood/channel conclusions still depend on the other analytic arguments identified in the original audit.

## 5. Independent diagnostics

The accompanying script constructs the actual regular and tensor permutation representations and evaluates weighted Gram matrices directly. It does not import the paper's check.py.

| Diagnostic | Coverage |
|---|---:|
| One-slot monomial Gram identities | 2,916 entries |
| Two-slot insertion Gram identities | 2,916 entries |
| Explicit disjoint-support covariances at \(m=4\) | 9 |
| \(L\) values at \(m=3\) | 1, 2, 7 |
| Side states | Ill-conditioned, rotated noncommuting, rank-deficient |

The \(L=1,2\) cases include missing physical blocks; no inverse is used. A stress example has
\(\operatorname{tr}(RK^*K)\approx2.09\) but
\(\operatorname{tr}(RKK^*)\approx10^{12}\).
The largest one-slot identity discrepancy was \(1.78\times10^{-15}\), the two-slot discrepancy \(2.23\times10^{-16}\), and disjoint covariance \(3.93\times10^{-17}\).

These finite numerical checks supplement the exact derivation above. They do not prove a universal limit theorem by enumeration.

Files: lemma83_diagnostics.py and lemma83-diagnostics.json.
