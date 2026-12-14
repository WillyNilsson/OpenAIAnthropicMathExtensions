# Classical label bounds and the coherent entropy bridge

14 December 2026. Research directed by Willy Nilsson; derivations by ChatGPT.

**Status.** The full inequality for arbitrary terminal bases remains unproved. This note proves the exact classical–quantum bounds, an absolute-small-deficit continuity statement, and the sharp coherent inequality for a controlled product-basis subclass. It also gives an actual smaller-target counterexample and a separate general-ensemble cancellation counterexample. None of these is a proof of an unrestricted reliable-capacity gap.

## 1. Actual GHZ codewords and the exact cq inequalities

Use six D-dimensional ports ordered as

\[
(A_r,A_s,B_s,B_q,C_p,C_r),
\quad L=A_rB_qC_r,\quad R=A_sB_sC_p,
\quad W=B_qC_p.
\]

Let each of the three families \(a_i\), \(b_i\), \(c_i\), \(1\le i\le K\le D^2\), be orthonormal on its recipient's two ports. Define

\[
 |\Gamma\rangle=K^{-1/2}\sum_i |a_i\rangle|b_i\rangle|c_i\rangle.
\]

On an auxiliary classical register X, define the ensemble

\[
 \omega_{XBC}=K^{-1}\sum_i |i\rangle\langle i|_X
                \otimes|b_i\rangle\langle b_i|
                \otimes|c_i\rangle\langle c_i|.
\]

Its BC marginal equals the BC marginal of Γ, because the \(a_i\) are orthonormal. Set

\[
 e_B=K^{-1}\sum_i S((b_i)_{B_q}),\qquad
 e_C=K^{-1}\sum_i S((c_i)_{C_p}),
\]

\[
 \delta=S(B_q|C_p)_\omega,\qquad
 \delta'=S(C_p|B_q)_\omega,
\]

and write \(h_R=H(X|B_sC_p)_\omega\), \(h_L=H(X|B_qC_r)_\omega\). These h's refer to the **classical label ensemble**, not directly to the entropy of Γ.

**Proposition 1.** For every K,

\[
 0\le e_B\le\delta,\qquad 0\le e_C\le\delta', \tag{1}
\]

\[
 \begin{aligned}
 h_R&=S(B_q|B_sC_p)_\omega+e_B
       \le\delta+e_B\le2\delta,\\
 h_L&=S(C_p|B_qC_r)_\omega+e_C
       \le\delta'+e_C\le2\delta'.
 \end{aligned} \tag{2}
\]

**Proof.** Conditional on X=i, the Bq and Cp states are a product, so

\[
 I(X:B_q|C_p)=S(B_q|C_p)-S(B_q|XC_p)=\delta-e_B\ge0.
\]

The symmetric equation gives \(\delta'\ge e_C\).

The full B register distinguishes X perfectly, giving \(H(X|B_sB_qC_p)=0\). The conditional mutual-information identity then gives

\[
 H(X|B_sC_p)=I(X:B_q|B_sC_p)
 =S(B_q|B_sC_p)-S(B_q|XB_sC_p).
\]

Conditioned on X, B is pure and independent of C, so the last conditional entropy is \(-e_B\). Strong subadditivity gives \(S(B_q|B_sC_p)\le S(B_q|C_p)\). This proves the first line of (2); the other is identical with B and C interchanged. □

When \(K=D^2\), completeness gives \(\rho_B=\rho_C=I/D^2\). Hence all four B/C single-port entropies equal \(d=\log_2D\), and

\[
 \delta=\delta'=S(W)-d\ge0. \tag{3}
\]

In particular \(h_L+h_R\le4(S(W)-d)\). The sharper bounds in the middle of (2) should be retained: for product B/C codewords, \(e_B=e_C=0\), and the factor four improves to two.

## 2. What follows universally without a new coherent theorem

Put \(Y_L=B_qC_r\), \(Y_R=B_sC_p\), and \(e=e_B+e_C\). Since \(b_i\otimes c_i\) are orthonormal, their equal mixture has entropy \(\log K\). Its conditional marginal entropies on either Y side average to e. Therefore

\[
 I(Y_L:Y_R)=\log K+2e-h_L-h_R.
\]

Data processing from the pure state Γ across L:R gives

\[
 S(\Gamma_L)\ge\tfrac12\log K+e-\tfrac12(h_L+h_R). \tag{4}
\]

This is a valid but insufficient general bound. At full size and \(S(W)=d\), its right side is only d. The missing factor must come from more structure than this mutual-information estimate.

### Exact endpoint

**Proposition 2.** If \(h_L=h_R=0\), then

\[
 S(\Gamma_L)=\log K+e_A+e_B+e_C,
 \qquad e_A=K^{-1}\sum_iS((a_i)_{A_r}). \tag{5}
\]

For full size, \(S(W)=d\) implies these hypotheses and \(e_B=e_C=0\). Thus

\[
                 S(\Gamma_L)=2d+e_A\ge2d. \tag{6}
\]

**Proof.** Zero conditional entropy of a classical label means the corresponding conditional density operators have mutually orthogonal supports; this is the equality condition in the entropy-of-mixture bound. Hence both YL and YR distinguish the index i by orthogonal support projectors. Tracing R eliminates cross terms between different i, and the remaining L states occupy orthogonal blocks. Entropy is therefore the Shannon label entropy plus the average within-block entropy. Each codeword is a product across A, B and C, so its within-block entropy is the sum of its three one-port entropies. Equations (1)–(3) give the full-size specialization. □

### Quantitative stability when the cq deficits are absolutely small

There is a rigorous continuity statement, but its regime is stronger than a vanishing entropy deficit **per copy**.

**Proposition 3.** Let

\[
 q=2-2^{-h_L}-2^{-h_R}\le1/8,\qquad t=\sqrt{2q}\le1/2.
\]

Then, for \(K,D\ge2\),

\[
 S(\Gamma_L)\ge\log K+e_A+e_B+e_C
       -t\log(KD^3)-h_2(t). \tag{7}
\]

Here \(h_2\) is binary entropy.

**Proof.** The optimal probability of guessing a cq label obeys
\(p_{\rm guess}(X|Y)\ge2^{-H(X|Y)}\). One way to see the inequality is to combine the operational guessing interpretation of conditional min-entropy with \(H_{\min}\le H\). Equivalently, use the discrimination SDP dual \(Q\ge K^{-1}\rho_i\), \(p_{\rm guess}=\min\operatorname{Tr}Q\), and operator monotonicity of the logarithm. This is a standard information-theoretic ingredient, not a new claim; see König, Renner and Schaffner, *The Operational Meaning of Min- and Max-Entropy*, [arXiv:0807.1338](https://arxiv.org/abs/0807.1338), Theorem 1.

Choose optimal decoding POVMs \(\{\Lambda_i\}\) on YL and \(\{M_i\}\) on YR. Apply their coherent isometries

\[
 V_L=\sum_j|j\rangle_{F_L}\sqrt{\Lambda_j},
 \qquad V_R=\sum_j|j\rangle_{F_R}\sqrt{M_j}
\]

locally across L:R. These isometries preserve the crossed entanglement entropy. Compare their output to

\[
 |\Xi\rangle=K^{-1/2}\sum_i
 |i\rangle_{F_L}|i\rangle_{F_R}|a_i\rangle|b_i\rangle|c_i\rangle.
\]

The \(a_i\) are orthogonal, so the overlap contains no cross-index terms:

\[
 \langle\Xi|(V_L\otimes V_R)|\Gamma\rangle
 =K^{-1}\sum_i\langle b_i c_i|
       \sqrt{\Lambda_i}\otimes\sqrt{M_i}|b_i c_i\rangle.
\]

For positive contractions on different sides, their square-root product dominates their product. The union bound for the two commuting correct-outcome effects therefore bounds this overlap below by one minus the sum of the two decoding errors, which is at least \(1-q\). The pure-state trace distance is at most \(\sqrt{2q}=t\).

The doubly flagged state has entropy \(\log K+e_A+e_B+e_C\) across the cut, by the same orthogonal-block calculation as (5). The enlarged left dimension is \(KD^3\). Entropy continuity bounds the entropy difference by \(t\log(KD^3-1)+h_2(t)\), which implies (7). □

Since \(q\le(\ln2)(h_L+h_R)\), this proves \(S(\Gamma_L)\ge\log K-o(\log D)\) whenever \(h_L+h_R=o(1)\). At full size, \(S(W)-d=o(1)\) suffices. It does **not** prove the same conclusion from \(S(W)-d=o(d)\): the absolute cq deficits could diverge, making (7) vacuous. This is the exact limitation relevant to a permanent-rate argument.

The coherent step here succeeds because the decoder acts on BC while the untouched, globally orthogonal A states remove cross terms. That protection is absent from the general-ensemble counterexample in Section 5.

## 3. The sharp coherent inequality for a controlled product-basis subclass

This subclass contains both standard equality examples, while allowing an arbitrary orthonormal basis at A.

For every s, let \(\{u_t^{(s)}\}_{t=1}^D\) be an orthonormal Bq basis. For every t, let \(\{v_s^{(t)}\}_{s=1}^D\) be an orthonormal Cp basis. Use

\[
 b_{s,t}=|s\rangle_{B_s}|u_t^{(s)}\rangle_{B_q},\qquad
 c_{s,t}=|v_s^{(t)}\rangle_{C_p}|t\rangle_{C_r}, \tag{8}
\]

and any orthonormal basis \(\{a_{s,t}\}\) on ArAs. Both B and C families are complete orthonormal product bases. This assumption does not include every orthonormal product basis, and does not include entangled B or C basis vectors.

**Proposition 4.** For the full-size GHZ state defined by (8),

\[
 S(\Gamma_L)\ge\log K-h_L-h_R, \tag{9}
\]

and hence

\[
                   S(\Gamma_L)+2S(W)\ge4\log D. \tag{10}
\]

**Proof.** Define

\[
 \chi_L=D^{-1}\sum_t S\!\left(D^{-1}\sum_s
        |u_t^{(s)}\rangle\langle u_t^{(s)}|\right),
\]

\[
 \chi_R=D^{-1}\sum_s S\!\left(D^{-1}\sum_t
        |v_s^{(t)}\rangle\langle v_s^{(t)}|\right).
\]

The cq marginal on YL has the orthogonal classical label t; conditional on it the remaining codeword state is the pure vector \(u_t^{(s)}\). Similarly YR has classical label s. Thus

\[
                h_L=d-\chi_L,\qquad h_R=d-\chi_R. \tag{11}
\]

Now measure Cr in its displayed basis and call the outcome T. It is uniform. Every normalized conditional global state is pure. Its reduced state on ArBq is

\[
 \sigma_t=D^{-1}\sum_s (a_{s,t})_{A_r}
                   \otimes|u_t^{(s)}\rangle\langle u_t^{(s)}|.
\]

This is separable, so its conditional entropy of Ar given Bq is nonnegative. Consequently \(D^{-1}\sum_tS(\sigma_t)\ge\chi_L\).

Let R denote the **entire** right side AsBsCp after this measurement. The cq entropy identity for the pure conditional states gives

\[
 S(\Gamma_L)=d+D^{-1}\sum_tS(\sigma_t)-H(T|R). \tag{12}
\]

Dephase Bs in its displayed basis and discard As. Data processing increases the conditional entropy of T. The resulting state is the uniform ensemble of \(|s\rangle\langle s|\otimes|v_s^{(t)}\rangle\langle v_s^{(t)}|\), so

\[
                       H(T|R)\le d-\chi_R. \tag{13}
\]

Equations (12) and (13) give \(S(\Gamma_L)\ge\chi_L+\chi_R=2d-h_L-h_R\), proving (9). In this product-basis subclass \(e_B=e_C=0\), so the sharpened cq bounds (2) give \(h_L,h_R\le S(W)-d\). This proves (10). □

A cyclic Latin-square basis \(u_t^{(s)}=|s+t\rangle\), \(v_s^{(t)}=|s+t\rangle\), together with \(a_{s,t}=|t\rangle_{A_r}|s\rangle_{A_s}\), has \(S(W)=d\), \(S(L)=2d\). The choice \(u_t^{(s)}=|t\rangle\), \(v_s^{(t)}=|s\rangle\), with the same A basis, factors into one GHZ_D on L and one on R, giving \(S(W)=2d\), \(S(L)=0\). Both saturate (10).

The proof uses the actual controlled-basis form to create uniform classical port labels. It is not a deduction from the six-port SSA relaxation alone. Extending it to arbitrary complete B/C bases remains the missing step.

## 4. An actual counterexample to the uncorrected smaller-K extension

The proposed inequality

\[
                       S(L)+2S(W)\ge2\log K \tag{14}
\]

is false for general K<D² within the exact GHZ product-codeword class.

For \(2\le K\le D\), choose

\[
 a_i=|i\rangle_{A_r}|0\rangle_{A_s},\quad
 b_i=|i\rangle_{B_s}|0\rangle_{B_q},\quad
 c_i=|0\rangle_{C_p}|i\rangle_{C_r}.
\]

All three families are orthonormal. W is pure, while Γ has K equal Schmidt coefficients across L:R. Thus \(S(W)=0\), \(S(L)=\log K\), violating (14).

Tensor this construction at dimension D2 and K2=D2 with a full Latin encoding at dimension D1. Then

\[
 D=D_1D_2,\quad K=D_1^2D_2,
\]

\[
 S(L)+2S(W)=4\log D_1+\log D_2
          =2\log K-\log(D^2/K)
          =3\log K-2\log D. \tag{15}
\]

Taking \(\log D_2=o(\log D)\) makes the target asymptotically full-rate while retaining the violation. This forces an explicit terminal entropy-deficit correction in any extension of the sharp full-size inequality. Formula \(S(L)+2S(W)\ge3\log K-2\log D\) is a plausible corrected target, saturated by this family, but is **not proved here**.

## 5. A general-ensemble cancellation example is not a GHZ counterexample

On two (K+1)-dimensional spaces define

\[
 |\psi_i\rangle=K^{-1/2}|00\rangle+
       \sum_{j=1}^K(\delta_{ij}-1/K)|jj\rangle,
       \qquad i=1,\ldots,K.
\]

These vectors are orthonormal, because the Gram matrix of the nonzero-coordinate part is \(I-K^{-1}J\), while the shared |00⟩ part contributes \(K^{-1}J\). But

\[
                  K^{-1/2}\sum_i|\psi_i\rangle=|00\rangle. \tag{16}
\]

For uniformly random i, either side can guess i by a computational-basis measurement with error at most 2/K. Its exact cq conditional entropy is

\[
 H(X|L)=H(X|R)=\frac{\log K}{K}
 +(1-1/K)\left[h_2(1/K)+\frac{\log(K-1)}K\right]
 =O(\log K/K). \tag{17}
\]

Nevertheless the selected coherent superposition (16) has zero entropy. Therefore no universal coherent bound of the form

\[
 S\!\left(\left[K^{-1/2}\sum_i\psi_i\right]_L\right)
 \ge\log K-c\{H(X|L)+H(X|R)\}
\]

can hold for arbitrary orthonormal bipartite codewords and any fixed c.

This example lacks the required untouched orthogonal A family and triple-product recipient structure. It does not refute (9) for actual GHZ codewords, (10) in the controlled subclass, or the full-size conjecture. It rules out a proof that discards those structural hypotheses and uses only the two cq conditional entropies.

## What has and has not been established

The sharp full-size inequality is proved here for (8), and its zero-deficit endpoint plus absolute-small-deficit continuity are proved for arbitrary recipient bases. The general proposed coherent transfer \(S(L)\ge\log K-h_L-h_R\), or another inequality with a fixed constant multiplying the cq deficits, remains unproved outside the controlled subclass. No actual full-size GHZ counterexample was found in the separately recorded small-dimensional searches. These findings do not update the certified reliable-capacity interval [23/6,4].
