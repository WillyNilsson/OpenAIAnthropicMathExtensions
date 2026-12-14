# Independent targeted review of Lemma 80

**Source:** `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3`, `research/observation-thresholds/observation.tex`, principally lines 12711–12839, with the definitions of open moments, the purification channel, and the Gaussian normalization read in context. Source SHA-256: `ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`.

**Review date:** 14 December 2026. **Evidence category:** bounded independent AI mathematical review and independent finite diagnostics. No independent human review, new Lean verification, or complete review of the manuscript is claimed. No source or remote object was changed.

## Finding

I found no counterexample or proof gap in the targeted operator-valued singleton cancellation or its use in the mixed weighted second moment. Independently deriving the operator order confirms that these steps are sound under the stated fixed-order, fixed-dimensional, common-side-reduction and commutation hypotheses. In particular, the cancellation does **not** require a score to commute with the purification state or with arbitrary side permutations.

This resolves the specific uncertainty identified in the preceding bounded audit to the extent of this mathematical review. It does not settle the subsequent common-reference/channel construction, the weak-bit path lemma, novelty, or full formal verification.

## 1. Objects and hypotheses used

Fix a source and suppress its index. Write

\[
 R_m=I\otimes R^{\otimes m},\quad
 D(\pi)=\pi\otimes U_\pi^{EF},\quad
 \Omega=D(W_m)R_m,\quad
 A_\gamma=\gamma\otimes(T_\gamma\otimes I_F).
\]

Here \(R\) is the state on \(EF\) obtained from a purification, \(\eta=\operatorname{tr}_F R\), and the side is restricted to the support of the fixed common \(\eta\). Thus \(\eta\) is invertible there. The hypothesis \([M_r,\eta^{\otimes r}]=0\) implies the reversal relation \(T_{\gamma^{-1}}=T_\gamma^*\); it also makes the forward and reversed pair covariances agree. The score sum \(K\) is consequently self-adjoint.

For every permutation \(\beta\), \(U_\beta R^{\otimes r}=R^{\otimes r}U_\beta\). This permutation invariance follows from the tensor power, even when \([T_\gamma\otimes I_F,R^{\otimes r}]\ne0\). It is the relevant commutation in the adjoint cancellation.

The parameters \(r,h,H\) are fixed, \(H>hr(r-1)\), and \(m,L\to\infty\) with \(m/L^{2-2/r}\to c<\infty\). Hence \(m/L^2\to0\). Norm bounds for side factors are uniform on the given compact family because the common \(\eta\) is fixed on its support.

## 2. Finite inverse and its remainder

The polynomial identity

\[
 D(W_{\bar S})=Q_S D(W_m)+(-U_S)^H D(W_{\bar S})
\]

does not invert a potentially singular positive operator. The Jucys–Murphy factors commute with one another and with \(R_m\), so \(\Omega_{\bar S}=D(W_{\bar S})R_m\) is a positive normalized state.

In a term of \(U_S^{2H}\), let \(d\ge2H\) be the number of transpositions and \(w\) the number of letters outside \(S\). Every component touches \(S\). If the regular trace is nonzero, its permutation coefficient contributes \(L^{-|\pi|}\); otherwise the term is zero. The connected-word inequality gives

\[
 d+|\pi|\ge 2\max(H,w).
\]

The finitely many equality patterns therefore contribute at most constants times

\[
 \frac{m^w}{L^{2\max(H,w)}}\le (m/L^2)^H
\]

for \(1\le m\le L^2\). This reproduces the stated \(\Omega_{\bar S}\)-moment bound without a smallest-eigenvalue estimate. Trace Cauchy–Schwarz and the bounded marked side factors give the normalized total remainder

\[
 O\big(m^{hr/2}(\sqrt m/L)^H\big)
 =O\big(L^{h(r-1)-H/r}\big)=o(1).
\]

No support inverse or unmentioned spectral gap is used here.

## 3. Which connected components can survive?

For a component with \(b\) marked cycles, \(t\) additional transpositions and \(v\) letters, put \(q=v-br/2\). Its bound is

\[
 O(m^qL^{-t-|\pi|}),\qquad t+|\pi|\ge2q+b-2.
\]

These bounds give the following exhaustive leading possibilities.

| Component | Consequence |
| --- | --- |
| \(b\ge3\), \(q<0\) | It vanishes because \(m^q\to0\). |
| \(b\ge3\), \(q\ge0\) | It is bounded by \((m/L^2)^q L^{-(b-2)}\), hence vanishes. |
| \(b=2\) | Since \(v\ge r\), a survivor must have \(v=r\); then it must have \(t=0\) and \(\pi=1\). Thus it is exactly an inverse pair on the same support. |
| \(b=1\) | Write \(v=r+s\). A term is bounded by \((m^{r/2}/L^{r-1})(m/L^2)^s\). A survivor must have \(s=0\) and \(t+|\pi|=r-1\). |

In particular, an extra transposition joining two marked cycles cannot hide inside a leading pair: every leading pair has **zero** extra transpositions. An external letter attached to an isolated cycle costs a vanishing factor \(m/L^2\).

The remaining graph components have disjoint supports. Both the permutation weight and the side trace factor across them. A permutation selected from \(\Omega\) is the inverse of the word already present, so it cannot introduce an unseen component connecting disjoint supports.

## 4. Singleton cancellation with the operator order retained

For a singleton from a \(P_h\) block, let \(\beta\) be the product of its internal extra transpositions. Its ordered group factor is \(\gamma\beta\). The regular trace selects \((\gamma\beta)^{-1}\) from \(\Omega\). Its side factor is exactly

\[
 (T_\gamma\otimes I_F)U_\beta U_{(\gamma\beta)^{-1}}
 =(T_\gamma\otimes I_F)U_{\gamma^{-1}}.
\]

The two permutation unitaries are adjacent. **No side operator is moved through either one.** Hence the scalar side trace is independent of the internal word, including for noncommuting \(T_\gamma\).

For a singleton from \(P_h^*\), the order is different and must be checked separately. Its group factor is \(\beta\gamma^{-1}\), and its side factor is

\[
 U_\beta(T_\gamma^*\otimes I_F)U_{(\beta\gamma^{-1})^{-1}}
 =U_\beta(T_\gamma^*\otimes I_F)U_\gamma U_{\beta^{-1}}.
\]

Taking its trace against \(R^{\otimes r}\), cyclicity and \([R^{\otimes r},U_\beta]=0\) reduce it to

\[
 \operatorname{tr}\big((T_\gamma^*\otimes I_F)U_\gamma R^{\otimes r}\big),
\]

again independent of \(\beta\). This is the conjugate of the corresponding singleton trace. It does not require \(T_\gamma\) to commute with \(R^{\otimes r}\).

After discarding the lower-order connected patterns identified above, all extra transpositions in an isolated component are internal to that marked cycle. Restricting the Jucys–Murphy product to these internal edges gives the ordinary \(W_r[z]\) on the cycle's own letters. Different isolated cycles factor. For a block, only total internal degree at most \(h(r-1)\) can contribute. Since this is below \(H\), the finite geometric polynomial agrees with the product of the formal inverses to every needed degree.

The common side factor can therefore be taken outside the scalar coefficient sum. The latter is

\[
 [z^{r-1}]\tau\big(\gamma W_r[z]^{-1}W_r[z]\big)=0,
\]

because \(\gamma\ne1\) for \(r\ge2\). The adjoint coefficient cancels as well. This is a finite coefficient identity and uses no convergence of an infinite inverse.

## 5. Mixed second moments and the weighted norm

A leading inverse pair has no extra transpositions. Its side contribution is either

\[
 \operatorname{tr}(T^*T\eta_r)=v
 \quad\text{or}\quad
 \operatorname{tr}(TT^*\eta_r)=v.
\]

The second equality uses the stated commutation with \(\eta_r\), not commutation between distinct score operators. The number of oriented inverse pairs is \(n_r\), which cancels the two factors \(n_r^{-1/2}\). A pair formed by two marks inside the same \(P_h\) or \(P_h^*\) block is impossible, because the block's marked supports are disjoint and a leading pair requires equal supports.

Thus in every fixed mixed word: ordinary score singletons have mean \(av\); inserted-block singletons cancel; all pairs have the Gaussian covariance; and pairs within one inserted block are forbidden. This is the Wick rule for a block represented by

\[
 G_h(X)=H_h(X-av;v),\qquad X\sim N(av,v).
\]

For clarity, the particular second-moment implication needed by the proof can be stated without any appeal to marginal convergence alone. Let \(G_h=H_h(K-av;v)\), a self-adjoint polynomial. The four terms

\[
 \mathbb E_\Omega P_h^*P_h,\quad
 \mathbb E_\Omega P_h^*G_h,\quad
 \mathbb E_\Omega G_hP_h,\quad
 \mathbb E_\Omega G_h^2
\]

all converge, by the mixed-word expansion just checked, to \(\mathbb E G_h(X)^2=h!v^h\). Consequently

\[
 \|P_h-G_h\|_\Omega^2
 =\mathbb E_\Omega(P_h-G_h)^*(P_h-G_h)\longrightarrow0.
\]

The normalized positive state gives \(\|(P_h-G_h)\Omega\|_1\le\|P_h-G_h\|_\Omega\). Partial trace then gives the claimed replacement. The cases \(v=0\) and \(c=0\) cause no singular division. The fixed-pattern constants are uniformly bounded on the stated compact family, so the subsequence/compactness argument for uniformity is legitimate.

## 6. Independent finite checks

`independent_check.py` was written for this review and imports no manuscript diagnostic code. Its complete output is `independent-checks.json`.

1. Exact integer group-algebra convolution for \(r=2,3,4,5\) checks the required degree of \(W_r^{-1}W_r\), the marked singleton coefficient, and the adjoint coefficient. All are exactly zero.
2. Explicit positive states \(R\) on \(\mathbb C^2\otimes\mathbb C^2\) are built as mixtures of four maximally entangled states. Their side marginal is \(I_2/2\). Such an \(R\) can be purified by a finite \(C_0\), so it supplies a valid instance of the purification setup.
3. For \(r=2,3\), scores are computed from the actual contraction \(M_\gamma=\operatorname{tr}_{F^r}(U_\gamma R^{\otimes r})\), then \(T_\gamma=M_\gamma\eta_r^{-1}\). All internal permutations are tested with the operator order displayed above, including the adjoint order.

| Diagnostic | Two-cycle case | Three-cycle case |
| --- | ---: | ---: |
| \(\|[T\otimes I_F,R^{\otimes r}]\|_2\) | 0.186962 | 0.0920361 |
| Maximum \(\|[T\otimes I_F,U_\beta]\|_2\) | approximately 0 | 0.812260 |
| Maximum ordinary singleton word-dependence error | 0 | 0 |
| Maximum adjoint singleton word-dependence error | \(1.7\times10^{-19}\) | \(5.2\times10^{-19}\) |
| Largest mean/pair covariance error | \(5.6\times10^{-17}\) | \(2.8\times10^{-17}\) |

The two-cycle diagnostic also supplies two different scores with the same flat side marginal whose commutator norm is 0.205744; its lower-moment agreement condition is satisfied. The auxiliary second three-cycle score is only a noncommutativity diagnostic; common two-cycle moments between those two sources are not asserted. The singleton and mixed-pair derivation above is the mathematical justification, while these finite checks are attempts to falsify the relevant operator-order identities.

## Handoff

There is no identified Lemma 80 defect requiring a source correction from this targeted review. The supervisor may mark the specific singleton/mixed-second-moment concern as independently examined, with the AI-review evidence category retained. Subsequent channel construction, weak-bit uniformity, full-paper review, and any venue requirements remain separate.
