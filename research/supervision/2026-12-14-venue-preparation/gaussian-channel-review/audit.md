# Theorem 78: independent review of the two channels

**Source:** `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3`, `research/observation-thresholds/observation.tex`, principally lines 12842–12991, with the hypotheses at 12567–12616 and the preceding lift, radius estimate and cycle statistics. Source SHA-256: `ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`.

**Date:** 14 December 2026. **Evidence category:** bounded independent AI mathematical review. Lemma 80's operator cancellation and weighted norm argument were independently examined in the separate `observation-lemma80-review` audit. This review uses that result, the stated ordered joint-moment convergence of Lemma 79, and the preceding trace-norm radius estimate as inputs. No new Lean verification, independent human review, full-manuscript review, or originality assessment is claimed.

## Finding

**No specific gap or counterexample was found in the common positive reference, bounded-function passage, or the two-channel construction.** The proof does establish both directions of approximation, rather than only the limiting distribution of selected scores. The necessary order of limits is available: fix the likelihood truncations and a finite partition first; take the large-sample limit; then improve the truncations and partition. A diagonal choice gives one sequence of channels. This does not require exchanging those limits or controlling all increasingly small cells at once.

The following derivation makes the parts most vulnerable to noncommutativity and uniformity explicit. The procedures depend on the known source family and the sample size, not on the unknown source index.

## 1. Scope and notation

The source family is compact in fixed finite-dimensional spaces, with common open moments below a fixed order \(r\ge2\). Its common side reduction \(\eta\) is restricted to its support. The hypothesis \([M_r(\rho_i),\eta^{\otimes r}]=0\) supplies self-adjoint cycle statistics and the real inner product on \(V=\operatorname{span}_{\mathbb R}\{T_i\}\). Distinct scores need not commute.

Write \(B_i\) for the actual lifted states, \(B\) for their common signed short-cycle reference, \(K_i=K(T_i)\), \(v_i=\|T_i\|^2\), and \(a=\sqrt{c^r/r}\). Let

\[
 \gamma=N(0,I_V),\quad \mu_i=N(aT_i,I_V),\quad
 l_i(y)=\frac{d\mu_i}{d\gamma}(y)
 =e^{a\langle T_i,y\rangle-a^2v_i/2}.
\]

Throughout the nontrivial case \(c>0\), hence \(a>0\). Compactness gives a finite bound on \(v_i\). The norm of \(B\) is uniformly bounded by the preceding radius estimate. No lower bound on eigenvalues of \(B_i\) or \(B\) is assumed.

## 2. Clipping is sufficient; prelimit exponential moments are unnecessary

Define \(f_i(x)=e^{-ax+a^2v_i/2}\), and let \(f_{i,D}=\min(f_i,D)\). The finite Taylor expansion supplied by the radius estimate and Lemma 80 gives a Hermite polynomial \(p_{i,k}(K_i)\) with error \(O(2^{-k})+o(1)\) in the product against \(B_i\).

For fixed \(k,D\), moment convergence and higher polynomial moments control

\[
 \|(p_{i,k}(K_i)-f_{i,D}(K_i))B_i\|_1
 \le \big[\operatorname{Tr}(|p_{i,k}(K_i)-f_{i,D}(K_i)|^2B_i)\big]^{1/2}.
\]

The right side converges to the corresponding Gaussian squared mean. In that Gaussian norm the Hermite tail is exactly

\[
 \sum_{h>k}(a^2v_i)^h/h!.
\]

It tends to zero uniformly for bounded \(v_i\). The clipped Gaussian tail also tends to zero uniformly. Consequently one can first take the sample-size limit with \(k,D\) fixed, next remove the polynomial truncation, and then let \(D\) grow. This yields

\[
 \lim_{D\to\infty}\limsup_{L\to\infty}
 \sup_i\|B-f_{i,D}(K_i)B_i\|_1=0.
\]

The proof never needs convergence or boundedness of the *unclipped* exponential moment of the finite-sample scores. This distinction prevents a hidden tail assumption.

## 3. A common positive state, without a matrix inverse

Set \(g_i=(1+f_i(K_i))^{-1}\), a positive contraction. Multiplying the clipped comparison by \(g_i\) is legitimate. The discarded part is bounded by the event \(f_i(K_i)>D\), whose squared-mean contribution vanishes after the Gaussian limit and then \(D\to\infty\). Thus, uniformly in the source,

\[
 g_iB=(1-g_i)B_i+\varepsilon_i,\qquad
 \sup_i\|\varepsilon_i\|_1\to0.
\]

For \(A_i=B+B_i\) this is \(g_iA_i=B_i+\varepsilon_i\). Since \(A_i,B_i\) are self-adjoint, taking adjoints gives

\[
 [g_i,A_i]=\varepsilon_i-\varepsilon_i^*,\qquad
 B=(1-g_i)A_i+\varepsilon_i.
\]

It follows directly that both \([g_i,B]\) and \([g_i,B_i]\) tend to zero in trace norm. Polynomial approximation on \([0,1]\), with bounded trace norms of the states/reference, extends the commutator conclusion to continuous functions of \(g_i\). In particular,

\[
 \sqrt{f_{i,D}(K_i)}
 =\sqrt{\min((1-g_i)/g_i,D)}
\]

is such a function for each fixed \(D\), with continuous endpoint extensions. Its expression as a function of \(g_i\) is independent of \(i\), so this particular approximation is uniform.

Therefore \(f_{i,D}(K_i)B_i\) can be replaced, at fixed \(D\), by the positive sandwich \(\sqrt{f_{i,D}(K_i)}B_i\sqrt{f_{i,D}(K_i)}\). The trace of the negative part of the Hermitian \(B\) tends to zero. Since \(\operatorname{Tr}B=1\),

\[
 B_* = B_+/\operatorname{Tr}B_+,
 \qquad \|B-B_*\|_1=2\operatorname{Tr}B_-\to0.
\]

This reference is independent of the unknown index. No inverse of \(B\), \(B_i\), or \(B_*\) is taken.

For the reverse likelihood put \(l_{i,A}(x)=\min(A,1/f_i(x))\). At fixed \(A\), multiplying the preceding comparison and then removing \(D\) is controlled by the bounded product

\[
 l_{i,A}f_i=\min(1,Af_i).
\]

The residual against \(B_i\) has the Gaussian squared-mean bound for \(1-\min(1,Af_i)\), which tends uniformly to zero as \(A\to\infty\). Thus

\[
 \lim_{A\to\infty}\limsup_{L\to\infty}
 \sup_i\|B_i-l_{i,A}(K_i)B_*\|_1=0.
\]

The same functional-calculus argument gives the needed approximate commutation of \(B_*\) with bounded score functions that have limits at infinity.

## 4. Ordered products of bounded functions

Noncommuting products require more than a scalar weak limit. The source supplies a valid weighted approximation argument.

Suppose the factors to the right of a bounded function have already been replaced by a polynomial word \(P\). Replacing a bounded function \(b(K(T))\) by a polynomial \(p(K(T))\) costs at most a fixed left-factor norm times

\[
 \left[\operatorname{Tr}\big(P^*|b(K(T))-p(K(T))|^2P B_i\big)\right]^{1/2}.
\]

This is an ordinary squared mean for the positive measure
\(\nu(S)=\operatorname{Tr}(P^*1_S(K(T))PB_i)\). Its moments are ordered score moments already covered by Lemma 79. The limiting measure is a Gaussian coordinate weighted by the squared modulus of a Gaussian polynomial. It has exponential moments of every order, is moment determinate, and has polynomials dense in its \(L^2\). For the last assertion, an orthogonal function gives a signed measure with an analytic Fourier transform and all derivatives zero at the origin; hence the function vanishes in \(L^2\).

Higher moments control polynomial tails after weak convergence. Successively replacing factors from right to left therefore proves the full ordered bounded-function limit. Zero limiting measures and deterministic coordinates cause no difficulty. Interval indicators are allowed at endpoints of zero limiting mass.

For \(B_*\), use the clipped likelihood comparison with one fixed, known member \(i_0\) of the nonempty family. Append \(f_{i_0,D}(K_{i_0})\) as the last bounded factor. The limiting tilt \(f_{i_0}\,d\mu_{i_0}=d\gamma\) then supplies the centered joint-function limit. This argument does not require choosing the unknown source.

## 5. Forward channel: quantum observation to a normal sample

Choose a basis \(T_1,\ldots,T_d\) from the source scores. Each basis coordinate has positive Gaussian variance, even though the coordinates can be correlated. Fix a finite rectangular partition \(\mathcal C\) in these coordinates, including outer intervals. Let \(Q_{j,C_j}\) be its score spectral projections, in a fixed measurement order, and set

\[
 P_C=Q_{d,C_d}\cdots Q_{1,C_1},\qquad E_C=P_C^*P_C.
\]

Sequential spectral measurement is a genuine instrument: \(E_C\ge0\) and \(\sum_C E_C=I\). The ordered bounded-function limit gives, uniformly in \(i\) for this fixed partition,

\[
 q_{i,L}(C)=\operatorname{Tr}(E_CB_i)\longrightarrow\mu_i(C).
\]

After measuring the cell, output a fresh draw from \(\gamma(\cdot\mid C)\). This randomization is independent of \(i\). If

\[
 \bar l_{i,\mathcal C}
 =\sum_C\frac{\mu_i(C)}{\gamma(C)}1_C
 =\mathbb E_\gamma[l_i\mid\mathcal C],
\]

then the resulting total-variation error is bounded by

\[
 \tfrac12\sum_C|q_{i,L}(C)-\mu_i(C)|
 +\tfrac12\|\bar l_{i,\mathcal C}-l_i\|_{L^1(\gamma)}.
\]

The first term vanishes at fixed partition. The second is bounded by the \(L^2\) approximation error. A nonempty rectangle with intervals of positive length has positive \(\gamma\)-mass because basis coordinates have a positive-definite covariance matrix. Null or empty cells can use arbitrary fallback randomization.

## 6. Reverse channel: a normal sample to the actual states

Define the preparation for \(y\in C\) by

\[
 p_L(C)=\operatorname{Tr}(E_CB_*),\qquad
 \tau_{C,L}=\frac{P_CB_*P_C^*}{p_L(C)}.
\]

These are positive normalized states whenever the denominator is nonzero. Use an arbitrary fixed state otherwise. For any fixed nonnull cell, \(p_L(C)\to\gamma(C)>0\); hence the denominator is eventually bounded away from zero. The finite partition is kept fixed at this step.

Each individual interval projection approximately commutes with \(B_*\): smooth it near its endpoints, use the continuous-function commutator, and bound the smoothing error by trace Cauchy–Schwarz and the vanishing Gaussian mass of endpoint neighborhoods.

There is a second, necessary step. State commutation alone does not make \(P_C\) normal. The joint bounded-function limit gives

\[
 \operatorname{Tr}\big((P_CP_C^*-P_C^*P_C)^2B_*\big)\to0,
\]

because the two products become the same product of commuting indicators in the Gaussian limit. Trace Cauchy–Schwarz then gives

\[
 P_CB_*P_C^*=E_CB_*+o_1(1).
\]

For input \(\mu_i\), the prepared output is \(\sigma_{i,L}=\sum_C\mu_i(C)\tau_{C,L}\). At fixed partition, uniformly in the source,

\[
 \sigma_{i,L}
 =\sum_C\frac{\mu_i(C)}{\gamma(C)}E_CB_*+o_1(1).
\]

The preparation itself never uses these source-dependent coefficients; they arise from the distribution of its input.

For fixed \(A\) and partition, let

\[
 H_{i,L}=\sum_C\frac{\mu_i(C)}{\gamma(C)}E_C-l_{i,A}(K_i).
\]

This is self-adjoint, and the ordered bounded-function limit gives

\[
 \limsup_L\sup_i\|H_{i,L}B_*\|_1
 \le \sup_i\|\bar l_{i,\mathcal C}-\min(A,l_i)\|_{L^2(\gamma)}.
\]

Indeed expand \(H_{i,L}^2\) and use \(\|HB_*\|_1\le[\operatorname{Tr}(H^2B_*)]^{1/2}\). Classical cell effects are precisely \(1_C\). Combining this bound with the reverse clipped-likelihood approximation proves the reverse deficiency tends to zero.

## 7. Uniformity and an explicit safe order of limits

The likelihoods form a compact subset of \(L^2(\gamma)\). An explicit check is

\[
 \langle l_T,l_S\rangle_{L^2(\gamma)}=e^{a^2\langle T,S\rangle},
\]

which makes \(T\mapsto l_T\) continuous in \(L^2\); the set of source scores is compact. Conditional expectation onto nested finite rectangular partitions is a contraction and converges strongly to the identity as the partitions generate the coordinate Borel sets. Convergence is therefore uniform on this compact likelihood class, by a finite-net argument. Uniform clipping tails follow either from compactness or the common Gaussian exponential bound.

Every fixed-partition convergence is uniform in the source. Otherwise a contradicting sequence of sources has a convergent subsequence in the compact family. The stated moment subsequence property, the bounded-function argument, and the continuous dependence of the clipped likelihood and cell coefficients give the required convergence along that subsequence. Basis-coordinate endpoints have zero mass under all limiting shifted laws. This addresses indicators without assuming uniform continuity of projection operators.

For any requested error \(\epsilon\):

1. Choose one large \(A\) so the reverse likelihood residual and the Gaussian clipping tail are small uniformly in the source. The earlier reference construction uses its own fixed \(D\) and polynomial truncation before their limits.
2. Choose one finite partition so \(\sup_i\|\bar l_{i,\mathcal C}-l_i\|_2\) is small. This controls both forward and reverse errors.
3. Keep these choices fixed and take \(L,m\) sufficiently large for all finite-partition probabilities, commutators, weighted norms and normalizers to have the required accuracy uniformly in \(i\).
4. Repeat for \(\epsilon=1/n\) and increase the partition only after a corresponding sample-size threshold. This diagonal construction provides a single forward-channel sequence and a single reverse-channel sequence.

Constants involving the reciprocal of small cell masses may grow with the partition. They are finite at each stage, and the diagonal sample-size thresholds absorb them. No interchange of refinement and sample-size limits is needed, and no quantitative convergence rate is claimed.

## 8. Boundary cases and physical implementation

- **Singular side reduction:** restricting to its common support loses no part of a positive state. The restriction is fixed and known for the family.
- **Singular lifted states/reference:** the construction uses bounded functional calculus, positive parts and scalar cell probabilities. It never uses an operator inverse or a uniform eigenvalue lower bound.
- **Zero or dependent scores:** only linearly independent nonzero scores are chosen as basis coordinates. A zero score has constant likelihood and requires no separate coordinate. If \(V\) is zero-dimensional, the centered experiment has one point and the construction reduces to a common-state comparison.
- **\(c=0\):** the preceding common permutation comparison makes all actual states uniformly close to any one fixed source state. The centered Gaussian law is then common to all sources. Both directions can ignore their input and output the corresponding common object.
- **Noncommuting scores:** sequential measurement is valid at every finite sample size. The proof uses ordered mixed limits and weighted approximate normality, not an operator-norm approximation by commuting matrices.

Finally, compose the abstract-algebra measurement/preparation with the exact lift and reconstruction channels in the permutation-reference subsection. Reconstruction restores multiplicity spaces on occupied representation blocks and sends missing blocks to a fixed state. It is defined on all prepared states and contracts trace distance; the actual \(B_i\) reconstruct exactly. Thus missing blocks do not obstruct the reverse direction, even when \(m\) exceeds the physical laboratory dimension.

The two channel errors imply convergence of binary trace distance by contraction in each direction. This supports the stated normal testing curve; an observable CLT alone would not have supplied the reverse bound.

## Finite diagnostic and conclusion

`channel_checks.py` imports no manuscript code. Its exact two-dimensional stress case has \(B_*=I_2/2\) and noncommuting Pauli spectral projections. Although both projections commute with the state, the weighted squared difference of \(PP^*\) and \(P^*P\) is **\(1/8\)**. This confirms that the extra mixed-moment step is necessary; the manuscript explicitly supplies that step. It is not a counterexample to the theorem's asymptotic assumptions.

The script also checks normalization and the exact Gaussian \(L^2\) projection formula for finite interval partitions, on a stated finite mean grid. Those numerical checks are diagnostics; the continuum uniformity follows from the compactness argument above.

**Handoff:** no source correction is required by this targeted review. The common positive reference, bounded-function argument, finite partitions, and forward/reverse simulations have now received an independent derivation-based AI review. The weak-bit path lemma, other manuscript sections, human expert review and venue decisions remain separate. Original source and earlier review artifacts were left unchanged.
