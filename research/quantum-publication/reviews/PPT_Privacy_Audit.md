# PPT privacy and the one-third bound: focused operational audit

**Date:** 14 December 2026. **Sources reviewed:** `research_kit/third.md`, especially §§1–6; the relevant parts of `price_audit/third.md`; `lean/Third.md`; and the statement and proof interfaces in `lean/Third.lean`. This is an internal AI review, not independent human peer review.

## Finding

I found **no definite gap or counterexample** in the passage from the finite measurement bound to arbitrary finite adaptive public protocols, the PPT-channel dimension bound, or the asymptotic local-entropy bound under the operational assumptions stated in the note. These operational inferences are written mathematical arguments outside the existing Lean theorem, but they are supplied rather than merely asserted. In particular, the Choi substitution does not lose a success-probability factor in this application, because the relevant rank bound holds on every normalized nonzero filtered branch.

The exact finite algebra is unusually well supported by the existing formalization. The main operational boundary is therefore precise: Lean proves the finite matrix inequalities; Uhlmann's interpretation, public-record conditioning, support compression, the Choi contraction, and typical projection complete the written proof. The claim is suitable for a separate, carefully scoped research manuscript. This audit does not establish priority, externally validate the entire attaining construction, or formalize the operational links.

The specific objection to the displayed Rutkowski arXiv-v2 substitution is **confirmed by an explicit negative partial-transpose vector**, independently of the proposed one-third theorem. I also constructed the full rational state and checked the obstruction in six small cases. The publisher's full article was not accessible through the available public page, so I did not verify whether the final journal text differs or whether a correction exists. No erratum was found in the focused search, which is not evidence that none exists.

## 1. Exact match between the finite Lean statement and the needed measurement bound

`Third.Measurement.one_third` assumes a finite-dimensional positive, PPT, unit-trace matrix \(\rho\), arbitrary rectangular local measurement matrices \(K_i,M_i\) satisfying

\[
\sum_i K_i^*K_i=I,\qquad \sum_i M_i^*M_i=I,
\]

and arbitrary isometries \(U_i\) into one common comparison space. For

\[
S=\sum_i U_i(K_i\otimes M_i),
\]

it proves

\[
\bigl[\operatorname{Tr}(S\rho S^*)\bigr]^3\le d_A.
\]

The theorem does not assume that the isometries maximize an overlap, that the measurements are projective, or that different outcomes have orthogonal supports on the input. The output and comparison spaces may be larger than the input; the dimension on the right is Alice's original input dimension. Differing finite postmeasurement dimensions can be padded to common spaces.

`Third.Measurement.variational` proves the stronger bound

\[
\bigl[\operatorname{Tr}(S\rho S^*)\bigr]^3
 \le \operatorname{Tr}T\,
       \operatorname{Tr}\bigl[\rho(T^{-1}\otimes I)\bigr]
\]

for every positive definite input weight T. Taking the infimum over T gives \((\operatorname{Tr}\sqrt{\rho_A})^2\), using \(T\propto\sqrt{\rho_A}\) and a positive regularization at zero eigenvalues. That optimization is a written step, not part of this Lean statement.

The amplitude F in the main note satisfies \(F^2=\operatorname{Tr}(S\rho S^*)\). Thus the Lean cubic bound is \(F^6\le d_A\), exactly equivalent to the note's \(F^3\le\sqrt{d_A}\). Since the operational squared key fidelity is \(\mathcal F=F^2/L\), the desired conclusion is

\[
\mathcal F\le\frac{d_A^{1/3}}L,
\qquad
\mathcal F\le\frac{(\operatorname{Tr}\sqrt{\rho_A})^{2/3}}L.
\]

There is no factor-of-two error from the root/squared fidelity convention. Swapping the laboratories gives the smaller-side version. The underlying `rectangular`, `ppt_pair`, `operator_trace`, `privacy`, and `rejection` lemmas cover the finite transpose and private-state test calculations; they do not themselves quantify over adaptive protocols.

## 2. Uhlmann's theorem supplies the operational interpretation

Fix a purification \(|\psi\rangle_{ABE}\) and the two final local measurements. The subnormalized vector associated with agreeing outcome i is

\[
q_i=(K_i\otimes M_i\otimes I_E)|\psi\rangle.
\]

The corresponding Eve state is \(\eta_i=\operatorname{Tr}_{A'B'}|q_i\rangle\langle q_i|\). If the ideal key has Eve state \(\omega_E\), its root fidelity with the actual classical key output is

\[
\frac1{\sqrt L}\sum_i F_{\rm root}(\eta_i,\omega_E).
\]

Wrong-key outcomes have no overlap with the agreeing ideal output. Purify \(\omega_E\) in a sufficiently large common comparison space. Uhlmann's theorem allows each subnormalized root fidelity to be written as an optimized overlap after an isometry \(U_i\) on the laboratories. Optimizing over the common purification then gives

\[
\max_{\omega_E}F_{\rm root}(\text{actual},\pi_L\otimes\omega_E)
 =\frac1{\sqrt L}\max_{U_i}\left\|\sum_i U_iq_i\right\|.
\]

This is the exact identification needed by the finite Lean inequality. The optimizing joint isometries are mathematical comparison operators, not free operations that Alice and Bob must implement. The associated privacy effect is bounded by the identity by Cauchy–Schwarz. This distinction is maintained in the note.

The definition permits the best ideal Eve marginal, rather than forcing it to equal the actual marginal. This makes the tested fidelity larger. An upper bound for this optimized fidelity is therefore a valid converse for the usual secrecy criterion as well.

## 3. Public adaptivity and local support ranks

Every finite protocol can retain and purify its private local randomness, undisclosed outcomes, and discarded registers within the originating laboratory. Given the full public transcript t, all public choices are fixed. The resulting unnormalized branch is

\[
\widetilde\rho_t=(A_t\otimes B_t)\rho(A_t\otimes B_t)^*.
\]

The product form remains true after arbitrarily many alternating finite rounds: every local action on a fixed transcript composes into that party's linear map. Private branches are kept coherently inside that map. Appending a pure private ancilla does not increase the rank of the input support.

Consequently, a nonzero normalized branch remains PPT, and its local supports lie in

\[
A_t(\operatorname{supp}\rho_A),\qquad
B_t(\operatorname{supp}\rho_B).
\]

Their dimensions are at most the original local support dimensions, even though the ambient working spaces can be very large. Compressing to these images before applying the finite theorem is legitimate. A positive inverse of the filter is not required, and no lower bound on branch probability enters.

The public transcript is in Eve's system. If its actual distribution is \(p_t\) and the best conditional squared fidelity is \(\mathcal F_t\), optimizing the ideal transcript distribution gives

\[
\max_{q_t}\left(\sum_t\sqrt{p_tq_t\mathcal F_t}\right)^2
 =\sum_t p_t\mathcal F_t.
\]

This is ordinary Cauchy–Schwarz, attained by choosing \(q_t\) proportional to \(p_t\mathcal F_t\) when the sum is nonzero. Thus a common upper bound on every conditional branch survives averaging without any additional dimension or transcript-count factor.

The assumptions are essential and already stated in the note: Eve holds the input purification and the full public record; there is no prior secret correlation or entanglement other than the specified resource; the final key alphabet is fixed; and abort probability is charged. The inference does not apply to a model that supplies prior private shared randomness or measures rate only on an uncharged success event.

## 4. The stronger single-copy marginal bound survives public operations

Define the homogeneous function

\[
g(R)=(\operatorname{Tr}\sqrt R)^2
 =\inf_{T>0,\,\operatorname{Tr}T=1}\operatorname{Tr}(RT^{-1}).
\]

The variational expression is an infimum of linear functions of R, so g is concave. Homogeneity and concavity imply superadditivity on positive matrices. For a Bob instrument, Alice's unnormalized marginals sum to the original marginal. For an Alice instrument with one retained-record Kraus operator \(A_t\) per public outcome, \(A_t\rho_AA_t^*\) and \(\sqrt{\rho_A}A_t^*A_t\sqrt{\rho_A}\) have the same nonzero spectrum; the latter matrices sum to \(\rho_A\). Therefore

\[
\sum_t p_t g(\rho_{A,t})\le g(\rho_A)
\]

after one step and hence after the full public protocol. Jensen's inequality for the cube root completes the fidelity bound. This establishes the Rényi-one-half marginal expression at finite block length. It should not be confused with a finite-copy von Neumann entropy bound; the von Neumann statement is asymptotic and uses the next step.

## 5. Adaptive channel uses: why the rare Choi branch causes no loss here

For a channel \(\mathcal N:A\to B\) with Stinespring isometry V and normalized Choi purification \(|\Psi_{\mathcal N}\rangle\), direct contraction gives

\[
(\langle\Phi_{d_A}|_{AA'}\otimes I)
(|\psi\rangle_{RA}\otimes|\Psi_{\mathcal N}\rangle_{A'BE})
=d_A^{-1}(I_R\otimes V)|\psi\rangle.
\]

The notation in this display denotes normalized maximally entangled vectors. One Bell-projection outcome therefore reproduces the physical channel and its environment with input-independent probability \(d_A^{-2}\). After k adaptive uses the probability of all such outcomes is \(d_A^{-2k}\), and the conditional global output is exactly that of the original protocol.

This identity is also stated and proved as Lemma S1 of Das, Bäuml and Horodecki, [arXiv:2612.02372](https://arxiv.org/abs/2612.02372); the primary PDF and its warning about heralding probabilities were checked. The identity can be verified directly and does not depend on that paper's other claims.

Normally, comparing positive achievable rates through such a rare simulation would require paying its probability. Here the argument transfers a **bound valid for every normalized filtered branch**. Its input consists of k PPT Choi states, with local dimensions at most \(d_A^k,d_B^k\), and any additional initial private systems can be locally purified. Every fixed successful transcript branch is a product-filter image of that input. Its local supports remain bounded by those dimensions, however small its probability. Hence each branch obeys

\[
\mathcal F_t\le\frac{\min(d_A,d_B)^{k/3}}L.
\]

The actual transcript distribution is reproduced on the all-success event, and averaging preserves this common bound. This justifies the claimed adaptive public-discussion upper bound and its dimension-based strong converse. It does **not** justify conditioning the stronger entropy bound through the same rare simulation; the note explicitly avoids that inference.

## 6. Typical projection and the entropy strong converse

For fixed \(\delta>0\), let \(P_k\) be the spectral typical projection of \(\rho_A^{\otimes k}\). Its rank is at most \(e^{k(S(\rho_A)+\delta)}\). The probability \(\epsilon_k\) of its complement is exponentially small, because the nonzero one-copy spectrum is finite and its surprise is a bounded random variable. Zero eigenvalues have probability zero and do not require a separate full-rank assumption.

The normalized projected state remains PPT and satisfies the dimension bound followed by the same protocol. The normalized projected purification differs in Hilbert norm from the original purification by at most \(\sqrt{2\epsilon_k}\). For any fixed privacy effect, the corresponding square-root acceptance changes by at most this norm; maximizing over the effects preserves the inequality. Therefore, for a protocol with \(L_k\ge e^{kR}\),

\[
\mathcal F_k(\rho^{\otimes k})
\le\left[
 e^{-\frac k2[R-(S(\rho_A)+\delta)/3]}
 +\sqrt{2\epsilon_k}
\right]^2.
\]

This makes the exponential transfer explicit. If \(R>S(\rho_A)/3\), choose \(\delta>0\) so that the first exponent is positive. Both terms then decay exponentially. The same argument on Bob's side gives

\[
K_D(\rho)\le\frac13\min\{S(\rho_A),S(\rho_B)\}
\]

with the stated exponential strong converse. No continuity bound involving the dimension of Eve's system is needed.

## 7. Additional interpolation check and operational scope

I also checked the state interpolation argument in §6 of the note at the level of its operational inference. The typical projection and subsequent test are fixed from the true input and work against every normalized PPT alternative. Spectral truncation of the final effects and removal of unusually large retained ranks produce a common bound \(R_0=D_0/(\tau vL)\) on each retained key sector. The omitted amplitude is at most \(\sqrt\tau+\sqrt v\). Choosing \(\tau=v=1/k\) makes the true acceptance tend to one while the false acceptance has exponent \([3\log L-k(S+\delta)]/2\), up to a logarithmic correction. Taking relative entropy after this single fixed test yields the stated rate inequality with **normalized PPT-relative entropy**. I did not find an illicit switch to the Rains set or logarithmic negativity; the audit note explicitly gives counterexamples to that strengthening.

Finite-outcome, finite-round protocols are the clearest proved core. Uniform fidelity bounds pass to operational trace-distance limits for a fixed alphabet. The statement about arbitrary measurable records is compressed to one paragraph; a publication can either specify the usual finite-instrument operational closure or provide its measure-theoretic approximation details. This is a presentation and scope issue, not a counterexample to the finite protocols or the usual asymptotic capacity definition.

The full optimality construction, its channel coding theorem, the refined signed-comparison hierarchy, and all auxiliary key-rate claims were not independently rebuilt in this targeted pass. The primary conclusion of this audit concerns the upper bound's adaptive and entropy inference.

## 8. The Rutkowski displayed-block objection is real, with a precise scope

The public [arXiv:1410.0378v2 PDF](https://arxiv.org/pdf/1410.0378) was read directly. Its specified Appendix B substitution gives

\[
a=I_{n^2}/n^2,\qquad b=\frac1n\sum_x|xx\rangle\langle xx|.
\]

The wrong-key block displayed in (A4), before its common positive normalization, is

\[
H=\begin{pmatrix}q b/(L-1)&pa\\pa&q b/(L-1)\end{pmatrix}.
\]

For any unit \(v\in\ker b\),

\[
\left\langle\frac{(v,-v)}{\sqrt2},H\frac{(v,-v)}{\sqrt2}\right\rangle
=-p/n^2<0\quad(p>0,n>1).
\]

This confirms the local objection without using the proposed privacy inequality. The omitted zero eigenvalues are decisive. The fully normalized state's block has an additional factor \(1/L\). At \(L=n=2\), the displayed choice has \(p=2/3,q=1/3\): the displayed-block expectation is \(-1/6\), and the full state's partial-transpose expectation is \(-1/12\).

`privacy_block_check.py` reconstructs the full rational matrix, partial transposes it explicitly, and checks this witness for \(L\in\{2,3,4\}\), \(n\in\{2,3\}\). All six cases pass; results are in `privacy_block_checks.json`. The constructed original matrix is a convex mixture of the stated positive key projectors tensored with a or b, so its positivity is independent of the failing PPT test.

The [publisher's page](https://doi.org/10.1103/PhysRevA.91.012335) confirms the journal article and bibliographic identity. The available public page required authorization for full text, so this pass does not extend the objection to an unseen final journal version or assert that all results of the paper are false. No correspondence was sent. The precise claim supported here is failure of the stated PPT substitution in the inspected arXiv-v2 formulas.

## Readiness conclusion

The operational one-third upper bound survives this focused review. Its finite algebra is covered by meaningful existing Lean theorems; its adaptive and entropy extensions are supported by explicit written arguments whose crucial assumptions can be stated compactly. The remaining review burden is external scrutiny and a publication-quality exposition of those operational links, not an identified missing heralding factor or an entropy-conditioning error. The narrow Rutkowski block counterexample is independently confirmed and should be presented with the exact source-version limitation above.
