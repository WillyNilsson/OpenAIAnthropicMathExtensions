# General PPT computability: focused audit of the analytic bridge

**Date:** 14 December 2026. **Scope:** `distill.md`, especially §§5–9; `inverse_audit/direct.md`; and `price_audit/boost.md` in the supplied research kit. This is a separate internal AI mathematical review, not external peer review or a formal verification certificate.

## Assessment

I found **no definite gap or counterexample** in this bounded review of the two most consequential new steps: construction of positive test operators from the matrix envelope, and conversion of subexponentially small test success into vanishing-error PPT distillation. The argument is substantially more developed than a conjecture or a numerical proposal. The main note gives a complete proposed proof, and its audit notes supply important details that would otherwise be easy to overlook.

The appropriate publication status is **a substantial proposed theorem with a detailed written proof, ready for specialist mathematical review**. It is not appropriate to describe it as an established resolution of the computability problem on the strength of finite replays, this review, or the present Lean coverage. Conversely, I found no mathematical reason to discard the general result from the research programme. It should remain a separate manuscript from the focused noisy-Bell formation paper: its new analytic machinery is much broader, and its validation burden is correspondingly larger.

The claim is consequential. Lami's *On PPT entanglement distillation*, [arXiv:2610.12454v2](https://arxiv.org/abs/2610.12454v2), explicitly leaves general computability open in §VIII. The official v2 PDF was obtained and that passage checked. A successful proof of the supplied upper-envelope characterization would complement the known lower semicomputability and provide a stopping procedure. The literature statement is therefore not a misreading of a paper that already proves the same result.

## What was checked

The audit followed the logical chain from the finite PPT test program through the claimed computability criterion. It did not attempt an independent reconstruction of every general-formation or measure-valued fluctuation argument in `form.md`; those are distinct extensions. It also did not establish a practical complexity bound. Fixed local dimensions and the stated order of limits are essential throughout.

### 1. The finite upper iteration and its effective evaluation

The initial cap is

\[
F_R^{(0)}(Z)=\min\{\|Z\|_1,e^{-R}\|Z^\Gamma\|_1\}.
\]

The iteration adds circular submean bounds and positive-corner geometric-mean bounds. A feasible symmetric PPT effect gives a homogeneous polynomial whose degree root obeys these bounds. The positive-corner condition has a direct operator Cauchy–Schwarz proof; it is not an unsupported identification of scalar positivity with operator positivity.

The uniform lower bound \(e^{-R}\|Z\|_1/d\) survives both updates. It prevents zeros away from the origin, makes the logarithm locally bounded, and bounds the search domains in the finite recursion. The given corner-transport argument supplies a computable Lipschitz bound: adding \(\|Z'-Z\|_1 I\) to both diagonal blocks preserves positivity after changing the off-diagonal block. Compact semialgebraic nets and effective circular quadrature then evaluate a fixed finite iterate. There is no need to decide equality of arbitrary computable reals.

The decreasing limit is upper semicontinuous and satisfies the submean inequality. The passage from \(F_R\) to \(\log F_R\) uses absolute homogeneity and scalar outer factors on holomorphic disks. This extra argument is necessary—taking a logarithm of a general subharmonic function would not suffice—and it is present in the note. Continuous majorants of the upper-semicontinuous boundary log, followed by trigonometric-polynomial approximation, justify the boundary construction.

### 2. Scalar polynomial bounds versus physical operator bounds

For a permutation-invariant Hermitian coefficient operator \(T\), the compression of \(T\otimes I\) to the symmetric purification space detects both its sign and its operator norm. A permutation-invariant density attaining an extremal expectation has a vectorized positive square root fixed by simultaneous physical and purifying permutations. Thus a negative eigenvalue cannot be hidden outside the symmetric purification space.

The symmetric-power frame has dimension

\[
D_n=\binom{n+d^2-1}{d^2-1}.
\]

Its resolution of identity converts scalar polynomial bounds into operator-norm bounds with a factor \(D_n\). This factor is polynomial in the block length for fixed \(d\), so it does not change exponential rates. The same argument applies after partial transpose. The distinction between fixed dimension and growing dimension should remain explicit in a publication.

### 3. Smoothing and strictification in the inverse lemma

The real-direction smoothing uses a smooth density of completely positive maps \(\Psi=I+\eta\mathcal L\) with support in the interior of the Choi-positive cone. It preserves the positive-corner inequality and plurisubharmonicity. On positive inputs it does not lower the original potential because \(\Psi Z\succeq Z\). The upper norm caps acquire only a small fixed additive error.

Real derivatives can be transferred to the map density by the change of variables \(\Psi\mapsto\Psi\circ(I+D\operatorname{Tr})\). This is a real linear transformation on the map space; it does not require the potential to be smooth in imaginary directions. The subsequent one-sided quadratic bound in those imaginary directions follows from subharmonicity, evenness, and uniform bounds on real derivatives. The note supplies the needed mollification and finite-difference argument rather than assuming an unavailable complex Taylor expansion.

The strict term

\[
W(Z)=\tfrac12\log\bigl(\|Z\|_2^2+|\operatorname{Tr}Z|^2\bigr)
\]

has strictly positive Levi form on the trace-one chart. Its corner inequality follows from the Hilbert–Schmidt and trace Cauchy–Schwarz bounds. For unit purifications, the trace term yields a quantitative loss proportional to \(1-|\langle x,y\rangle|^2\). The stated coefficient \(\delta/4\) is compatible with the bound \(e^{W(P_x)+W(P_y)}\le2\). This is what later enforces strict global Cauchy–Schwarz and projective curvature.

### 4. The weighted \(\bar\partial\) step: source and hypotheses checked

The note cites Hörmander's *An Introduction to Complex Analysis in Several Variables*, Theorem 4.4.2. I checked the actual theorem on printed page 94, PDF page 103 of the [linked scan](https://www.math.ens.psl.eu/~benoist/refs/Hormander.pdf#page=103). On a pseudoconvex domain it permits an arbitrary plurisubharmonic weight, without smoothness or strict plurisubharmonicity, and provides exactly the extra factor \((1+|z|^2)^{-2}\) in the solution estimate. The note's invocation therefore matches the published theorem; it does not rely on an incorrectly weakened smoothness hypothesis.

The chart is all of \(\mathbb C^m\), hence pseudoconvex, with \(m=d^2-1\). Its weight

\[
\phi=2nV+(m-1)\log(1+|z|^2)
\]

is plurisubharmonic. The right-hand side is \(\bar\partial\)-closed because it is \(\bar\partial B_n\), and the compact support plus the Gaussian transverse gain supplies the finite weighted norm.

A significant technical detail is correct: **both the exponent and the real cutoff are almost analytically extended**. Extending only the exponent would leave a large cutoff derivative on the real locus and would invalidate the arbitrarily small polynomial error estimate. The supplied note explicitly avoids that defect.

The degree cutoff is also consistent. The weighted integral for the resulting entire function has denominator \((1+|z|^2)^{m+1}\). A homogeneous component of degree \(j\) contributes a tail of order

\[
\int_1^\infty r^{2(j-n)-3}\,dr,
\]

which already diverges at \(j=n+1\). Consequently the entire function is a polynomial of degree at most \(n\). Homogenization with the trace and the projective mean-value argument then give the moving-point exponential upper bound used for the norm caps.

### 5. Positivity: the cited theorem is strong enough

The remaining task is positivity of the operator represented by the polynomial, not just positivity of the polynomial on density matrices. The main proof establishes positive diagonal, strict global Cauchy–Schwarz off proportional pairs, and strictly positive projective curvature for a fixed sufficiently large degree.

I checked the cited primary sources:

- Varolin, *Geometry of Hermitian algebraic functions. Quotients of squared norms*, [arXiv:math/0504229](https://arxiv.org/abs/math/0504229), Definition 2.10, Theorem 2.11, and the remark immediately following it.
- Tan and To, *Eventual positivity of Hermitian algebraic functions and associated integral operators*, [arXiv:1607.06989](https://arxiv.org/abs/1607.06989), §2 and Theorem 2; Theorem 1 supplies a quantitative operator estimate implying the same conclusion.

The hypotheses in these sources are precisely the three properties above. Taking the auxiliary bundle and positive factor to be trivial gives that every sufficiently high power of the kernel is a sum of Hermitian squares. The statement is stronger than diagonal nonnegativity, exactly as required. The source's dual-bundle curvature convention has the opposite sign from the metric-weight convention; after accounting for that convention, there is no sign mismatch in the application.

The supplied proof does address arbitrarily close pairs. Relative approximation controls distances at least \(n^{-5}\); Cauchy estimates on a \(1/n\) chart give third derivatives of order \(n^3\), allowing the gap at distance \(2n^{-5}\) to force a negative quadratic term at the diagonal. The Taylor remainder is smaller than that quadratic term on the remaining range. Omitting this step would leave a real gap, but it is present.

`inverse_audit/direct.md` gives a second route, using a local Gaussian integral operator and the Schur test. I checked its structure: holomorphic changes of lift remove linear and pure quadratic terms, the leading Gaussian integral reproduces the section at the center, and the error has operator norm \(O(n^{-m-1/2})\), smaller than the positive scalar leading term of order \(n^{-m}\). This is a useful internal cross-check. It still shares the local polynomial construction with the main proof and should not be advertised as an entirely independent verification of the full inverse lemma.

### 6. The boost from subexponential overlap to reliable distillation

This is the most operationally consequential new lemma. It claims that an unbounded sequence of positive contraction tests with success \(e^{-o(n)}\) and partial-transpose norm \(e^{-nr+o(n)}\) makes every rate below \(r\) achievable with error tending to zero.

The proof avoids three common shortcuts that would be invalid here:

1. It does not treat subexponentially small success as success tending to one.
2. It does not assume the random replacement maps used for smoothing preserve the PPT constraint for free.
3. It does not assume the target state is full rank.

The frame smoothing estimate is the central new calculation. Integration by parts transfers real-direction derivatives to a smooth real density. Holomorphicity of the polynomial extends the derivative identity to complex directions; the density itself is never analytically continued. The leading framed kernel is multiplication by the smoothed scalar polynomial after orthogonal projection, so its norm has leading coefficient exactly one. A fixed multiplicative loss there would obstruct the probability upgrade.

The remainder integrates to

\[
O\!\left(J_NN^{-1/2}+N^{-(h+1)/2}\right),
\qquad
J_N=\int_{\mathcal S}P_N(\tau)\,d\tau.
\]

The lower bound \(J_N\ge cN^{-(d^2-1)}\), obtained from a small positive neighborhood of a nearly maximizing state, makes the remainder \(o(J_N)\) once the derivative order is fixed sufficiently high. This checks the normalization step that promotes the state expectation to the operator norm asymptotically.

An informationally complete typicality test localizes a maximizing state near the desired input. A determinant factor makes the maximizer full rank while costing only subexponential success, including when the original input is singular. Repeating a fixed good block and adding a sublinear localization test yields the sharply concentrated scalar polynomial needed by the smoothing estimate.

The transpose-norm cost is included explicitly as \((1+C_d\delta)^N\). It follows from a bound on the amplified norm of the **difference from identity** of the conjugated one-site adjoint channel. Merely bounding the channel norm by a dimension-dependent constant would have produced a nonvanishing rate loss; the proof uses the stronger near-identity estimate. The final effect is checked against the PPT SDP after this cost is paid.

For rank-deficient targets, the support alignment and near-identity replacement channel transfer the construction back from the full-rank maximizer. The small rotation and mixing losses are absorbed in the already reserved rate margin. Fixed auxiliary parameters are chosen before block repetition, and the resulting sequence has bounded length gaps, so unused inputs cover all sufficiently large block lengths. I found no missing step that assumes an unbounded sparse sequence automatically covers all lengths.

## Publication changes applied in the standalone revision

The following changes have now been implemented in `general_rates/General_PPT_Distillation.md`, a complete standalone review manuscript. Its direct Gaussian positivity proof and full boost proof are in the main text; the published high-power positivity route is retained as an alternate appendix. The precise source hashes and assembly record are in the same folder.

These are presentation and review improvements, not repairs of identified false claims.

1. **Promote the boost lemma to a numbered main theorem with its full proof.** Its hypotheses should specify positive contractions, an unbounded block sequence, subexponential success, fixed local dimensions, and the strict rate loss. The condensed version alone is too short for a result carrying this much weight.
2. **State the inverse lemma separately from computability.** List the norm caps, logarithmic homogeneity, adjoint symmetry, and positive-corner inequality as explicit hypotheses; state the positive-power conclusion in operator or kernel language. A reader should be able to assess it as a complex-analytic result in its own right.
3. **Include a dependency diagram or table.** Distinguish the published weighted \(\bar\partial\) theorem and Hermitian positivity theorem from the new smoothing, local approximation, and boost arguments.
4. **Preserve all quantifier order.** Dimension and smoothing parameters are fixed; polynomial degree then grows; one sufficiently good degree is fixed before powers; block parameters are fixed before repetition; small rate losses are removed last. A single global asymptotic notation must not hide these choices.
5. **Keep the practical claim modest.** Computability means an eventual stopping algorithm, not a numerically useful convergence rate. The present qualitative proof does not furnish realistic block lengths or uniform complexity in dimension.
6. **Make verification coverage precise.** The finite archive replay and added Lean lemmas support specific algebraic components. They do not prove the weighted analytic approximation, positivity bridge, or probability-boosting theorem end to end.

## Remaining review burden

No explicit unresolved logical hole emerged in the passages examined. The most valuable next external reviews would nevertheless be by (i) a several-complex-variables expert for the almost-analytic construction and positivity application and (ii) a quantum-information expert for the smoothing/boost argument and operational identification. Those are new, technically dense arguments whose significance warrants scrutiny beyond a single AI pass.

This assessment neither establishes the theorem nor demotes it to a conjecture. It records that the supplied proof has survived a focused internal check of its most delicate claimed bridge, with its essential external theorem hypotheses checked against the original sources.
