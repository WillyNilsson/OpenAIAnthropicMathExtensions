# Final adversarial audit of the tensor and repetition manuscript

**14 December 2026. Fresh adversarial AI review before the authorized public repository release.**

**Reviewed sources:** the complete TeX manuscript in output/Publication_Revision_2026-12-14/papers/Two_Tests, especially tensor_theorem.tex, repetition_tests.tex, statistics.tex, and appendices.tex, compared with the original upper.md, parallel.md, and pairs.md notes.

## Verdict and scope

I did not find a mathematical blocker, a counterexample, or an unsupported universal step requiring the central tensor theorem, the stated real-test two-copy reduction, or the constructive type theorem to be downgraded. The review did not presume that the previous audit was correct: I rederived the critical selection, contraction, and type-construction steps, examined alternative field and transpose conventions, sought relevant counterexamples in primary literature, and ran new diagnostics chosen to expose failures that the previous tests would have missed.

The only publication change identified in this pass is a literature addition: Dilley, Chang, Larson, and Chitambar's 2025 paper is relevant recent prior work on nonmultiplicativity of the ordinary product-overlap quantity. It does not state the positive Hilbert–Schmidt tensor theorem and does not contradict it. Root is adding that reference.

This is an internal AI assessment, not an independent human referee report and not a formal proof of the complete manuscript. The full multiplicativity, memory, and statistical arguments remain written mathematics. The report supports releasing the work with its existing research-manuscript and verification-scope statements; it does not support describing the whole result as Lean-certified.

## 1. Distinguishing the theorem from known false statements

The positive operator tensor theorem concerns

\[
b(\Omega)=\max_{X_i\succeq0,\ \|X_i\|_2=1}
\operatorname{Tr}\Omega\bigotimes_iX_i.
\]

It does not assert multiplicativity of

\[
h(\Omega)=\max_{\sigma\in\mathrm{Sep}}\operatorname{Tr}\sigma\Omega.
\]

The constraints on local matrices differ: b uses Hilbert–Schmidt normalization and permits positive matrices of any rank; h is the usual support function of normalized separable states. Standard Werner–Holevo nonmultiplicativity applies to h. For example, in dimension three,

\[
h(P_-)=1/2,\qquad h(P_-^{\otimes2})=1/3>1/4.
\]

That is compatible with the manuscript's even-copy conclusion
\(h(P_-^{\otimes4})=1/9\), rather than \(1/16\).

The field qualification is indispensable. The manuscript claims complex local Hilbert spaces, even for real input coefficients. Its real-field appendix gives a genuine counterexample if local positive test matrices are restricted to be real. The new numerical negative control reproduces the exact distinction:

| Optimization | One copy | Two copies |
| --- | ---: | ---: |
| Real positive local tests in the appendix example | \(\sqrt2\) | at least \(2\sqrt2\) |
| Complex positive local tests for the same real tensor | \(2\) | \(4\) |

Thus the positive complex claim has not silently inherited a false real-field variant. Conversely, the operational equality is confined to real effects, or the explicitly matched conjugate-pair construction; the manuscript does not assert it for every complex effect alone.

## 2. Positive optimizers and signed residual tests

For \(X=\bigotimes_iX_i\), write its polar decomposition as \(X=U|X|\). Applying Hilbert–Schmidt Cauchy–Schwarz to

\[
A=|X|^{1/2}\sqrt\Omega,\qquad
B=|X|^{1/2}U^*\sqrt\Omega
\]

gives

\[
|\operatorname{Tr}\Omega X|^2
\le
\operatorname{Tr}(\Omega|X|)
\operatorname{Tr}(\Omega|X^*|).
\]

A unitary extension of the polar partial isometry handles singular matrices. Both absolute values factor locally and preserve each local Hilbert–Schmidt norm. This establishes equality with the unrestricted complex injective Hilbert norm.

This reduction is used twice, with different roles. Initially it permits positive optimizers \(X_i\). Later it permits arbitrary, generally non-Hermitian residual local matrices \(Z_i\) in the crossed contraction. The latter use is legitimate precisely because the unrestricted norm equality has already been proved. A proof that silently assumed \(Z_i\succeq0\) would fail; the current manuscript does not make that assumption.

The new nonempty-complement diagnostic deliberately produces strongly non-Hermitian residual matrices: the maximum observed ratio
\(\|Z_i-Z_i^*\|_2/\|Z_i\|_2\) was about 1.465. Their exact contraction identities nevertheless agreed to floating-point precision.

## 3. Common-subset selection without symmetry

I rechecked both the uniformity and the quantum-state content of the selection lemma.

### Uniform finite Ramsey threshold

At fixed dimensions, r, and error parameters, the two-site and r-site density spaces are compact. Their finite trace-norm nets give finitely many colors. A color is the tuple of net cells for all laboratories, so the common selected subset is obtained in one finite coloring problem rather than by choosing incompatible subsets independently.

One may explicitly arrange the threshold as a nested finite Ramsey number: first obtain an r-homogeneous subset large enough to contain a two-homogeneous subset of size \(r\ell\), then apply the two-subset Ramsey theorem inside it. The numbers of colors depend only on the fixed nets. They do not depend on the input states or on optimizing matrices at the eventual copy count n.

The r-subset marginals are always written in the increasing original order. The proof never needs those ordered marginals to be internally permutation invariant.

### The empirical-frequency variance

Only the event that the two measured outcomes agree appears in the expansion of

\[
\mathbb E\|V_j-V_1\|_2^2.
\]

This event is unchanged on reversing the pair order. Choose one reference same-outcome probability p. Each distinct-pair contribution differs from p by at most \(\delta\), and repeated positions contribute at most \(2/\ell\). More explicitly, the upper bound is at most

\[
\frac{2(1-p)}{\ell}
+\left(4-\frac2\ell\right)\delta
\le \frac2\ell+4\delta.
\]

This confirms that increasing-order homogeneity suffices. No exchangeability assumption is hidden in the variance estimate.

### Why the conditional vector is a quantum state

The potentially dangerous step is \(W=\mathbb E[V_2\mid V_1]\). A generic classical vector reconstructed by an informationally complete measurement need not correspond to a positive matrix.

Here it does. For a first-block frequency f, let \(E_f\) be the sum of product POVM effects over all records with that frequency. Conditional on f, the unmeasured second block has the positive normalized reduced state obtained from the positive effect \(E_f\). Equivalently one can use the instrument with Kraus operator \(\sqrt{E_f}\); tracing out the measured block gives the same conditional state as coarse-graining the fine outcomes. The average of the second block's one-site conditional marginals is a density matrix \(\sigma_f\), and

\[
W_a(f)=\operatorname{Tr}(E_a\sigma_f).
\]

Zero-probability frequencies can be assigned arbitrary density matrices. Thus the comparison is an actual mixture
\(\sum_fp_f\sigma_f^{\otimes r}\), not a formal inverse image of the classical simplex.

Jensen, the frequency variance, tensor telescoping, and the dual informationally complete frame then give exactly the stated error

\[
\delta+2r\kappa^r\sqrt q\sqrt{2/\ell+4\delta}.
\]

The choices are made in the correct order: choose \(\ell\), then \(\delta\), then invoke the finite Ramsey threshold. This proves a uniform statement for every sufficiently large n.

## 4. Covariance and the polynomial loss

The covariance is on physical dimension d, not on the paired vectorization dimension \(d^2\). The selected one-site state is on the paired row/column space, but after retaining rows and columns from different sites its two reduced factors are ordinary d-dimensional states. This distinction makes the stated covariance dimension consistent.

For

\[
C_{d,k}=\binom{k+d^2-1}{d^2-1},\qquad
D_{d,k}=\operatorname{Tr}_{\mathrm{anc}}
\left(\Pi_{\mathrm{sym}}/C_{d,k}\right),
\]

a normalized purification u of any d-dimensional state satisfies
\([u]^{\otimes k}\preceq\Pi_{\mathrm{sym}}\). Partial trace proves
\(\sigma^{\otimes k}\preceq C_{d,k}D_{d,k}\).

The explicit permutation expansion

\[
D_{d,k}=\frac1{k!C_{d,k}}
\sum_{\pi\in S_k}d^{\#\mathrm{cycles}(\pi)}U_\pi
\]

makes D real symmetric and commuting with every \(\sigma^{\otimes k}\). Taking \(\sigma=I/d\) proves strict positivity without an unproved invertibility assumption.

The square-root inequality is not a reversed use of operator concavity. It follows from simultaneous diagonalization: if \(A=\sigma^{\otimes k}\preceq CD\), then

\[
A^{1/2}\succeq C^{-1/2}AD^{-1/2}.
\]

Integration uses \(\int A\,d\nu=D\), yielding the displayed lower bound on the integral of tensor powers of \(\sqrt\sigma\). Tensoring this order inequality is valid because all factors are positive.

The factor \(C_{d,k}\) is polynomial in k at fixed d. The norms of \(D^{-1/2}\), and the purifier dimension raised to k, may grow faster. The proof does not claim that they are polynomial; it eliminates their diagonal contribution by sending the number of blocks to infinity while k remains fixed.

## 5. Gram contraction, including a nonempty common complement

I independently checked the index order rather than assuming that a purification contraction gives the desired operator. Write \(a,b,u\) for the physical indices on \(S,S',U\), with \(U=(S\cup S')^c\). Tracing the matched auxiliary indices gives

\[
\operatorname{Tr}(J'V_S^*V_{S'})
=\sum J_{b'a}
(\Omega^{\otimes k})_{a'b}
(\Omega^{\otimes |U|})_{u'u}
X_{abu,a'b'u'}.
\]

The surviving operator is \(\Omega\), with that order of its indices. It is not its entrywise conjugate or a partial transpose.

Defining

\[
Z_{bu,a'u'}=\sum_{a,b'}J_{b'a}X_{abu,a'b'u'}
\]

leaves exactly \(\operatorname{Tr}(\Omega^{\otimes(n-k)}Z)\). Because the selected positions are common to all laboratories and X and J factor locally, Z factors into local matrices of the required residual dimensions. This is the point at which the positive-optimizer/unrestricted-test equivalence applies.

For a local factor, the squared Hilbert–Schmidt norm of \(Z_i\) is the rank-one test by \(\operatorname{vec}(J_i)\) on the row-S/column-S' marginal of \([\operatorname{vec}(X_i)]\). S and S' are disjoint. Tracing the unused member of each paired site in a tensor power therefore gives

\[
\sigma_{\rm row}^{\otimes k}\otimes
\sigma_{\rm col}^{\otimes k}.
\]

There is no assertion that row and column within one paired site are independent. If the two blocks coincided, this factorization would be false; those diagonal terms are handled separately.

The comparison by \(C_i^2D_i\otimes D_i\) and

\[
\langle\operatorname{vec}(J_i),
(D_i\otimes D_i)\operatorname{vec}(J_i)\rangle
=\operatorname{Tr}(J_iD_iJ_iD_i)
=\operatorname{Tr}D_i=1
\]

are correct under the displayed real-symmetric convention. Trace-norm error is multiplied by \(\|J_i\|_2^2\), which is constant at fixed k.

The diagonal term has the factor \((\dim R)^k\) because its selected auxiliary register is traced against the identity. Its residual local norm is bounded by the ordinary Hilbert–Schmidt contraction inequality. No assertion that this diagonal loss is dimension-free is needed.

### New diagnostic coverage

The earlier two-site diagnostic used n=4,k=2, leaving no common complement. The new script final_tensor_gram.py checks 36 cases with a nonempty complement, including:

- two or three laboratories;
- local dimensions (2,2), (2,3), and (2,2,2);
- complex mixed inputs with purifier dimensions up to three;
- n=3,4,5;
- nonadjacent two-site blocks S=(0,3), S'=(1,4);
- direct insertion maps, factorization of the residual Z, its local marginal norm identity, and diagonal terms.

The maximum correct residual was \(3.34\times10^{-15}\). Intentionally conjugating the residual Omega changed a contraction by as much as 0.0727434. Thus these tests are sensitive to the convention error they are intended to detect. They are finite floating-point checks, not a proof of the asymptotic statement.

## 6. Limit order and recovery of every finite power

The finite inequality has a multiplicative form:

\[
a_n/a_{n-k}\le b(\Omega)^k\prod_i\sqrt{C_i}
\left[
(1-1/L)\prod_i\sqrt{C_i^2+\eta\|J_i\|_2^2}
+\frac{(\dim R)^k}{L}\prod_i\|J_i\|_2
\right].
\]

The approximation is not an additive error on \(a_n\). Therefore it is not being compared to a potentially exponentially small target acceptance.

For each fixed k,L, uniform selection permits arbitrarily small eta for all sufficiently large n. This gives a limsup-ratio bound for every fixed L. Taking the infimum of those upper bounds as \(L\to\infty\) is legitimate; the proof does not try to choose infinitely many blocks inside a fixed n.

Next, any number larger than the limiting k-step ratio bounds \(a_n/a_{n-k}\) for all sufficiently large n. Iterating separately in the k residue classes proves the logarithmic growth bound. Only then is k sent to infinity, eliminating the polynomial covariance factors.

Finally, any exceptional fixed N with \(a_N>a_1^N\) would imply \(a_{jN}\ge a_N^j\) for arbitrarily large j, contradicting the logarithmic upper bound. The proof therefore establishes equality at every finite power, not merely along a selected subsequence. It handles \(\Omega=0\) separately, so logarithms of zero are not used.

The extension to distinct positive tensors also survives inspection. The Schmidt/Cauchy–Schwarz inequality uses nonnegative Schmidt weights whose squares sum to one; consequently the local doubled test vectors have norm one. Choosing local Hermitian orthonormal operator bases makes the coefficient tensors of Hermitian inputs real. This is a coordinate statement about the unrestricted injective norm, not an unsupported assertion that an arbitrary change of operator basis preserves positivity.

## 7. Operational two-copy conclusions

The purification bridge preserves the grouping: the purifier is an additional laboratory, and optimization over it gives \(h(Y)=\epsilon(T)^2\). Local vectorization sends \([T]\) to \(T\otimes\bar T\). Therefore the tensor theorem gives the upper bound for every positive Y.

For a real Y, equality at even lengths follows by two independent arguments that match: the universal upper bound is \(g(Y)^{2n}=h(Y^{\otimes2})^n\), and taking a product of an optimal pair strategy gives that same lower bound. No claim about every odd finite length is inferred.

The universal tail theorem explicitly uses \(0\preceq M\preceq I\) in \(M^2\preceq M\) and in the scalar chord bound for the exponential moment. It does not implicitly normalize an arbitrary unnormalized Choi operator as an effect. The channel corollary instead uses the actual range projection of a Stinespring isometry, which is an effect.

The sharpness construction takes large n at fixed dimension before sending the dimension to infinity. It does not assert that every fixed test attains the universal exponent.

## 8. Constructive type theorem and the bounded remainder

I tested the main places where the universal O(1) statement could have overreached.

1. **Boundary target distributions.** Scores are first restricted to \(S=\operatorname{supp}r\). All remaining \(r_i\) are positive. Removing identically zero effects supplies a full-support comparison law u. These are exactly the hypotheses needed for the score-attainment argument. The one-label face is handled separately by the deterministic-count convention.

2. **Existence of a maximizing finite score.** With \(\max_i v_i=0\), the lower bound \(K_S(v)\ge\log\min_i u_i\) prevents a divergent score coordinate from improving the objective. Since every target coordinate on S is positive, such divergence sends \(r\cdot v\) to minus infinity.

3. **Positive pair optimizers.** The polar Cauchy–Schwarz argument preserves the product form and local Hilbert–Schmidt normalization. For real effects its objective is exactly \(\operatorname{Tr}YCYC^*\). The resulting pair probabilities form a positive semidefinite, symmetric, entrywise nonnegative matrix. These properties refer to the matrix of probabilities, not to an arbitrary classical law.

4. **Active-gradient mixture.** The tester set is compact and every active moment is strictly positive. Passing to convergent optimizers proves the directional derivative formula; separation then provides the convex mixture whose tilted marginal is r. Potential zero moments of inactive testers do not affect that local argument.

5. **Diagonal atoms.** Semidefinite Cauchy–Schwarz gives \(\mu_{ii}\ge r_i^2>0\). This permits a fixed positive weight of diag(r) inside the tilted pair law. Its weight may be very small near a boundary, but it is fixed at the fixed target; the theorem does not claim a uniform constant over all r.

6. **Lattice parity.** Taking f=b or b+1 gives the correct total parity and enough singleton slots to match each odd residual. In the central region the residual diagonal counts are nonnegative and remain in a compact neighborhood of r. This is why a plain independent-pair argument would not have sufficed.

7. **Probability estimate.** Conditional on a typical number of diagonal draws and typical counts from the other draws, the diagonal labels are independent with law r. Stirling's bound gives the claimed \(n^{-(|S|-1)/2}\) factor and Gaussian-scale loss. The bounded singleton count contributes only a fixed factor when undoing the tilt.

8. **Cancellation of logarithmic entropy loss.** The target multinomial count law has the same polynomial maximum-atom scale. Thus the logarithmic factors cancel in the central likelihood ratio. Its expected quadratic deviation is O(1); outside the central region the full-support mixture gives an O(n) bound multiplied by an exponentially small target probability. The resulting total remainder is O(1), with constants depending on the fixed measurement and r.

I found no unjustified upgrade from an exponential rate to a bounded total relative-entropy remainder. The qualifications already present in the theorem are necessary and sufficient for this argument. The nearest-type argument also covers irrational binary thresholds, while t=1 is a one-label support case.

### New parity and boundary diagnostics

The script final_type_diagnostics.py evaluates symmetrized count probabilities by finite sums for the maximally parity-sensitive pair law \(Q=\operatorname{diag}(q)\), with \(q=(0.2,0.3,0.5)\). Its target tilt is \(\operatorname{diag}(r)\), so every paired contribution has even counts. It tests full-support, two-label, and one-label targets, at both odd and even n through 512.

Without singleton filling, the independent pair law assigns zero probability to a set of positive target probability, so its relative entropy is infinite. With the stated bounded singleton construction, all target counts have positive probability. The evaluated \(D-nJ\) approaches separate bounded odd/even constants:

| Target r | Remainder at n=511 | Remainder at n=512 |
| --- | ---: | ---: |
| (0.5,0.3,0.2) | 1.09788 | 1.16567 |
| (0.7,0.3,0) | 1.97230 | 2.36658 |
| (1,0,0) | 3.10730 | 3.91202 |

This directly exercises the difficult lattice and boundary cases. It is a check of the abstract classical construction, not a numerical proof for all quantum POVMs.

The second-order appendix is also properly scoped. It concerns the classical record, with unrestricted quantum testing transferred only in the explicitly twirled class. The maximizing score is unique up to constants because the active mixed pair law has positive diagonal atoms; its log moment is strictly convex modulo constant shifts. Hence the stated variance is unambiguous. The converse uses one feasible comparison law and its likelihood bound, so it does not need an unproved uniform normal approximation over the composite family.

## 9. New adversarial multiplicativity diagnostics

The script final_tensor_diagnostics.py tests cases that were not covered by the earlier three-laboratory random PSD search:

- four- and five-cycle graph states;
- eight four-laboratory real tensors with random signs;
- four complex four-laboratory pure states;
- nine three-/four-copy Werner instances, including both sides of the two-copy branch switch;
- the explicit real-field counterexample as a negative control.

The positive-operator optimizations use exact positive-coordinate updates and multiple starts. Both one-copy and two-copy computed optima are lower bounds; their agreement is not a certificate of global optimality. No candidate violation was found. The largest apparent ratio above one was about \(6.6\times10^{-11}\), at the scale of the stopping tolerance.

For the Werner tests the two-copy benchmark is the independent analytic formula from the manuscript. The largest numerical lower-bound/claimed-upper-bound ratio was \(1+2.3\times10^{-15}\). Four-copy cases attain the paired strategy value; odd-copy cases need not attain the root bound. These observations match the exact scope of the theorem.

## 10. Primary literature checked in the adversarial pass

A new relevant primary source is:

Daniel Dilley, Jerry Chang, Jeffrey Larson, and Eric Chitambar, **Exploring nonmultiplicativity in the geometric measure of entanglement**, Physical Review A 112, 032425 (2025), DOI [10.1103/4ct9-2xhs](https://doi.org/10.1103/4ct9-2xhs), [arXiv:2503.23247v3](https://arxiv.org/abs/2503.23247v3).

I opened and read the primary PDF. It studies one-copy versus two-copy h-values for orthogonally invariant states and mixtures of singlets, and real-input variants. It supplies useful current context and confirms that one must distinguish the complex input field from a real restriction. It neither supplies a higher-copy counterexample to the manuscript's stabilization claim nor proves the global-positive Hilbert–Schmidt multiplicativity statement.

The broader search included positive operator tensor norms, complex conjugate doubling, higher-copy geometric entanglement, and multiplicativity of positive maps. No primary source located in this pass contradicted the precise theorem being reviewed. That is a search finding, not a claim that the literature establishes its novelty.

## 11. Deliverables and publication recommendation

New reproducible files:

- final_tensor_diagnostics.py, .json, and .log;
- final_tensor_gram.py, .json, and .log;
- final_type_diagnostics.py, .json, and .log;
- this final_tensor_audit.md.

No frozen manuscript source was edited by this audit. No external publication or message to another researcher was made.

No mathematical repair or claim reclassification is requested on the basis of this review. Add the identified 2025 reference and retain the explicit boundaries: complex local tests, real-effect equality, finite fixed dimensions during asymptotic steps, measurement/target-dependent O(1) constants, and partial rather than complete Lean coverage. The publication should remain a research manuscript whose full proofs invite independent review.
