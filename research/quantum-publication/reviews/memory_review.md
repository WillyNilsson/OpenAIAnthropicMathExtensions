# Independent close audit of the memory inequality

**Review date:** 14 December 2026
**Scope:** the expanded argument in `work/memory_refinement.md`, the corresponding memory and CEMI sections of the supplied `research_kit/parallel.md`, and the formal-verification claims in `Publication_Readiness.md`.

## Finding

I found no mathematical error in the expanded proof of (M1) or (M2). In finite dimensions, for every extension \(\theta_{AA'BB'}\) of \(\rho_{AB}\), every positive definite global score \(Y\), every positive integer \(n\), and every \(t>h_\infty(Y)\), the proof establishes

\[
I(AA':BB')_\theta-I(A':B')_\theta
\ge \operatorname{Tr}\rho\log Y-\log t
-\frac1n\log\binom{n+d^2-1}{d^2-1},
\qquad d=\dim(A'B').
\]

The limit gives (M2), with \(-\log h_\infty(Y)\). This memory inequality does not require the proposed positive-tensor theorem. Its subsequent dimension-free CEMI and antisymmetric-state consequences do require that theorem, through the stated bounds on \(h_\infty\). This distinction is maintained in the revised note.

Three precision improvements were applied directly to both copies of `memory_refinement.md`:

1. The source references now distinguish the averaging density, rotated recovery map, and four-matrix inequality: equations (32), (53), and (54), respectively, in Sutter, Berta and Tomamichel.
2. The full-rank approximation is taken at fixed \(n,t\), so the finite-block statement (M1), as well as (M2), is explicitly justified for singular extensions.
3. The application to a singular antisymmetric projector now includes the proof that \(h_\infty(P+\epsilon I)\le h_\infty(P)+\epsilon\).

These are completed clarifications. I found no remaining mathematical blocker in the memory argument itself. This is a close mathematical audit, not an end-to-end Lean proof or an independent certification of the positive-tensor theorem or a priority claim.

## 1. Recovery map: complete positivity, trace preservation, and locality

For a full-rank extension, write

\[
S=\theta_{AA'}\otimes\theta_{BB'},\qquad
T=\theta_{A'}\otimes\theta_{B'},\qquad
\tau=\theta_{A'B'}.
\]

Every operator used with a negative or complex power is then positive definite. With \(a=(1+iu)/2\), the map

\[
\mathcal R_{n,u}(X)=S_n^a
\bigl[I\otimes T_n^{-a}XT_n^{-\bar a}\bigr]S_n^{\bar a}
\]

is completely positive: it is the embedding \(X\mapsto I\otimes X\) followed by conjugation by \(S_n^a(I\otimes T_n^{-a})\). The adjoint powers in the displayed expression have the correct signs.

The trace-preservation calculation is valid without commuting \(X\) and \(T_n\):

\[
\begin{aligned}
\operatorname{Tr}\mathcal R_{n,u}(X)
&=\operatorname{Tr}T_n^{-a}XT_n^{-\bar a}T_n\\
&=\operatorname{Tr}X T_n^{-\bar a}T_nT_n^{-a}
=\operatorname{Tr}X.
\end{aligned}
\]

Here the first step uses \(\operatorname{Tr}_{A^nB^n}S_n=T_n\); the last uses \(a+\bar a=1\). Factorization of both \(S_n\) and \(T_n\) between the two laboratories makes the fixed-\(u\) map a product of local trace-preserving channels. The density

\[
\beta_0(u)=\frac{\pi}{2(\cosh\pi u+1)}
=\frac{\pi}{4}\operatorname{sech}^2(\pi u/2)
\]

integrates to one. Its average is therefore a channel realizable by local operations with shared randomness. The precise rotated map and averaging density agree with [Sutter, Berta and Tomamichel, equations (53) and (32)](https://arxiv.org/pdf/1604.03023v3).

Starting from \(I/d^n\), the memory is initially a product state between laboratories. Repeated applications act locally on the memory while retaining earlier outputs. The entire retained-output-and-memory state stays separable across the laboratories, including any correlations created within each laboratory. Evaluating a global score on the retained outputs is a final expectation, not a physical postselection step. The argument does not assume that a memory operator weighted by an entangled score remains separable.

## 2. Resolvent and the strict condition on \(t\)

Define the positive linear map

\[
\mathcal L_n(Z)=\mathcal R_n^*(Y^{\otimes n}\otimes Z).
\]

The repeated-channel construction gives exactly the expectation represented by \(d^{-n}\operatorname{Tr}\mathcal L_n^k(I)\). Separability of the actual joint state proves

\[
d^{-n}\operatorname{Tr}\mathcal L_n^k(I)
\le h(Y^{\otimes nk})
\le h_\infty(Y)^{nk}.
\]

Since \(\mathcal L_n^k(I)\) is positive, its operator norm is at most its trace. For fixed \(n\), the series

\[
Z=\sum_{k\ge0}t^{-nk}\mathcal L_n^k(I)
\]

is thus bounded term by term by a constant times the geometric series with ratio \((h_\infty(Y)/t)^n<1\). It converges in operator norm. Continuity and linearity justify shifting its index, yielding

\[
Z\succeq I,
\qquad
\mathcal L_n(Z)=t^n(Z-I)\preceq t^nZ.
\]

There is no assertion of convergence at \(t=h_\infty(Y)\). The prefactor \(d^n\) is used only for convergence at fixed \(n\); it does not enter the final entropy bound. Positive definiteness of \(Y\) ensures \(0<h_\infty(Y)<\infty\), so the subsequent logarithm and one-sided limit are well defined.

## 3. Permutation symmetry and the pinching count

The common rotation parameter does not break permutation covariance. At each fixed \(u\), \(\mathcal R_{n,u}\) is the corresponding one-copy map raised to its \(n\)-fold tensor power, after the stated regrouping. Averaging over \(u\) preserves covariance. Consequently, \(\mathcal L_n\) maps invariant memory operators to invariant memory operators. Each \(\mathcal L_n^k(I)\), and hence \(Z\), commutes with simultaneous permutations of the \(n\) memory copies.

A basis of the one-site operator space has \(d^2\) elements. Conjugation by a site permutation permutes the corresponding tensor words. The orbit sums form a basis of the invariant vector space, whose dimension is

\[
N_{n,d}=\binom{n+d^2-1}{d^2-1}.
\]

Each spectral projection of the Hermitian matrix \(Z\) is a polynomial in \(Z\), so it belongs to this invariant algebra. Distinct nonzero spectral projections are linearly independent. Their number \(r_n\) is at most \(N_{n,d}\). This bounds the number of pinching blocks; it does not claim that the matrix rank of \(Z\) is polynomial.

For \(\tau_n>0\), the pinched matrix \(\mathcal P_Z(\tau_n)\) is also positive definite and commutes with \(Z\). Therefore

\[
X=Z^{-1}\mathcal P_Z(\tau_n)>0,
\quad \operatorname{Tr}XZ=1,
\quad \log X+\log Z=\log\mathcal P_Z(\tau_n).
\]

No normalization of \(X\) is required. The pinching inequality \(\tau_n\preceq r_n\mathcal P_Z(\tau_n)\), followed by operator monotonicity of the logarithm, gives

\[
0\le D(\tau_n\Vert\mathcal P_Z(\tau_n))\le\log r_n\le\log N_{n,d}.
\]

The lower inequality applies because both arguments of this relative entropy are normalized states. The standard pinching inequality appears as equation (7) of the cited Sutter–Berta–Tomamichel paper.

## 4. Four-factor order and the entropy identity

The four factors are correctly ordered as

\[
A=Y^{\otimes n}\otimes Z,\qquad S_n,\qquad I\otimes T_n^{-1},\qquad I\otimes X.
\]

Corollary 3.3 with Schatten exponent two and half-logarithms, followed by Jensen's inequality for the logarithm, produces the integral of the squared Hilbert–Schmidt norm of

\[
Q_u=A^aS_n^a(I\otimes T_n^{-a})(I\otimes X^a).
\]

In \(Q_uQ_u^*\), the adjacent powers of \(X\) multiply to \(X\). Cyclicity of the trace then brings the powers \(A^{\bar a}\) and \(A^a\) together, multiplying them to \(A\). The result is exactly

\[
\operatorname{Tr}A\mathcal R_{n,u}(X).
\]

This is the factor order in the four-matrix trace inequality, equation (54) of [Sutter, Berta and Tomamichel](https://arxiv.org/pdf/1604.03023v3). None of these steps interchanges noncommuting middle factors. It follows that

\[
\operatorname{Tr}e^H
\le\operatorname{Tr}X\mathcal L_n(Z)
\le t^n\operatorname{Tr}XZ=t^n.
\]

The last inequality needs only positivity of \(X\) and \(t^nZ-\mathcal L_n(Z)\).

The entropy calculation also has the correct sign and coefficient. In particular,

\[
\mathcal I_\theta=D(\theta\Vert S)-D(\tau\Vert T).
\]

Using the tensor-factor identity for \(\log A\) and the commuting-factor identity for \(\log X+\log Z\), one obtains

\[
\operatorname{Tr}\theta_n(H-\log\theta_n)
=n\operatorname{Tr}\rho\log Y-n\mathcal I_\theta
-D(\tau_n\Vert\mathcal P_Z(\tau_n)).
\]

The Gibbs variational inequality therefore gives the stated negative pinching defect, \(-n^{-1}\log N_{n,d}\), in (M1). There is no missing factor of two in this step.

## 5. Fixed extensions, singular limits, and projector scores

For a singular extension, the revised proof first applies (M1) to

\[
\theta_\epsilon=(1-\epsilon)\theta+\epsilon I/\dim(AA'BB').
\]

This approximation changes the \(AB\) marginal, but that marginal converges to \(\rho\). At fixed \(n,t\), finite-dimensional entropy continuity and boundedness of \(\log Y\) allow \(\epsilon\downarrow0\). Thus (M1) holds for the original extension, with its original memory dimension.

Next take \(n\to\infty\) with that extension fixed, using \(\log N_{n,d}=O_d(\log n)\), and finally \(t\downarrow h_\infty(Y)\). Since (M2) has no remaining dimension-dependent defect, the infimum over extensions can be taken afterward. No uniform bound on extension dimensions or continuity of that infimum is used.

For a singular score \(P\succeq0\), the added argument proves

\[
h_\infty(P)\le h_\infty(P+\epsilon I)\le h_\infty(P)+\epsilon.
\]

Indeed, each term of the tensor binomial expansion is bounded by the appropriate \(h(P^{\otimes j})\), because discarding sites preserves separability between laboratories. Summing those bounds gives \((h_\infty(P)+\epsilon)^n\). For a state supported on a projector \(P\), its logarithmic score is \(\log(1+\epsilon)\). This supplies the needed limit in the antisymmetric application without asserting general continuity of arbitrary regularized quantities.

## 6. CEMI normalization and the dimension-ten example

Let \(\delta\) denote distance from the separable set in the full trace norm. Minimax gives an effect with \(q-s=\delta/2\). Combining (M2) with the stated tensor consequence and using \(Y=I+(e^v-1)M\) yields

\[
\mathcal I_\theta\ge vq-\tfrac12\log(1-s+se^{2v}).
\]

Substituting \(x=2v\), optimizing, and using binary Pinsker with natural logarithms gives

\[
\mathcal I_\theta\ge\tfrac12D_{\rm bin}(q\Vert s)
\ge(q-s)^2=\delta^2/4.
\]

Since CEMI is \(E_I=\tfrac12\inf_\theta\mathcal I_\theta\), the final coefficient is correctly \(1/8\). If distance is instead defined as half the trace norm, the equivalent coefficient is \(1/2\). For entropies in bits the bound in nats is divided by \(\log2\).

For the normalized antisymmetric state, the proposed repeated-projector formula and the justified singular-score limit give

\[
E_I(\alpha_d)\ge\tfrac14\log\frac{2d}{d-1}.
\]

The even-dimensional squashed-entanglement upper bound used for comparison is Lemma 6 of [Christandl, Schuch and Winter, *Entanglement of the Antisymmetric State*](https://arxiv.org/pdf/0910.4151). Their binary-logarithm bound becomes \(\log((d+2)/d)\) in nats.

At \(d=10\), the proposed lower bound is approximately \(0.199626924054443\), while that upper bound is approximately \(0.182321556793955\). The strict comparison is exactly

\[
\frac{20}{9}>\left(\frac65\right)^4
\quad\Longleftrightarrow\quad12500>11664.
\]

Direct rational comparison at \(d=2,4,6,8\) shows that these bounds do not separate the measures there. Thus ten is correctly described as the first even dimension where these particular bounds give the separation. This conclusion remains dependent on the proposed tensor theorem.

## 7. Prior-work wording and formal scope

The comparison with [Berta and Tomamichel, *Entanglement Monogamy via Multivariate Trace Inequalities*, Theorem 9](https://doi.org/10.1007/s00220-023-04920-5), correctly distinguishes a relative-entropy quantity restricted to separable measurements from the unrestricted positive global score in (M2). Recovery maps and multivariate trace inequalities are imported ingredients; the resolvent and polynomial-cost pinching are the proposed additional argument. This close audit checks that distinction and the cited formulas; it is not an exhaustive priority search. When discussing that paper, “local rotated recovery maps” is the precise family-level wording; sign conventions for the modular rotations should not be read as an assertion that every displayed channel there is pointwise identical to (M3).

The main publication-readiness report was checked against the final Lean export. Its substantive coverage and count claims agree with that export:

| Item | Verified release fact |
|---|---|
| Original named declarations | 835 explicit named `theorem`/`lemma` declarations |
| Added named declarations | 16 across three substantive new modules |
| Combined named declarations | 851 |
| Original source preservation | All 17 original source files are byte-for-byte unchanged |
| Compilation | All 21 source files pass with warnings treated as errors |
| Axiom audit | 3,008 research-owned declarations, including 1,885 theorem constants with generated auxiliaries, checked |
| Allowed dependencies found | Only `propext`, `Classical.choice`, and `Quot.sound` |
| Fresh replay | Passed in Lean's own kernel in a fresh environment; 618.276 seconds |

The 1,885 and 3,008 counts are not counts of independent named scientific results. The new Lean modules prove a generic finite formation certificate, an asymptotic-to-finite sequence bridge under its stated asymptotic hypothesis, and trace/scalar parts of the Werner two-copy argument. They do not prove the memory inequality, its quantum recovery and pinching construction, its CEMI consequences, or the full positive-tensor theorem. The main report's explicit scope restrictions are consistent with this boundary. The fresh replay is a second use of Lean's own kernel, not an independently implemented proof checker.

No additional Lean extension or global replay was performed during this close review. The numerical memory checks remain diagnostics of formulas and conventions; they do not replace the analytic argument audited here.
