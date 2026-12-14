# Publication readiness and research assessment

**Prepared for Willy Nilsson · 14 December 2026**

## Assessment

Three projects now have a substantially stronger basis for publication as research manuscripts. The repetition paper has a more explicit central proof, better positioning against the closest prior work, and formal verification of several finite algebraic and sequence arguments. The noisy-Bell paper has a cleaner achievability argument, an exact finite-error theorem stated with the correct output space, and an independent rational implementation of its numerical certificates. A third manuscript consolidates the general PPT distillation computability argument and its substantial analytic and operational lemmas. The focused reviews found no counterexample or definite logical obstruction in the central arguments examined.

That assessment concerns complete **proposed proofs** suitable for specialist scrutiny. It does not convert an internal AI audit into independent peer review, and it does not make the main theorems end-to-end Lean results. The package makes those distinctions at the theorem level. The broader archive contains several additional ambitious proposed theorems, plus genuinely unresolved extensions. They are preserved with separate statuses rather than folded into a single claim of publication readiness.

The most consequential candidate is the universal positive-operator tensor theorem and its repetition consequences. The most self-contained publication unit is the noisy-Bell formation problem. Both deserve to be assessed on their complete mathematical arguments. The finite computations are useful evidence about identities and examples, but the asymptotic conclusions depend on the written proofs.

## 1. Two tests at a time

### The mathematical claim

For a positive operator on several finite-dimensional laboratories, let

\[
b(\Omega)=\max_{X_i\succeq0,\ \|X_i\|_2=1}
\operatorname{Tr}\!\left(\Omega\bigotimes_iX_i\right).
\]

The candidate theorem is exact multiplicativity under grouping corresponding laboratories:

\[
b(\Omega\otimes\Psi)=b(\Omega)b(\Psi).
\]

The input matrices and laboratory Hilbert spaces are complex. A positive operator with real matrix entries is not being optimized only over real input vectors. That distinction is essential and is now retained in the manuscript.

For a quantum accepting effect \(0\preceq M\preceq I\), let \(h(M)\) be its maximum acceptance probability on a state separable between the laboratories. The proposed consequence is

\[
h(M^{\otimes n})\le h(M)^{n/2}.
\]

Each laboratory can entangle all its own registers across the repetitions. The restriction is separability between laboratories. If the effect is real in a product basis, the proposed stronger identity is

\[
h(M^{\otimes 2n})=h(M\otimes M)^n.
\]

For general complex positive tests, the written argument instead gives the stated conjugate-pair bounds. The reality hypothesis should accompany every assertion of the exact even-copy formula.

### What changed

The original proof's common-subset step now has an explicit estimate. With an informationally complete POVM having \(q\) outcomes and reconstruction norm at most \(\kappa\), the selected \(r\)-site marginal is within

\[
\delta+2r\kappa^r\sqrt q\sqrt{2/\ell+4\delta}
\]

of a mixture of identical one-site tensor powers. The revised proof identifies the conditional probability vector as one produced by an actual density matrix. It explains how the ordered Ramsey construction supplies the necessary uniformity without assuming that the entire optimizing state is permutation invariant.

The universal covariance is expanded as a sum of permutation operators. Its positivity, its commutation with density powers, and the square-root comparison are separated. The disjoint-block contraction is written with the precise row and column coordinates. This is important because the residual matrix need not be Hermitian; the earlier reduction to arbitrary complex local testers supplies the needed bound.

Most usefully, the proof now keeps all errors in one finite Gram inequality. It first fixes the block size and number of selected blocks, then takes the sequence length to infinity, then removes the diagonal-block contribution, and finally sends the block size to infinity. Approximation error is charged through the residual optimization value. It is not compared directly with an exponentially small success probability. The final asymptotic-to-finite logical step is now proved in Lean under a fully quantified asymptotic hypothesis.

### The information argument

The memory inequality has been expanded independently of the tensor theorem. For an extension \(\theta_{AA'BB'}\), write

\[
\mathcal I_\theta=I(AA':BB')_\theta-I(A':B')_\theta.
\]

The strengthened proof gives, for positive \(Y\), every fixed extension, and every \(t>h_\infty(Y)\),

\[
\mathcal I_\theta\ge\operatorname{Tr}\rho\log Y-\log t
-\frac1n\log\binom{n+d^2-1}{d^2-1},\qquad d=\dim(A'B').
\]

The final term vanishes for each fixed extension. The proof builds a positive resolvent for the adjoint recovery map, pinches in its eigenspaces, and records the factor order required by the four-matrix trace inequality. This supplies a concrete finite statement behind the limit and avoids a uniform bound on the auxiliary dimensions.

Combining that memory inequality with the tensor theorem yields the proposed dimension-independent faithfulness estimate

\[
E_I(\rho)\ge\frac18\left(\inf_{\sigma\in\mathrm{Sep}}
\|\rho-\sigma\|_1\right)^2,
\]

in natural-log units. The norm is the full trace norm; replacing it by trace distance changes the displayed constant. A further consequence is \(E_I\ge E_R^\infty/4\), where the comparison states in \(E_R\) are separable. These are written consequences, not newly completed Lean theorems.

For the antisymmetric state, the stronger specialized estimate already separates CEMI from squashed entanglement in local dimension ten using the cited known upper bound. The exact numerical comparison reduces to \(20/9>(6/5)^4\). This is a useful sharpening of the example, and it remains dependent on the proposed repetition result.

### Werner states and the statistical argument

The type-counting argument and two-copy Werner optimization were reviewed alongside the tensor proof. The revised manuscript keeps the positive-semidefinite two-copy probability matrix and its diagonal atoms visible. Those atoms supply the parity correction in the bounded-overhead construction. The Legendre transform then has a genuine statistical interpretation rather than just a formal convex expression.

For qutrit Werner states, the proposed separable-relative-entropy curve changes branch at antisymmetric weights \(5/6\) and \(25/27\). The older PPT-relative-entropy curve agrees with it initially and differs on its last branch. At the antisymmetric endpoint the proposed separable value is \(\tfrac12\log3\), compared with the known PPT value \(\log(5/3)\). The accompanying figure makes that difference explicit. The new Lean module proves the underlying complex trace inequality and the scalar two-copy maximum under its visible contraction constraints; it does not identify those constraints with the complete quantum optimization by itself. The point \(25/27\) itself also appears in Lami's PPT-distillation analysis, where half the mutual information equals the regularized Rains expression. That predecessor is explicitly credited in the revised paper; the new claim concerns the full separable comparison curve.

### Novelty assessment

The closest previously omitted predecessor is Montanaro's *Weak multiplicativity for random quantum channels*. It explicitly discusses a universal half-exponent possibility and proves a related high-probability statement for random channels under rank and dimension hypotheses. The claimed universal result would be a significant strengthening, not a restatement of the random-channel theorem. Lancien and Winter explicitly ask for dimension-independent trace-norm CEMI faithfulness. These comparisons make the potential significance considerably more concrete. [Montanaro](https://arxiv.org/abs/1112.5271); [Lancien–Winter](https://arxiv.org/abs/1605.09013).

Known one- and two-copy antisymmetric calculations are credited to Zhu, Chen and Hayashi. The all-copy qutrit manuscript of Ximing Wang is also acknowledged as a direct, narrower precursor and source of an idea. The new paper's novelty claim should center on the general theorem and the resulting regularizations. The literature search found no matching general statement, but absence from this search is not proof of priority. See [Literature_Review.md](Literature_Review.md) for the exact sources and qualifications.

## 2. The cost of a noisy Bell pair

### The mathematical claim

The focused paper studies

\[
\rho_c=\frac{1+c}{2}|\Phi_+\rangle\langle\Phi_+|
+\frac{1-c}{2}|\Phi_-\rangle\langle\Phi_-|,
\]

under completely PPT-preserving operations, with the trace distance of the entire output block tending to zero. This operation class and global error convention are part of the theorem. The claim is a parametric formula for the asymptotic cost of this family, including

\[
C_{\mathrm{PPT}}(\rho_{2/\pi})=\tfrac12\log2.
\]

In Bell-pair units that is one half per output. The sign-flip probability is \(1/2-1/\pi\), approximately 18.169%. The formula is distinct from the known exact PPT cost and the known LOCC cost for the same family. The manuscript also gives a strong converse below the proposed rate.

### What changed

The central paper is now a conventional article with numbered theorems and a bibliography. The finite optimal-error theorem allows a subnormalized candidate law and physical output outside the target support. This matters: normalizing the candidate law prematurely changes the finite optimization problem. The explicit completion construction remains part of the theorem.

The achievability proof now uses the positive trigonometric filtering argument from the original audit notes. One finite law with the correct mean suffices. Repeating that block, selecting a moderately likely count, filtering it, reserving a short independent block, and symmetrizing gives the desired product law with a sublinear additional logarithmic Fourier budget. The main polynomial approximation argument consequently needs only the mean constraint. It no longer needs the additional variance-selection argument in the earlier presentation.

At the critical parameter, an additional direct calculation gives

\[
h_1(x)=\frac1\pi\operatorname{Ti}_2(\sinh x).
\]

The inverse-tangent-integral identity then supplies the half-pair constant explicitly. This is an independent normalization check and a clearer evaluation of the distinguished point. It is not a replacement for the full upper- and lower-bound proof.

### What was independently checked

A new standard-library verifier reads the same certificate data but imports none of the original implementation. It constructs the Krawtchouk matrix by direct binomial expansion, treats decimal literals as exact rational numbers, builds an independent rational interval for \(\pi\), and repairs primal feasibility by exact scaling. All 40 stored primal/dual certificates pass. It also checks 114 exact completion-block examples.

| Target copies | Resource Bell pairs | Certified optimal trace-distance interval |
|---:|---:|---:|
| 64 | 32 | [0.340693, 0.340694] |
| 64 | 40 | [0.024447, 0.024448] |

At this same target parameter, zero-error preparation of 64 copies requires at least 46 input Bell pairs and is possible with 46, by the finite theorem and the exact inequalities verified by the script. The difference between these finite values and the asymptotic half-pair rate is expected: a first-order asymptotic formula does not specify a small useful block length.

The new Lean certificate lemma is generic in the finite real matrix. Its operational application still requires the separate identification of that matrix with the Fourier/Krawtchouk transform and the quantum finite program. The scalar completion-weight inequality is formalized; the entire block-matrix channel construction is written mathematics.

### Novelty assessment

The literature already contains the exact PPT formation framework, exact-cost formulas for related pairing states, the LOCC cost of mixtures of two Bell states, and several forms of PPT irreversibility. Those results are now cited directly. The proposed contribution is the particular **vanishing-global-error** PPT cost formula and its proof, together with the exact finite program and filtering construction.

The 2025 computable hierarchy of Lami, Mele and Regula and the November 2026 finite-level result of Mele, Sen and Lami concern zero-error PPT cost. They do not automatically settle this smoothing problem. The central analytic external dependency is Bergweiler and Eremenko's characterization of limiting zero measures of positive-coefficient polynomials. Its use is now accompanied by the normalization, moving-point norm bound, tilt, and return to actual probability laws. [Exact-cost hierarchy](https://arxiv.org/abs/2405.09613); [finite-level exact cost](https://arxiv.org/abs/2611.41528); [positive polynomials](https://arxiv.org/abs/1409.4640).

## 3. General PPT distillation computability

The original long report also contains a much broader claim: for any finite-dimensional state with computable matrix entries, its asymptotic PPT distillation rate can be computed to arbitrary positive accuracy. This proposal is now a separate, complete manuscript, *A matrix envelope for PPT entanglement distillation*, with more than 9,000 words of proof and explanation. It is independent of the positive-tensor theorem and the dephased-Bell formation formula.

The new organization makes its hardest steps explicit. A decreasing sequence of functions on single-copy complex matrices imposes both circular submean bounds and a positive-corner Cauchy–Schwarz condition. The finite iterations give effective converse certificates. An analytic inverse construction is then meant to turn the limiting envelope back into physical positive test operators. A probability-boosting theorem converts subexponentially small test success into success tending to one at any strictly smaller rate. Finally, a search over upper certificates is interleaved with finite achievable lower bounds until their gap is below the requested accuracy.

The revised text promotes the inverse construction and booster to numbered results with their full proofs. The direct Gaussian positivity argument is in the main text. The high-power Hermitian positivity theorem is retained as an alternate appendix, with its precise hypotheses. A separate section fixes the order of every limiting choice. The theorem is stated for computable input states in fixed dimensions and gives termination in principle; it does not supply a useful complexity bound.

The focused audit checked the actual weighted solution theorem in Hörmander, including its allowance for nonsmooth plurisubharmonic weights. It also checked the published high-power positivity conditions against Varolin and Tan–To. On the operational side, it verified that the booster pays the near-identity partial-transpose norm cost, handles rank-deficient targets, and covers all sufficiently large block lengths. It does not merely identify subexponential overlap with reliable success. No definite logical gap was found in the reviewed passages. The main new analytic lemmas remain written proofs, and the general formation/conversion claims remain separate.

Lami's *On PPT entanglement distillation*, version 2, explicitly leaves a convergent computable family of upper bounds open. The proposed manuscript therefore targets a substantive question. The complete bounded audit and exact theorem citations are in [reviews/General_Computability_Audit.md](reviews/General_Computability_Audit.md); the primary source is [arXiv:2610.12454v2](https://arxiv.org/abs/2610.12454v2), Section VIII.

## 4. Formal and computational evidence

The original Lean project was recovered at Lean **4.33.1** and Mathlib commit **0df444a360eaa60ab8c11dca51a86af692955474**. All 17 original modules compile. The final release compiled all 21 source files with warnings treated as errors, passed the full axiom audit, and passed fresh kernel replay of the release and its imports. The fresh replay took 618.276 seconds. It uses Lean's own kernel in a fresh environment, not a separately implemented proof checker. Three substantive modules add 16 named lemmas or theorems:

| Module | New named results | Formal content | Remaining bridge |
|---|---:|---|---|
| `FormationCertificate.lean` | 6 | Generic finite dual-overlap bound, distance form, sum manipulation, and scalar completion weight | Identification with the quantum PPT program and matrix completion |
| `RepetitionBridge.lean` | 3 | Superadditive growth, quantified asymptotic rigidity, and the positive supermultiplicative version | The analytic/Ramsey/Gram argument supplying its asymptotic premise |
| `WernerTwoCopy.lean` | 7 | Complex trace–Hilbert–Schmidt inequality, exact scalar maximum, endpoints, and branch threshold | Matrix reshaping, physical endpoint realization, and asymptotic interpretation |

The supplied source files contain 835 original named theorem/lemma declarations. The larger declaration count in the axiom audit includes generated auxiliaries, definitions, and compiler-produced constants and should not be advertised as that many independent new scientific results. The axiom audit found only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` dependencies among research-owned declarations. The actual command outputs and theorem assumptions are included with the formal project.

The separate `Transfer.lean` line remains conditional on its explicit Werner operational premise. No cross-project import of the external distillation proof has been silently substituted for that premise. A source folder called `formalbridge` in the old archive contains mathematical prose; its name is not evidence that the file is a Lean proof.

| Verification layer | Result in this revision | Interpretation |
|---|---|---|
| Lean release | 21 files compile; exhaustive axiom audit and fresh kernel replay pass | Formal correctness of the compiled statements under their explicit hypotheses |
| Original source manifest | All 224 listed files match their recorded SHA-256 hashes | Source integrity |
| Original full replay | All 72 jobs pass | Exact, interval, and numerical checks as classified in their scripts |
| New Bell verifier | 40 certificates and 114 completion examples pass | Exact rational finite evidence |
| New tensor diagnostics | 168 covariance cases and 36 two-site contraction cases pass | Floating-point tests of delicate identities, including nonadjacent blocks |
| New memory diagnostics | 24 extensions and 120 factor-order identities pass | Noncommuting numerical checks of the recovery/resolvent formulas |
| New privacy-block reconstruction | Six exact rational cases pass | Confirms the narrow objection to one specified external arXiv-v2 substitution |
| Numerical counterexample search | No candidate in 16 sampled PSD cases | A limited search using lower-bound optimizations, not a global certificate |

The replay environment was Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, and python-flint 0.8.0. The archive originally recorded Python 3.12.14 and python-flint 0.9.0. This difference is disclosed rather than calling the run byte-for-byte identical. The successful arithmetic checks and their outputs are preserved. See [REPRODUCING.md](REPRODUCING.md).

## 5. The rest of the supplied research

All original files are included, and the claim registry maps them into research families. A complete audit of one paper does not transfer automatically to its extensions. The statuses below are substantive scope decisions.

| Research family | Current state | Specific next mathematical obligation |
|---|---|---|
| General PPT distillation computability | Separate revised manuscript and detailed bounded audit supplied | Independent scrutiny of the new inverse-polynomial construction and booster; no end-to-end formal certificate |
| General PPT formation and conversion | Proposed theorems retained in full | Simultaneous ordinary/PPT cone approximation and the quantum mean-to-product conversion; promised boundary cases for the two-matrix extension |
| Unknown correlations and reset | Proposed theorem track with recorded scope limits | Uniformity of the recovery estimate, accessible purification assumptions, and the global trace-norm conversion |
| Gaussian finite-error Bell law and Airy refinements | Separate asymptotic extensions | Positive-coefficient repair at the required scale; the finer Airy assertions have additional estimates explicitly left open in the notes |
| PPT-assisted channel activation and detuning | Explicit finite arithmetic replayed; asymptotic argument retained | Uniform conversion of the scalar potential to a protocol and the odd-denominator/detuning analysis |
| Joint Pauli measurements and Ising boundary | Separate written proof with finite replay | The state–measurement equivalence, open-chain transfer inequality, and extra finite-ring slope argument |
| PPT privacy one-third bound | Existing finite matrix formalization; fresh focused operational audit found no gap | Formalize the written Uhlmann, transcript, Choi-rank and typical-projection links; separately review the full attaining family |
| Perfect private alphabet/Page-deficit law | Proposed sharp asymptotic law with finite ingredients checked | Uniform capacity upper bound for arbitrarily entangled uses and the resolvent/compression lower comparison |
| Spectral ambiguity and six-qubit/tree examples | Exact finite constructions and formal components retained | Distillability/key conclusions that invoke recent external Werner results retain those explicit premises |
| Feedback, hidden sources, and phase-channel capacity | Several independent written arguments and checked finite examples | Uniform entropy-loss/conditioning estimates, operational error conventions, and claimed infinite-use rates |
| Catalysts | Exact finite protocols and scope-separated candidate theorems | Every-outcome return requirements, integrability/entropy assumptions, and any infinite-dimensional limiting claim |
| Finite-group topology and replica tests | Original report, formal finite results, and arithmetic checks retained | Broader braid/replica critiques and asymptotic circuit-ensemble extensions need their own review; the finite counterexample has a narrower target |

The general computability proposals are not dismissed merely because they are large. The follow-up audit found that the distillation booster does pay the near-identity partial-transpose norm cost, and that the cited positivity theorems have concrete hypotheses which the notes address. A complete independent evaluation of those analytic bridges is still a separate project. The precise assessment is in the accompanying general-rate audit memo.

The additional PPT-privacy audit materially improves the status of that upper-bound argument. It checks the correspondence between the existing Lean cubic measurement inequality and squared key fidelity, the preservation of support-rank bounds on each normalized public transcript branch, the channel argument's rare Choi substitution, and the exponential typical-projection estimate. No missing heralding-probability factor or entropy-conditioning error was found. The attaining family and all further refinements were not independently rebuilt, so this remains a separately scoped result rather than a fourth fully rewritten manuscript.

That audit also independently confirms a narrow inconsistency already flagged by the original notes: the specified substitution in Rutkowski et al.'s inspected arXiv-v2 formulas produces a negative partial-transpose expectation. At key and local shield dimensions both two, the normalized full-state witness is exactly \(-1/12\). The new checker reconstructs the rational matrix and verifies six examples. The final journal text was not accessible for comparison, so the finding is expressly limited to the inspected preprint formulas. See [reviews/PPT_Privacy_Audit.md](reviews/PPT_Privacy_Audit.md).

Several original notes already identify failed generalizations or unresolved endpoint cases. Those records remain authoritative. In particular, bounded numerical searches in the six-qubit endpoint problem do not establish undistillability for every tensor power, and finite coefficient checks do not prove a limiting distribution. The registry preserves these limitations.

## 6. Publication recommendation

The revised repetition, Bell, and general-distillation manuscripts can now be circulated as explicit mathematical submissions for review, with the included reproducibility material. Their introductions state the actual operational models and distinguish the closest prior results. Their proofs are substantially easier to challenge, and the formal scope can be inspected without reconstructing the research history.

The repetition paper has particularly broad potential significance. If its central theorem is correct, the universal half-exponent statement and dimension-independent CEMI consequence address clearly identified prior questions. The general-distillation paper targets a comparably consequential computability question through a different analytic route. The Bell paper has a narrower target and a particularly useful finite certificate layer, making it a good parallel review target independent of both general theorems.

Further Lean work should prioritize closing interfaces that already have exact finite statements: the finite quantum formation program and its block completion, followed by the Werner matrix contraction/endpoint bridge. Formalizing the full Ramsey and analytic obstacle arguments is a much larger task. Adding isolated arithmetic lemmas would increase a declaration count without proportionally increasing confidence in the central conclusions.

The present release is a publication-candidate package, not an announcement that every theorem in the archive is established. It gives a reviewer the proofs, the strongest checks completed here, the nearest literature, and the exact places where the remaining work lies.
