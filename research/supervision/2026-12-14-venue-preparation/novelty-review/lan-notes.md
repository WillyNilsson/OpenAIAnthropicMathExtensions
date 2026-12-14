# Bounded LAN and Gaussian-limit literature comparison

Source reviewed: observation-thresholds at ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3, especially Theorem 78 and the comparison section (TeX lines 12559–12625 and 13461–13514).

## Result

No exact prior theorem for the stated persistent-Haar dilution experiment was found in this bounded check. This is not a priority determination. Existing strong quantum LAN already supplies two-way uniform channels; quantum U-statistics already supply Hermite/CCR limits; and general quantum asymptotic representation theorems already allow non-i.i.d. sequences. The defensible positioning is the concrete model, hypotheses and strong trace-norm conclusion, not those general concepts by themselves.

The manuscript already cites Kahn–Guţă and Śniady. It does not cite Guţă–Butucea, Guţă–Jenčová, Yamagata–Fujiwara–Gill, or Fujiwara–Yamagata in this version (checked by names, titles and arXiv identifiers).

## Primary comparisons

### 1. Kahn–Guţă: existing citation; direct precedent for two-way channels

[Local asymptotic normality for finite dimensional quantum systems](https://arxiv.org/pdf/0804.3876), Theorem 4.3, PDF pp.16, 20–21.

The model is a fixed-dimensional i.i.d. local family \(\rho_{\theta/\sqrt n}^{\otimes n}\) around a fixed faithful reference with distinct eigenvalues, separated by a positive gap. The theorem constructs channels in both directions, uniformly on specified growing local parameter boxes, in trace norm. Its limit has a classical eigenvalue Gaussian factor and quantum displaced thermal factors for eigenvector directions.

**Comparison:** the two-way operational notion is established prior work. Theorem 78 uses fixed distinct base states, a growing diluted laboratory, and averaging of one persistent Haar frame. The cited theorem's fixed dimension and separated positive eigenvalues do not directly cover those states, whose diluted spectra have repeated eigenvalues tending to zero. A direct application would require an additional argument.

### 2. Guţă–Butucea: useful missing methodological citation

[Quantum U-statistics, arXiv:1004.2452v2](https://arxiv.org/pdf/1004.2452v2), Theorem 6.7, PDF pp.20–21; Corollary 7.1 and Theorem 7.2, p.23.

For a symmetric self-adjoint fixed \(r\)-site kernel under a fixed finite-dimensional i.i.d. state, the first nonzero Hoeffding component determines the normalization. The normalized statistic converges in moments to a symmetrized Hermite polynomial of CCR Gaussian variables. Nondegenerate kernels yield a Gaussian distribution, and order-two kernels have stronger distributional convergence. The displayed coordinate construction uses a faithful state with distinct eigenvalues (§4).

**Comparison:** this is a close precedent for symmetric operator sums, removal of lower-order contributions, and Hermite structure. It is not a theorem about an entire persistent-frame, growing-\(L\) statistical experiment or a pair of trace-norm simulation channels. It should be acknowledged near the cycle-statistic/insertion discussion, without suggesting its fixed-state moment theorem proves Lemma 80.

### 3. Guţă–Jenčová: useful missing context for classicality

[Local asymptotic normality in quantum statistics](https://arxiv.org/pdf/quant-ph/0606213), §4, PDF pp.24–25; Theorem 5.4, p.33; Definition 3.10, p.19.

The CCR symplectic form is proportional to \(\operatorname{tr}(\rho[A,B])\). The subspace \(H_\rho=\{A:[A,\rho]=0\}\) gives a commutative Gaussian factor, even though its finite-dimensional operators need not commute with one another. The paper also defines strong experiment convergence by deficiencies in both directions.

**Comparison:** the mechanism “commutation with the reference density removes the quantum symplectic part” is established. The flagship's condition \([M_r,\eta^{\otimes r}]=0\) is a concrete sufficient condition inside a different experiment; it is not automatically a corollary of this i.i.d. LAN theorem. Cite the conceptual precedent without claiming an exact theorem overlap.

### 4. Fujiwara–Yamagata: useful missing modern comparison

[Efficiency of estimators for locally asymptotically normal quantum statistical models, arXiv:2209.00832v2](https://arxiv.org/pdf/2209.00832v2), Definition 2.2 and Theorem 2.4, PDF pp.5–6; Example 2.1, pp.4–5.

Theorem 2.4 assumes a sequence is q-LAN and D-extendible, including a specified square-root-state characteristic-function condition. Any sequence of POVMs whose laws converge for every local parameter has a limiting POVM on the appropriate CCR Gaussian model. This applies beyond i.i.d. sequences; the authors explicitly allow a general diverging local scaling. It is not itself a compact-uniform TV/state-preparation theorem.

Example 2.1 has a scalar Gaussian-score limit yet additional testing information that cannot be reproduced by that scalar classical model.

**Comparison:** neither non-i.i.d. dependence nor a Gaussian score is sufficient positioning. The example does **not** contradict Theorem 78, which independently supplies the stronger likelihood and reconstruction argument. It supports the paper's stated distinction between a statistic CLT and full experiment equivalence.

### 5. Śniady: existing citation; representation-theoretic Gaussian fluctuations

[Gaussian fluctuations of characters of symmetric groups and of Young diagrams](https://arxiv.org/pdf/math/0501112), Theorem/Definition 3.1, Corollary 3.3, Example 3.5, PDF pp.9–14.

Character factorization conditions give joint Gaussian fluctuations of centered characters/free cumulants. Example 3.5 treats permutation action on tensor powers, including a varying tensor-space dimension and its Schur–Weyl interpretation.

**Comparison:** Gaussian cycle-character fluctuations and varying representation dimension are established. These results concern fluctuation laws; they do not supply operator-valued side information, signed-reference positivity, or a full pair of statistical simulation channels. The manuscript's reference is appropriate; the distinction should be made at the theorem level rather than by calling all growing-dimension Gaussian behavior new.

### 6. Yamagata–Fujiwara–Gill: additional background if expanding the LAN paragraph

[Quantum local asymptotic normality based on a new quantum likelihood ratio](https://arxiv.org/pdf/1210.3749), Theorems 2.9–2.10, PDF pp.10–11.

Theorem 2.9 is a quantum Le Cam third lemma under joint q-LAN conditions; Theorem 2.10 gives an i.i.d. q-LAN criterion from differentiability of a quantum log-likelihood ratio on a finite-dimensional model. It distinguishes its weak convergence framework from the strong channel-based approach and discusses limitations of earlier distinct-eigenvalue methods.

**Comparison:** useful for positioning likelihood-based Gaussian reductions, but no exact dilution/open-moment theorem was identified here.

## Suggested wording

“Two-way approximation of quantum experiments by Gaussian models is a standard objective of strong quantum local asymptotic normality. Quantum U-statistics also provide Hermite and CCR limits for symmetric operator sums. Here we establish a strong classical experiment limit for a different concrete model: fixed base sources diluted by a growing maximally mixed register, with one persistent Haar frame and quantum side information. The classical limit requires the stated side-moment commutation condition; the trace-norm insertion and reconstruction arguments are needed in addition to the score central limit theorem.”

For Hexagon, describe this as the proposed model-specific contribution and retain “we do not assert priority.” No broad “first two-way Gaussian approximation,” “first non-i.i.d. quantum LAN,” or “first Gaussian cycle statistic” claim is supported.

## Limits

This was a bounded primary-source check of the closest LAN/quantum U-statistic methods, not an exhaustive search. It does not establish that no exact predecessor exists, or verify each cited paper's proofs. The November 2026 paper arXiv:2611.19141 appeared in search results, but its primary page was inaccessible in this session; no conclusion about its detailed scope is used here. The parent reviewer handles spectrum testing, orbit recovery, and weak calibrated readout comparisons.
