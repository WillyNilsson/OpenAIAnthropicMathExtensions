# Bounded primary-literature comparison: observation thresholds

**Reviewed source:** `WillyNilsson/OpenAIAnthropicMathExtensions` at `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3`, `research/observation-thresholds/observation.tex`. Review performed 14 December 2026. This is a bounded literature comparison, not a priority determination or verification of the cited proofs. No manuscript or remote files were changed.

## Finding for the supervisor

The manuscript already limits its novelty claim appropriately in TeX 13461–13514: it credits orbit recovery, spectrum testing, moment methods, character fluctuations and quantum LAN, explicitly disclaims priority, and distinguishes its fixed-base side-information problem. The proposed full combination was not found verbatim in the primary papers checked. That observation does not establish novelty.

Two **concrete, close missing attributions** should be added before strengthening the Hexagon positioning:

1. **Childs–Harrow–Wocjan:** the scalar order-two fixed-base example and the operation of adjoining a maximally mixed register followed by one common Haar unitary already occur in their work.
2. **Acharya–Issa–Shende–Wagner:** the exponent `2−2/r` is an established integer-Rényi estimation exponent; their theorem directly supplies the scalar upper bound for fixed diluted base states.

Quantum U-statistics and modern quantum LAN also deserve more precise methodological comparison. These are attribution and positioning findings; they are not counterexamples to Theorems 76, 78, 82 or 84.

## Exact manuscript target

| Target | Hypotheses that matter for comparison |
|---|---|
| Theorem 76; TeX 12123–12140 | Two fixed finite-dimensional base states on `C0E`; append `I_L/L`; one Haar frame on the enlarged laboratory persists over all copies; calibrated quantum side information remains available. The first unequal open cyclic moment has order `r`, giving fixed-error cost `Θ(L^(2−2/r))`. |
| Theorem 78; TeX 12567–12616 | Fixed-dimensional compact parameter family, common lower open moments, common side reduction `η`, and `[M_r,η^(⊗r)]=0`. At the critical scale, measurement/randomization and reverse preparation approximate the full experiment, with uniform TV/trace-norm errors. The `M_r` need not mutually commute. |
| Theorems 82 and 84; TeX 13060–13089 and 13241–13278 | A specified Bell-label construction supplies one weak calibrated bit **on every preparation**, through the same channel under either source, with fair marginal under both. The cost is `Θ(min(L/ε,L^(2−2/r)))`; the two-scale limit uses `ε→0`, finite `m/L^(2−2/r)` and finite `mε/L`. |

The third claim is not a one-off bit identifying the hypothesis or supplying a missing frame. The 73.16% to 80.11% example is a particular asymptotic prediction, not a finite-dimension or universal performance guarantee.

## Closest primary sources

### A. Exact special-case and scalar upper-bound precedents

**[Childs, Harrow and Wocjan, Weak Fourier-Schur sampling, the hidden subgroup problem, and the quantum collision problem](https://arxiv.org/pdf/quant-ph/0609110), Theorem 3, PDF p.4; Lemma 8, Eq. (36) and proof, p.10.**

Theorem 3 distinguishes `I_d/d` from an unknown rank-`d/q` normalized projector using `Θ(d/q)` copies at constant advantage. Taking `d=2L`, `q=2` gives precisely the scalar base pair `|0><0|` and `I_2/2`, diluted by `I_L/L`: its first different moment has order two and its cost is `Θ(L)`. Lemma 8's monotonicity proof explicitly adjoins `(I_q/q)^(⊗m)`, draws one Haar unitary in the enlarged dimension, and applies its common tensor power. This directly precedes the dilution operation in a special case. It does not supply the arbitrary-order quantum-side theorem or the Gaussian experiment comparison. **Direct citation absent.**

**[Acharya, Issa, Shende and Wagner, Measuring Quantum Entropy](https://arxiv.org/pdf/1711.00814), Theorem 1, PDF p.13; Algorithm 1 and Lemma 9, p.14; §4.2, pp.16–17.** Published as *Estimating Quantum Entropy* (2020).

For integer `r≥2`, Theorem 1 gives copy complexity `Θ(max{d^(1−1/r)/δ²,d^(2−2/r)/δ^(2/r)})` for estimating Rényi entropy to accuracy `δ`, with constants depending on `r`. The estimator uses a cycle character statistic after weak Schur sampling. **Direct inference for this manuscript:** `S_r(ρ⊗I_L/L)=S_r(ρ)+log L`. If fixed scalar bases have different `r`th power sums, their Rényi entropy gap is fixed. With `d=d0 L`, this prior estimator gives `O(L^(2−2/r))`. The converse constructs dimension-dependent spectra; it does not prove a matching lower bound for every fixed base pair. It also lacks arbitrary operator-valued side information. **Direct citation absent; the scalar exponent and upper bound should be attributed explicitly.**

**[O'Donnell and Wright, Quantum Spectrum Testing](https://arxiv.org/html/1501.05028v1), Theorems 1.9, 1.10 and 1.12; §§2.5–2.6.**

The paper already credits this source. Its rank-testing, mixedness-testing and Schur-statistic results are close scalar precedents. The rank-`R` versus rank-`R+1` regime uses a changing pair and shrinking relative separation; it is not the fixed-base all-orders law. Theorem 1.9 also points directly to Childs–Harrow–Wocjan.

### B. Moment matching and near-quadratic quantum lower bounds

**[Fanizza, O'Donnell and Wadhwa, Spectrum Estimation is Almost as Hard as Tomography](https://arxiv.org/pdf/2607.29680), Theorems 1.2 and 5.7; §6.** Checked v2, 14 September 2026.

Their random spectral ensembles are indistinguishable below `d^(2−4/(k+4))`, and the proof uses moment matching, Jucys–Murphy expansions and trace-distance control of averaged states. This closely precedes the exponent ladder and lower-bound strategy. The hard spectral ensembles are not a theorem about every fixed base pair with accessible quantum `E`. Existing attribution is appropriate; specify the relevant theorems when discussing what the new comparison adds.

**[Wang, A Unified Complexity Framework for Quantum Property Testing](https://arxiv.org/html/2608.02600v4), Definitions 3.1/3.3, Lemmas 3.2/3.4 and Theorem 4.2.** Checked v4, 29 October 2026. Initial access errors cleared during this review; the primary full text was ultimately read.

Lemma 3.2 bounds trace distance between Haar-averaged tensor powers of one-direction perturbations whose random scalar strengths match moments. Lemma 3.4 extends this to random spectral coordinates using a hybrid argument. Theorem 4.2 assumes at least logarithmically many matching moments and constructs difficult state ensembles for scalar functional estimation. Its proof works at the operator level, so “our lower bound concerns states rather than a Schur distribution” would not distinguish it. The displayed statements do not give the every-fixed-base-pair quantum-side law, two-way Gaussian approximation, or reported-bit crossover. Existing citation should be retained and sharpened to these statements.

**[Bakshi, Singh and Tan, Optimal spectrum estimation](https://arxiv.org/pdf/2609.30171), Theorem 1.1 and moment-estimator analysis.**

This gives spectrum-recovery upper bounds using polynomial moments and variance methods for an unknown spectrum. It supports the existing manuscript acknowledgement of moment estimation; the target and output differ from a fixed pair with calibrated quantum side information. No exact full-theorem overlap was identified here.

### C. Gaussian experiments and cycle statistics

| Primary source and location | Relevant established result | Comparison / attribution action |
|---|---|---|
| [Kahn–Guţă, 0804.3876](https://arxiv.org/pdf/0804.3876), Theorem 4.3 | Two-way uniform trace-norm channels for local i.i.d. models around a fixed faithful finite-dimensional state with separated eigenvalues; limit includes classical and quantum Gaussian factors. | Already cited. Two-way Gaussian equivalence is an established objective. The flagship's growing dilution dimension, repeated small eigenvalues and persistent-frame experiment prevent a direct application of this theorem as stated. |
| [Guţă–Butucea, Quantum U-statistics, 1004.2452](https://arxiv.org/pdf/1004.2452), Theorem 6.7; Corollary 7.1; Theorem 7.2 | Symmetric operator kernels under a fixed finite-dimensional i.i.d. state have Hoeffding decompositions and Hermite/CCR limits, with the first nonzero component determining normalization. | Missing useful methodological citation near cycle statistics and centered insertions. Moment/distribution convergence of a statistic does not itself give the full uniform experiment channels claimed here. |
| [Guţă–Jenčová, quant-ph/0606213](https://arxiv.org/pdf/quant-ph/0606213), §4, PDF pp.24–25 | The CCR symplectic form is proportional to `tr(ρ[A,B])`; operators commuting with the reference density give a classical Gaussian factor, without requiring mutual operator commutation. | Missing useful conceptual attribution for the mechanism behind the manuscript's commutation hypothesis; different experiment, so not an automatic corollary. |
| [Fujiwara–Yamagata, 2209.00832](https://arxiv.org/pdf/2209.00832), Definition 2.2, Theorem 2.4, Example 2.1 | A q-LAN and D-extendible sequence has a Gaussian asymptotic representation of convergent measurement laws; the framework permits non-i.i.d. sequences. | Missing modern comparison. Non-i.i.d. status or Gaussian score convergence alone is insufficient positioning. Their theorem is not itself the flagship's compact-uniform TV plus reverse preparation statement. |
| [Śniady, math/0501112](https://arxiv.org/pdf/math/0501112), Theorem/Definition 3.1, Corollary 3.3, Example 3.5 | Gaussian character fluctuations, including tensor-power/Schur–Weyl examples with varying representation dimension. | Already cited. Do not frame Gaussian cycle fluctuations or varying dimension alone as new. |

The separate `lan-notes.md` records a more detailed hypothesis comparison, including the additional likelihood-ratio reference [Yamagata–Fujiwara–Gill, 1210.3749](https://arxiv.org/pdf/1210.3749), Theorems 2.9–2.10.

### D. Invariants, persistent symmetry and weak readout

**[Bandeira and collaborators, Estimation under group actions: recovering orbits from invariants](https://arxiv.org/pdf/1712.10163), Theorems 2.15–2.16.** Their classical model uses independently redrawn group actions with Gaussian noise. Required invariant degree determines a noise-power sample exponent. It is an appropriate conceptual attribution already present, but not the same persistent Haar/dilution experiment.

**[Hiai, Mosonyi and Hayashi, Quantum hypothesis testing with group symmetry](https://arxiv.org/pdf/0904.0704), model setup and Theorem 5.1.** Collective group-invariant measurements correspond to common-frame Haar averages of tensor powers. Theorem 5.1 treats an invariant alternative and asymptotic testing exponents in a fixed representation. Already in the bibliography; it would help to cite it directly when introducing the persistent symmetry model. **[Leifer, Linden and Winter, quant-ph/0308008](https://arxiv.org/pdf/quant-ph/0308008)** is also already cited and precedes multicopy permutation measurements of polynomial invariants.

For the weak-bit crossover, no exact matching primary theorem was located in the bounded targeted search. A related classical example is **[Abbe and collaborators, Multireference Alignment is Easier with an Aperiodic Translation Distribution](https://arxiv.org/pdf/1710.02793)**: nonuniform action distributions can make lower moments informative and change the noise exponent. It has neither the per-preparation calibrated report nor the quantum `min(L/ε,L^(2−2/r))` law. This analogy should not be presented as an exact overlap. The weak-readout literature search was less complete than the spectrum/LAN comparison, so priority remains especially unresolved there.

## Positioning and next steps

A defensible short description is:

> A proposed fixed-base extension of invariant spectrum testing to accessible quantum side information under maximally mixed dilution, with a strong classical Gaussian limit under an explicit side-moment commutation condition and a per-preparation weak-readout crossover.

Before a stronger novelty statement, add the two direct scalar precedents above and Guţă–Butucea; sharpen the Wang and LAN theorem-level comparison; retain the manuscript's no-priority statement. Avoid broad claims to invent the dilution operation, the `2−2/r` exponent, moment-degree/sample-complexity correspondence, two-way quantum Gaussian approximation, or non-i.i.d. quantum LAN. A full fixed-pair lower-bound comparison, operator-valued side-information comparison, and broader readout search remain useful next literature tasks.

This review did not establish that the flagship theorem is already known, did not establish that it is new, and did not upgrade its scientific verification or venue status. Primary references were read at the indicated statements and proof passages; no independent human review is implied.
