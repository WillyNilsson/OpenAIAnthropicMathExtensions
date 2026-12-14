# What must a quantum memory preserve?

| Question | Written argument | Replay |
|---|---|---|
| When does a hidden phase become readable, and what must be stored? | [Hidden phases and quantum memory](frames.pdf) · 24 pages · [TeX](frames.tex) | [Exact checks](frames_check.py) · [Scope](frames-admission.json) |
| What happens when the message rate falls just below the entropy? | [Blind compression at the entropy boundary](boundary.pdf) · 21 pages · [TeX](boundary.tex) | [Exact checks](boundary_check.py) · [Scope](boundary-admission.json) |
| What does it cost to retain a whole sample at a given accuracy? | [Quantum and classical memory for identical copies](memory.pdf) · 41 pages · [TeX](memory.tex) | [Exact checks](memory_check.py) · [Scope](memory-admission.json) |
| When can a classical record replace the observation? | [When does a classical record suffice?](limit.pdf) · 39 pages · [TeX](limit.tex) | [Exact checks](limit_check.py) · [Scope](limit-admission.json) |

These are written arguments with reproducible finite checks. The research is directed by Willy Nilsson. GPT-6.3 Astra and Claude Fable 5.2 contributed to specific earlier results as identified in the papers. AI readings, including the latest reading of the optical and finite-register sections of the [prior revision](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/4d98a47a8492990beff3746230465c6a8e09c3c2), have limited scope. No human peer review, general Lean verification or claim of established priority is implied.

## Hidden phases and quantum memory

A group of possible states may have a common classical sector label, with a different pure state left inside the sector. [Theorem 1](frames.pdf#page=2) gives the exact quantum size by connecting alternatives with nonzero overlap within each sector and taking the largest dimension of any connected span. The converse allows the recovery channel to redistribute sector probabilities. [Theorem 2](frames.pdf#page=5) gives a quantitative criterion on $K+1$ alternatives for arbitrary diagonal phase families of bounded relation rank. The observation can retain a genuine quantum component even after averaging an unknown frame.

[Theorem 5](frames.pdf#page=11) gives two families with matching pure-state cut spectra across all the specified parties, calibrated Gram matrices, two-copy pairwise root fidelities and many ordered product traces. Both first differ internally after two preparations with fixed diagonal frames. Exact recovery in each costs half a qubit per coordinate up to rounding. At vanishing error one admits sublinear quantum storage, while the other needs **0.0196 qubits per coordinate**. This is a distinction between the two whole families. Their averaged density matrices have not been asserted equal.

### Reading a noisy ring

The original ChatGPT research team under Willy Nilsson’s direction in Crackpot Lab 005 and 006 supplied the cycle model, the first nonzero invariant, the count-fiber analysis, sample lower bounds, calibration and renewal arguments. Their model is restated with permission. The [full noisy experiment](frames.pdf#page=13) has $L$ qubits per ring and order $L^3$ linked spatial blocks at fixed depolarizing retention. The first difference occurs at $L/2$ copies. [Theorem 7](frames.pdf#page=14) matches the collective sample lower bound of order $L^2/\log L$ with single-qubit measurements. [Theorem 8](frames.pdf#page=17) matches the necessary persistence scale $L^2/(\log L)^2$ for polynomially many arrivals even when common frame resets are hidden. The proof does not cover clocks that reset separately at different sites.

[Theorem 9](frames.pdf#page=18) studies **ideal diagonal phases** instead. The random count sectors converge to marked Poisson observations. At parameter $1/256$ their limiting one-bit root fidelity agrees with the unflagged comparison below. [Corollary 11](frames.pdf#page=21) gives a different storage rate, between 0.0658403389 and 0.0658403390 qubits per sign. The [rate proof](frames.pdf#page=9) allows arbitrary transitions between the sector input and output labels. This rate is not asserted for the noisy Haar experiment.

## Blind compression at the entropy boundary

The sender receives signals drawn independently from a known ensemble. A referee keeps the labels. The performance measure is joint squared fidelity on the full block. This differs from the unknown identical-input experiment.

- [Theorems 1–3](boundary.pdf#page=3) give three boundary scales for a classical register with an inaccessible, potentially quantum reference. A supported substitution gives width $\sqrt n\log n$. When all support changes leak information, nonuniform probabilities give a $\sqrt n$ scale. Uniform probabilities can give discrete steps on the $\log n$ scale. The statement specifies excluded endpoints.
- [Lemma 4](boundary.pdf#page=4) is a finite matrix bound behind the shared randomness comparison. A simple list argument would miss a factor of two. At error probability $1/4$ in the binary source model, the example on [page 1](boundary.pdf#page=1) has limiting squared fidelity $e^{-4/3}$ without shared randomness and $e^{-1/3}$ with enough shared randomness at the same message size.
- [Theorem 7](boundary.pdf#page=12) bounds the decay for general mixed ensembles as the rate approaches the boundary, a question singled out in [Kuroiwa, Section VI](https://arxiv.org/pdf/2609.38328#page=22). It uses that paper’s Lemma 5. [Theorem 9](boundary.pdf#page=17) gives sharp curves for six noncommuting states in two resource models using [qubit hypercontractivity](https://arxiv.org/abs/1210.8412). It does not settle all intermediate entanglement budgets.

## The earlier finite-error and limit studies

[Read the 41-page proof](memory.pdf) · [Theorem 1 and Corollary 2](memory.pdf#page=2) · [TeX](memory.tex) · [Exact checks](memory_check.py) · [Literature and scope](memory-admission.json)

This is a research candidate with a written proof. Its novelty and mathematical correctness need independent scrutiny. It has no Lean certificate or human review. Willy Nilsson directed the work. ChatGPT/Codex developed the mathematics, wrote the notes and implemented the checks. GPT-6.3 Astra suggested the bounded-rank extension, the exact full-rank orbit argument and spin integral identities while reviewing the first version.

## A separation between sublists and entire families

[Theorem 16 in the second note](limit.pdf#page=34) asks whether small groups of quantum states tell us how much memory the whole set needs. In every sequence of dimensions $d_n$ tending to infinity, even arbitrarily slowly, set $t=\min(d_n-1,n)$. We give a family of $2^{\lfloor t/2\rfloor}$ pure states. A sample is $n$ copies of **one** member. The family has two properties.

- **Every sublist of size at most $2^{t/512}$** admits a classical reconstruction scheme with exponentially small error. The scheme knows the sublist.
- **The full list** has a threshold of $h_2((1-e^{-1/32})/2)\simeq 0.114668$ qubits per sign. Below that rate by a fixed amount, even with unlimited classical data, the best worst-case trace distance tends exponentially to one. Above it by a fixed amount, the error tends exponentially to zero. The statement leaves the boundary rate open.

The two claims use different properties of a binary code. Its distance separates candidates. The distance of its dual makes the fidelity average over a restricted set of signs equal a sum over binary differences. [Pages 35–36](limit.pdf#page=35) prove the threshold. In fixed dimension there is a positive result in the other direction, described below. The constant belongs to this particular construction.

## A test of Namiki’s optical memory conjecture

[Theorem 12 on page 17](memory.pdf#page=17) gives a proposed proof of the upper bound in [Ryo Namiki’s Eq. (20)](https://arxiv.org/abs/1511.03321). An optical device receives a coherent state drawn from a Gaussian distribution of inverse width $\lambda>0$. It aims at the coherent state of amplitude multiplied by $\sqrt\eta$. With quantum dimension at most $k$ on each branch and arbitrary classical storage, put $s=\eta/(1+\lambda)$.

The claimed upper bound on the average squared fidelity conditioned on success is the largest eigenvalue of the $k$ by $k$ matrix

$$
G_{ij}=\frac{1}{1+s}\binom{i+j}{i}
  \left(\frac{\sqrt{s}}{1+s}\right)^{i+j},\qquad 0\le i,j< k .
$$

Namiki gave a successful finite filter at that value. Our proof uses [an ordered factorization inequality](memory.pdf#page=17) and [De Palma’s Husimi majorization theorem](https://arxiv.org/abs/1703.02552) to bound **all** rank-constrained operators. It does not impose a definite photon-number difference. At every fixed finite Gaussian prior and $k>1$ we further predict a **strictly lower deterministic supremum**. [Pages 20–22](memory.pdf#page=20) prove the strict gap through the structure of the maximizing inputs and a compactness argument. Its exact size remains open. At effective gain one and $k=2$ the conditional value is $(3+\sqrt5)/8$.

### How often can an optimal filter succeed?

For $k=2,\lambda=1,\eta=2$, scaling Namiki’s centered filter permits success about 69.10% of the time. This is the probability of reporting success, distinct from the conditional fidelity of about 65.45%. With the same conditional fidelity and the same two-level bound, [Theorem 16 in the first note](memory.pdf#page=24) gives the following bracket for the largest possible success probability.

$$
0.9838990923299458470338 < P_* < 0.9838990923299458470339 .
$$

Five radii with 256 phases each achieve the lower bound. The upper bound covers all displacements and photon levels. The [integer certificate](memory_check.py) checks this twice using Bernstein subdivision and a separate calculation in the quadratic field with interval Taylor bounds. The analytic reduction from arbitrary operations to displaced seeds is in [Theorem 15](memory.pdf#page=22). [Theorem 17](memory.pdf#page=25) requires infinitely many radii for exact attainment. [Theorem 18](memory.pdf#page=27) derives the rate of failure from the real and complex roots of a Laguerre polynomial combination at fixed effective gain.

[Theorem 19](memory.pdf#page=32) gives the finite spin version for different numbers of input and output copies. [Theorem 20](memory.pdf#page=33) gives the leading constant $j_{0,1}^2/4$ at low relative memory, where $j_{0,1}$ is the first positive zero of the Bessel function $J_0$. With $n$ pure qubits and $n$ quantum levels available, one short of the full symmetric space, the minimum trace loss is asymptotic to $1/(n\log n)$.

[Theorem 22](memory.pdf#page=36) proves the sharp one-mode rank bound for the squared commutator with the annihilation operator, including the equality cases, following a conjecture from Claude Fable 5.2.

These results need independent examination. The [script](memory_check.py) checks 1,200 rational integrals that mix photon-number sectors including 400 complex products, 9,800 two-dimensional ordered splits, 85 finite stochastic kernels and 385 eliminations of unused levels. It also encloses the optimal conditional value for six leading block sizes using integer matrix multiplication. A rank-one matrix can have a diagonal part of rank six, so a restriction to photon-number sectors alone would need additional justification.

## Storage for all identical inputs

An encoder receives $n$ copies of one unknown $d$-dimensional mixed state. It retains one of $M$ classical letters and a quantum register of dimension $D$. A decoder must recover the entire block to worst-case trace distance at most $\epsilon$. It need not preserve an outside purification. The input state may be singular, pure or have repeated eigenvalues.

For fixed $d\ge 2$ and sufficiently small error, write $R=\min(n,1/\epsilon)$, with $R=n$ at zero error, and $p=d(d-1)/2$. The proposed necessary and sufficient thresholds, up to multiplicative constants depending only on $d$, are

$$
D\gtrsim R^p,\qquad MD\gtrsim n^p(nR)^{(d-1)/2}.
$$

Both can be attained in a single scheme. For qubits, requiring error of order $1/\sqrt n$ costs $\frac12\log_2 n+O(1)$ qubits even with unlimited classical storage. At this split $\frac54\log_2 n+O(1)$ classical bits suffice. For vanishing error at any speed, the number of qubits must diverge. It can diverge arbitrarily slowly if the total memory also exceeds $\frac{d^2-1}{2}\log_2 n$ by a diverging additive term.

[Section 10](memory.pdf#page=14) gives the corresponding exponents when the rank is at most $r$ with unknown support. The exact zero-error problem on a single noncentral orbit reduces to a packing of the representation dimensions.

### What changed from the earlier literature

[Yang, Bai, Chiribella and Hayashi](https://arxiv.org/abs/1701.03372) studied the leading cost of quantum population coding. [Hayden, Maloney, Wang and Yang](https://arxiv.org/abs/2610.06742) studied compression for a known spectrum, obtaining an additive constant under their hypotheses. Their Cartan transfer maps occur in our proof. [Hayashi and Tan](https://arxiv.org/abs/1612.02542) studied approximate classical sufficient statistics. Our candidate contribution is the simultaneous dependence on sample size and recovery error, with uniformity through degeneracies. We do not claim new leading logarithms or a new cloning channel.

## Targets for independent checks

1. **Quantum converse.** [Section 4](memory.pdf#page=5) uses a rank bound on each Kraus operator, the top spectral projector and the Nash inequality on flags. Check why averaging the dimension ratios is accurate to order $\epsilon+1/n$. Taking their absolute deviations would lose a square root.
2. **Total dimension.** [Section 2](memory.pdf#page=3) uses nearby commuting changes of probabilities and transmits fluctuations of the counts inside each center of a packing. Check both the posterior inequality and the gentle center measurement.
3. **A short first target for formalization.** [Lemma 5](memory.pdf#page=8) compares both directions of the Cartan channels by the ratio of the dimensions alone. The mathematical bridge is the actual intertwining isometry, its partial trace, and the character inequality. A trace inequality on numbers supplied as hypotheses would cover only one step. The formalization specialist’s [first priority](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12) is preserved.
4. **Uniform error.** Check [the full lattice argument](memory.pdf#page=9) including near-zero counts and small adjacent gaps. The decoder uses triangular interpolation in both directions. Deterministic binning does not have the same second-difference guarantee.
5. **Finite storage.** [Section 7](memory.pdf#page=11) first makes a covariant measurement, then retains only a finite cell and a bounded-height subspace. Check that the continuum outcome is discarded and that the rank is uniform across all shapes.

### Reproduce

From this directory use Python 3.11 or later with no third-party packages.

~~~sh
python3 -I -S -B memory_check.py
python3 -I -S -B limit_check.py
python3 -I -S -B frames_check.py
python3 -I -S -B boundary_check.py
~~~

The first script checks character inequalities by direct branching, 605 spin conversions, 15 pairs of matrix inequalities in dimensions three through five, rounding and posterior identities, and 35 pairs of exact coherent-state losses. The [workflow](../../.github/workflows/quantum-memory.yml) also rebuilds all four PDFs with a pinned compiler, checks their logs and compares the bytes. These tests cover finite instances. They do not measure an experimental device or prove the general coding law.

## When can an entire quantum experiment be stored classically?

[Read the 39-page limit argument](limit.pdf) · [TeX](limit.tex) · [Finite checks](limit_check.py) · [Prior work and scope](limit-admission.json)

Start with fixed candidate states, add an independent maximally mixed $L$-level factor and conceal the whole enlarged laboratory with one Haar unitary reused on each copy. Suppose all cyclic contractions below order $r$ agree, keeping the remaining system open. At $m\sim c L^{2-2/r}$ with $0<c<\infty$, [Theorem 1](limit.pdf#page=2) identifies a proposed statistically equivalent experiment made of classical normals and displaced thermal oscillators.

A classical record can preserve the entire family exactly in the limit if the **differences** of the order-$r$ operators commute with the tensor power of the common side reduction. If this condition fails, any prescribed bounded quantum register fails, even with unlimited classical data. Any arbitrarily slowly diverging quantum dimension suffices. This concerns preserving an observation for future use. A particular binary decision can still be recorded in one bit.

- [Page 3](limit.pdf#page=3) gives a full-rank separable example with the same global spectrum and both local reductions.
- [Pages 8–15](limit.pdf#page=8) treat the relative likelihood, both simulation channels and the obstruction for a fixed quantum memory.
- [Page 16](limit.pdf#page=16) treats two hidden frames. Three fixed extra labels retain the transition even when both laboratories have unknown bases. A separate Bell application shows why an arbitrarily small local reset can change the memory requirement.
- [Pages 18–21](limit.pdf#page=18) give a local commutator criterion for arbitrary sets of ordinary full-rank states with a uniform lower eigenvalue bound, including a continuous curve of pairwise noncommuting states recoverable from a classical record.

### All ranks and all fixed quantum sizes

For ordinary identical inputs in **fixed local dimension**, [Theorem 8](limit.pdf#page=21) tests whether the state can be reconstructed from a classical record with vanishing error. For any changing families take the largest difference between the following two overlaps raised to the $n$th power.

$$
\delta_n=\sup_{\rho,\sigma}\left(\|\sqrt\rho\sqrt\sigma\|_1^n-(\operatorname{tr}\sqrt\rho\sqrt\sigma)^n\right).
$$

The criterion is $\delta_n\to0$. This includes rank changes. [The Poisson counterexample](limit.pdf#page=25) shows why the earlier local commutator statistic fails without the uniform lower eigenvalue bound. [Theorems 12 and 13](limit.pdf#page=27) test each fixed number $K$ of quantum levels with an alternating matrix polynomial of degree $2K$. The necessity bound is explicit. The converse uses a compactness argument, so it gives no efficient error estimate. [Page 31](limit.pdf#page=31) reduces the word average to a finite matrix calculation. For pure inputs, [Corollary 14](limit.pdf#page=32) gives a simpler test using $K+1$ points.

The checks compare 6,141 ordered thermal words with independent number-basis calculations, 252 direct finite tests with overlap counting, and 417 rotated matrix units with the reverse-channel normalization. Further checks exercise oriented three-cycles, eight full-rank qutrit states, an algebraic evaluation of the random-word statistic, and nine sign-code averages over 2,048 words. The general theorems remain unformalized. Astra and Codex independently identified the commutation-of-differences criterion while inspecting the earlier classical result. Astra later proposed the rare-event example and the success optimization. Fable reviewed earlier notebook arguments and independently found the Laguerre description and the leading Bessel constant. The notes credit the specific arguments. No independent human review or claim of established originality is made.

### Relation to the observation research

The motivation came from distinguishing the ability to make one optimal decision from retaining the entire observation for later use. The [earlier observation record](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/observation.pdf#page=159) hides one fixed local frame across preparations. The finite-error memory theorem uses ordinary identical copies. The companion limit note addresses the persistent-frame experiment. [Discovery PR #8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/8) and the [specialist’s PR #14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/14) stay on their original branches.

This is an isolated source contribution for supervisor review. There is no external submission or change to a registered proof claim.
