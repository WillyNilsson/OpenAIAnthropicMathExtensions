# How much of a sample must stay quantum?

[Read the 29-page proof](memory.pdf) · [Theorem 1 and Corollary 2](memory.pdf#page=2) · [TeX](memory.tex) · [Exact checks](memory_check.py) · [Literature and scope](memory-admission.json)

This is a research candidate with a written proof. Its novelty and mathematical correctness need independent scrutiny. It has no Lean certificate or human review. Willy Nilsson directed the work. ChatGPT/Codex developed the mathematics, wrote the notes and implemented the checks. GPT-6.3 Astra suggested the bounded-rank extension, the exact full-rank orbit argument and spin integral identities while reviewing the first version.

## A test of Namiki’s optical memory conjecture

[Theorem 12 on page 17](memory.pdf#page=17) gives a proposed proof of the upper bound in [Ryo Namiki’s Eq. (20)](https://arxiv.org/abs/1511.03321). An optical device receives a coherent state drawn from a Gaussian distribution of inverse width $\lambda>0$. It aims at the coherent state of amplitude multiplied by $\sqrt\eta$. With quantum dimension at most $k$ on each branch and arbitrary classical storage, put $s=\eta/(1+\lambda)$.

The claimed upper bound on the average squared fidelity conditioned on success is the largest eigenvalue of the $k$ by $k$ matrix

$
G_{ij}=\frac{1}{1+s}\binom{i+j}{i}
  \left(\frac{\sqrt{s}}{1+s}\right)^{i+j},\qquad 0\le i,j< k .
$

Namiki gave a successful finite filter at that value. Our proof uses [an ordered factorization inequality](memory.pdf#page=18) and [De Palma’s Husimi majorization theorem](https://arxiv.org/abs/1703.02552) to bound **all** rank-constrained operators. It does not impose a definite photon-number difference. At every fixed finite Gaussian prior and $k>1$ we further predict a **strictly lower deterministic supremum**. [Pages 20–22](memory.pdf#page=20) prove the strict gap through the structure of the maximizing inputs and a compactness argument. Its exact size remains open. At effective gain one and $k=2$ the conditional value is $(3+\sqrt5)/8$.

[Theorem 15](memory.pdf#page=22) gives the finite spin version for different numbers of input and output copies. [Theorem 16](memory.pdf#page=24) gives the leading constant $j_{0,1}^2/4$ at low relative memory, where $j_{0,1}$ is the first positive zero of the Bessel function $J_0$. With $n$ pure qubits and $n$ quantum levels available, one short of the full symmetric space, the minimum trace loss is asymptotic to $1/(n\log n)$.

These results need independent examination. The [script](memory_check.py) checks 800 rational integrals that mix photon-number sectors, 85 finite stochastic kernels and 385 eliminations of unused levels. It also encloses the optimal conditional value for six leading block sizes using integer matrix multiplication. A rank-one matrix can have a diagonal part of rank six, so a restriction to photon-number sectors alone would need additional justification.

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
~~~

The script checks character inequalities by direct branching, 605 spin conversions, 15 pairs of matrix inequalities in dimensions three through five, rounding and posterior identities, and 35 pairs of exact coherent-state losses. The [workflow](../../.github/workflows/quantum-memory.yml) also rebuilds both PDFs with a pinned compiler, checks their logs and compares the bytes. These tests cover finite instances. They do not measure an experimental device or prove the general coding law.

## When can an entire quantum experiment be stored classically?

[Read the 22-page limit argument](limit.pdf) · [TeX](limit.tex) · [Finite checks](limit_check.py) · [Prior work and scope](limit-admission.json)

Start with fixed candidate states, add an independent maximally mixed $L$-level factor and conceal the whole enlarged laboratory with one Haar unitary reused on each copy. Suppose all cyclic contractions below order $r$ agree, keeping the remaining system open. At $m\sim c L^{2-2/r}$ with $0<c<\infty$, [Theorem 1](limit.pdf#page=2) identifies a proposed statistically equivalent experiment made of classical normals and displaced thermal oscillators.

A classical record can preserve the entire family exactly in the limit if the **differences** of the order-$r$ operators commute with the tensor power of the common side reduction. If this condition fails, any prescribed bounded quantum register fails, even with unlimited classical data. Any arbitrarily slowly diverging quantum dimension suffices. This concerns preserving an observation for future use. A particular binary decision can still be recorded in one bit.

- [Page 3](limit.pdf#page=3) gives a full-rank separable example with the same global spectrum and both local reductions.
- [Pages 8–15](limit.pdf#page=8) treat the relative likelihood, both simulation channels and the obstruction for a fixed quantum memory.
- [Page 16](limit.pdf#page=16) treats two hidden frames. Three fixed extra labels retain the transition even when both laboratories have unknown bases. A separate Bell application shows why an arbitrarily small local reset can change the memory requirement.
- [Pages 18–20](limit.pdf#page=18) give a local commutator criterion for arbitrary sets of ordinary full-rank states with a uniform lower eigenvalue bound, including a continuous curve of pairwise noncommuting states recoverable from a classical record.

The checks compare 6,141 ordered thermal words with independent number-basis calculations, 252 direct finite tests with overlap counting, and 417 rotated matrix units with the reverse-channel normalization. The general theorems remain unformalized. Astra and Codex independently identified the commutation-of-differences criterion while inspecting the earlier classical result. The limit note credits the specific arguments. No independent human review or claim of established originality is made.

### Relation to the observation research

The motivation came from distinguishing the ability to make one optimal decision from retaining the entire observation for later use. The [earlier observation record](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/observation.pdf#page=159) hides one fixed local frame across preparations. The finite-error memory theorem uses ordinary identical copies. The companion limit note addresses the persistent-frame experiment. [Discovery PR #8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/8) and the [specialist’s PR #14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/14) stay on their original branches.

This is an isolated source contribution for supervisor review. There is no external submission or change to a registered proof claim.
