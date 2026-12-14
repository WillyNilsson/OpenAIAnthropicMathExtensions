# How much of a sample must stay quantum?

[Read the 15-page proof](memory.pdf) · [Theorem 1 and Corollary 2](memory.pdf#page=2) · [TeX](memory.tex) · [Exact checks](memory_check.py) · [Literature and scope](memory-admission.json)

This is a research candidate with a written proof. Its novelty and mathematical correctness need independent scrutiny. It has no Lean certificate or human review. Willy Nilsson directed the work. ChatGPT/Codex developed the mathematics, wrote the note and implemented the checks.

## The claim

An encoder receives $n$ copies of one unknown $d$-dimensional mixed state. It retains one of $M$ classical letters and a quantum register of dimension $D$. A decoder must recover the entire block to worst-case trace distance at most $\epsilon$. It need not preserve an outside purification. The input state may be singular, pure or have repeated eigenvalues.

For fixed $d\ge 2$ and sufficiently small error, write $R=\min(n,1/\epsilon)$, with $R=n$ at zero error, and $p=d(d-1)/2$. The proposed necessary and sufficient thresholds, up to multiplicative constants depending only on $d$, are

$$
D\gtrsim R^p,\qquad MD\gtrsim n^p(nR)^{(d-1)/2}.
$$

Both can be attained in a single scheme. For qubits, requiring error of order $1/\sqrt n$ costs $\frac12\log_2 n+O(1)$ qubits even with unlimited classical storage. At this split $\frac54\log_2 n+O(1)$ classical bits suffice. For vanishing error at any speed, the number of qubits must diverge. It can diverge arbitrarily slowly if the total memory also exceeds $\frac{d^2-1}{2}\log_2 n$ by a diverging additive term.

### What changed from the earlier literature

[Yang, Bai, Chiribella and Hayashi](https://arxiv.org/abs/1701.03372) studied the leading cost of quantum population coding. [Hayden, Maloney, Wang and Yang](https://arxiv.org/abs/2610.06742) studied compression for a known spectrum, obtaining an additive constant under their hypotheses. Their Cartan transfer maps occur in our proof. [Hayashi and Tan](https://arxiv.org/abs/1612.02542) studied approximate classical sufficient statistics. Our candidate contribution is the simultaneous dependence on sample size and recovery error, with uniformity through degeneracies. We do not claim new leading logarithms or a new cloning channel.

## Targets for independent checks

1. **Quantum converse.** [Section 4](memory.pdf#page=5) uses a rank bound on each Kraus operator, the top spectral projector and the Nash inequality on flags. Check why averaging the dimension ratios is accurate to order $\epsilon+1/n$. Taking their absolute deviations would lose a square root.
2. **Total dimension.** [Section 2](memory.pdf#page=3) uses nearby commuting changes of probabilities and transmits fluctuations of the counts inside each center of a packing. Check both the posterior inequality and the gentle center measurement.
3. **A short first target for formalization.** [Lemma 5](memory.pdf#page=7) compares both directions of the Cartan channels by the ratio of the dimensions alone. The mathematical bridge is the actual intertwining isometry, its partial trace, and the character inequality. A trace inequality on numbers supplied as hypotheses would cover only one step. The formalization specialist’s [first priority](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12) is preserved.
4. **Uniform error.** Check [the full lattice argument](memory.pdf#page=8) including near-zero counts and small adjacent gaps. The decoder uses triangular interpolation in both directions. Deterministic binning does not have the same second-difference guarantee.
5. **Finite storage.** [Section 7](memory.pdf#page=11) first makes a covariant measurement, then retains only a finite cell and a bounded-height subspace. Check that the continuum outcome is discarded and that the rank is uniform across all shapes.

### Reproduce

From this directory use Python 3.11 or later with no third-party packages.

~~~sh
python3 -I -S -B memory_check.py
~~~

The script checks character inequalities by direct branching, 605 spin conversions, 15 pairs of matrix inequalities in dimensions three through five, rounding and posterior identities, and 35 pairs of exact coherent-state losses. The [workflow](../../.github/workflows/quantum-memory.yml) also rebuilds the PDF with a pinned compiler, checks its log and compares the bytes. These tests cover finite instances. They do not measure an experimental device or prove the general coding law.

### Relation to the observation research

The motivation came from distinguishing the ability to make one optimal decision from retaining the entire observation for later use. The [earlier observation record](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/observation.pdf#page=159) hides one fixed local frame across preparations. The proof in this directory uses ordinary identical copies and no such frame assumption. [Discovery PR #8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/8) and the [specialist’s PR #14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/14) stay on their original branches.

This is an isolated source contribution for supervisor review. There is no external submission or change to a registered proof claim.
