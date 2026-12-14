# Noisy Bell pair: publication revision and independent audit

**Review date:** 14 December 2026. **Reviewer:** a separate ChatGPT research pass, under Willy Nilsson's direction. This is internal AI review, not independent human peer review.

## Decision

The dephased-Bell problem is a coherent, focused manuscript with a complete proposed proof. I found no counterexample or definite logical obstruction in its central finite reduction, scalar obstacle construction, or positive-polynomial achievability argument during this review. The evidence supports releasing the revised argument for specialist scrutiny. It does not justify describing the asymptotic formula as independently established or end-to-end formally verified.

The strongest publication unit consists of the exact finite PPT formation program, the mean-to-product Fourier filtering lemma, the scalar asymptotic formula, the critical half-pair evaluation, and the strong converse. These results have a single dependency chain. The general matrix computability, Gaussian second-order, channel activation, and measurement/Ising proposals have their own substantial proof obligations and are not dependencies of this focused manuscript.

## Concrete deliverables

`bell/noisy_bell_formation.tex` is a standard article manuscript with numbered theorems, complete central proof, and twelve bibliographic references. It replaces the custom presentation format with a conventional research paper. Its human author is Willy Nilsson, with explicit credit that ChatGPT/Codex developed the mathematics and code under his direction. It contains:

1. The operation class and global trace-distance error definition.
2. The exact finite optimal-error theorem for arbitrary sign laws, including subnormalized candidates and off-support physical output completion.
3. A constructive mean-to-product filtering theorem.
4. The full subharmonic barrier construction, including boundary regularity and limit order.
5. The positive-polynomial approximation argument with normalization and moving-point upper bounds.
6. Achievability using only first derivatives of convex log generating functions, followed by the filtering theorem.
7. An explicit inverse-tangent-integral calculation at the half-pair point, the strong converse, and comparisons to known rates.
8. The finite rational dual certificate and the elliptic derivative/reciprocity formulas.

`bell/verify_bell_certificates.py` is a new independent finite verifier. It uses only Python's standard library. The recorded result is `bell/independent_bell_checks.json`.

Run from the original extraction root:

```bash
python work/bell/verify_bell_certificates.py \
  --certificates research_kit/coin-certs.json \
  --output work/bell/independent_bell_checks.json
```

The TeX source has been proofread. The system `pdflatex` executable could not compile because its format file is missing; the parent pass will typeset with the available Tectonic runtime and inspect the resulting PDF.

## Mathematical improvements

### A simpler achievability argument

The original main note obtains low-variance blocks by selecting a small tilt where the second derivative of an approximating log polynomial is small. That route is plausible but adds an unnecessary layer to the proof. The independent filtering result already present in `price_audit/coin.md` is stronger for this purpose: any fixed block with exactly the target mean suffices, regardless of its variance.

I integrated that result into the main proof. Repeat the fixed block, locate a moderately likely count by Chebyshev and pigeonhole, apply a positive trigonometric filter, use an independent binomial reserve, and finally symmetrize. The filter has logarithmic Fourier cost of order N^(3/4), while the output error tends to zero at an explicit rate relative to the chosen block. The polynomial theorem now needs to deliver only a nearly correct mean and an exponential Fourier bound. Convex first-derivative convergence after a fixed positive tilt supplies those; a short independent reserve corrects the mean exactly. This also makes the order of limits explicit.

### An additional exact check of the critical value

At b=1, direct integration gives

\[
a_1(x)=\frac{\cosh x}{\pi\sinh x}\arctan(\sinh x),\qquad
h_1(x)=\frac1\pi\operatorname{Ti}_2(\sinh x).
\]

The identity

\[
\operatorname{Ti}_2(z)-\operatorname{Ti}_2(1/z)=\frac\pi2\log z
\]

follows by differentiation and evaluation at z=1. It yields the asymptotic constant h_1(x)-x/2→−(log 2)/2. This independently checks the half-pair normalization without relying on the contact-point argument in the original prose. It is an added derivation in the revised manuscript, not a proof of the whole asymptotic result.

### Finite error is genuinely optimized over arbitrary outputs

The exact finite program retains the missing mass 1−∑q. The physical construction places that mass in the orthogonal complement of the Bell-sign support. Renormalizing q at finite block length changes the problem and can lose optimality. The revised theorem and proof make this explicit.

## Independent checks performed

The new verifier reads the same certificate data, but imports none of the original code. It builds Krawtchouk coefficients by direct binomial expansion instead of the original recurrence, interprets recorded decimal literals as exact rational numbers instead of their binary floating-point conversions, and constructs a separate rational interval for π. Feasibility is repaired by exact radial scaling, and the overlap dual bound is evaluated in rational arithmetic.

All **40** recorded primal/dual certificates pass. The independent enclosures reproduce the stated outward intervals:

| Target copies | Resource Bell pairs | Optimal trace-distance enclosure |
|---:|---:|---:|
| 64 | 32 | [0.340693, 0.340694] |
| 64 | 40 | [0.024447, 0.024448] |

The verifier also proves with rational inequalities that zero-error preparation of the 64-copy target requires at least 46 resource Bell pairs and can be done with 46, subject to the finite theorem. It checks **114** exact completion-block cases, covering zero laws, uniform laws, B<1, B=1, and B>1. These checks operate on the exact equal-word and two-word spectral blocks; they are finite examples rather than a universal proof.

The generic LP dual inequality, its distance form, and the scalar completion inequality have also been proved and compiled by the separate Lean pass in `FormationCertificate.lean`. Their fresh build and axiom audit are recorded in that pass's release. These are formal ingredients; they do not prove the finite PPT operational equivalence, the Krawtchouk reduction, or the analytic asymptotic formula.

## Literature and novelty assessment

The search used the primary papers below and broad searches for PPT cost of dephased states, two-Bell mixtures, smooth/vanishing-error cost, Fourier norms, and positive polynomials. No matching evaluation of the same scalar vanishing-error formula was found. This supports a qualified novelty hypothesis, not a claim that the literature has been exhausted.

| Source | What it establishes | Consequence for this manuscript |
|---|---|---|
| Rains, [IEEE Trans. Inf. Theory 47, 2921–2933 (2001)](https://doi.org/10.1109/18.959270), [arXiv:quant-ph/0008047](https://arxiv.org/abs/quant-ph/0008047) | Finite PPT distillation SDP, symmetry reductions and test polynomials, and the exact distillable rate of maximally correlated states. | Precise source for the known PPT distillation benchmark and an early polynomial-method precedent. |
| Audenaert, Plenio and Eisert, [PRL 90, 027901 (2003)](https://doi.org/10.1103/PhysRevLett.90.027901), [arXiv:quant-ph/0207146](https://arxiv.org/abs/quant-ph/0207146) | Explicitly distinguishes exact and asymptotically approximate PPT cost; relates exact cost to negativity under a positivity condition. | Cite the dilution framework and exact benchmark; do not present either as new. |
| Vidal, Dür and Cirac, [PRL 89, 027901 (2002)](https://doi.org/10.1103/PhysRevLett.89.027901), [arXiv:quant-ph/0112131](https://arxiv.org/abs/quant-ph/0112131) | Computes LOCC entanglement cost for arbitrary mixtures of two Bell states. | This is the precise prior result for the LOCC benchmark, stronger and more direct than a generic entanglement-of-formation citation. |
| Zhu, Hayashi and Chen, [PRA 97, 022342 (2018)](https://doi.org/10.1103/PhysRevA.97.022342), [arXiv:1704.02896](https://arxiv.org/abs/1704.02896) | Connects entrywise coherence to negativity and gives exact PPT-cost results for pairing states. | Related to the weighted-swap reduction and exact cost. Its exact-error theorem is not the scalar vanishing-error evaluation. |
| Wang and Duan, [PRL 119, 180506 (2017)](https://doi.org/10.1103/PhysRevLett.119.180506), [arXiv:1606.09421](https://arxiv.org/abs/1606.09421) | Establishes PPT irreversibility for rank-two states in a 3×3 antisymmetric subspace. | Irreversibility in general is prior work. |
| Wang, Jing and Zhu, [PRL 134, 190202 (2025)](https://doi.org/10.1103/PhysRevLett.134.190202), [arXiv:2311.10649v4](https://arxiv.org/abs/2311.10649v4) | Faithful computable lower bounds on vanishing-error PPT cost; full-rank irreversibility examples. | Important omitted literature added to the revised manuscript. No general novelty claim for faithful bounds or irreversibility. |
| Lami, Mele and Regula, [PRL 134, 090202 (2025)](https://doi.org/10.1103/PhysRevLett.134.090202), [arXiv:2405.09613v2](https://arxiv.org/abs/2405.09613v2) | Convergent efficiently computable hierarchy for zero-error PPT cost. | Different error convention. It does not imply the claimed smoothed formula. |
| Mele, Sen and Lami, [arXiv:2611.41528](https://arxiv.org/abs/2611.41528) | A finite level suffices for exact PPT cost in each dimension. | Also zero-error. The official PDF was downloaded and the relevant scope checked. It is background, not a dependency of the Bell proof. |
| Bergweiler and Eremenko, [Ann. Acad. Sci. Fenn. Math. 40, 375–383 (2015)](https://doi.org/10.5186/aasfm.2015.4022), [arXiv:1409.4640](https://arxiv.org/abs/1409.4640) | Characterizes weak limits of zero measures of positive-coefficient polynomials using radial maxima of logarithmic potentials; records the Obrechkoff sector bound. | Essential external analytic theorem. The normalization, moving-point norm bound, tilt, and product-law construction are proved separately in this manuscript. |
| Lami, [arXiv:2610.12454v2](https://arxiv.org/abs/2610.12454v2) | Studies PPT distillation; Section VIII explicitly leaves general computability open. | Relevant to the archive's separate general-computability claims. It is not required for the focused Bell theorem. |
| Barber and Pirandola, [arXiv:2611.33317](https://arxiv.org/abs/2611.33317) | Scalar positive test polynomials, partial-transpose norm estimates, and harmonic measure give strict gaps from the Rains distillation bound for full-support Bell mixtures and mixed entangled isotropic states. | Closely related analytic method, acknowledged in the revised related-work discussion. It does not evaluate the vanishing-error formation cost studied here. |

The official PDFs for the 2026 preprints were downloaded successfully even when the web text-opening endpoint failed. The downloaded PDFs and text extractions in `bell/` are temporary literature-review inputs and should be excluded from the delivered research package. The bibliography and these links are sufficient for reproduction.

## What remains unestablished by this review

The work is not externally peer reviewed. No end-to-end Lean theorem currently connects the quantum channel definition, the asymptotic error criterion, the obstacle function, and the asserted cost. The positive-polynomial theorem is a published external dependency; its application is spelled out but not formalized. The finite certificates cannot validate the asymptotic argument. No numerical efficiency or practically usable block length follows from the qualitative polynomial approximation theorem. The ordinary LOCC cost is a different, previously known value.

The general-computability bridge is examined separately in the follow-up audit record; the readiness assessment above concerns only this focused manuscript.
