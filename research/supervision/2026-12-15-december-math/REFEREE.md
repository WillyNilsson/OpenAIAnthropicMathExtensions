# Adversarial AI reading, 15 December 2026

A separate ChatGPT worker under Willy Nilsson's direction reviewed the eight research sources identified by SHA-256 below. The worker had also developed separate exponential-point notes, outside the material reviewed here. This is a bounded mathematical reading within the same AI team. No independent human assessment, kernel replay, complete dependency audit, numerical validation or finding of priority is implied.

**Finding.** I found no fatal error in the deductions scoped below. This does not certify the proofs. The two strongest extensions appearing in preliminary TeX require separate review.

## Findings by claim

* **Projective covers.** SHARP and SERRE give a credible conditional rational single-log bound. I checked the fixed pole field, reduction away from a polynomial in the slice parameters, the squarefree divisor average, binary congruence counts including bad primes, interval loss, and primitivity of the lower bound. [Goel, Theorems 1.1 and 1.2](https://hexagonmath.org/pdf/2612.01636v1) state the needed uniformity, with Vojta as input. For CLASSIFICATION I checked the new ideal convolutions, split-quadric counts, unit multiplicity and target projection. The full log-free conclusion in other genera inherits the separate elliptic argument. I did not establish the entire dependency chain of NO_LOG or the number-field generalization. [Buggenhout et al.](https://arxiv.org/abs/2506.13471) already address degree at least four. Retain the fixed-cover and field restrictions.
* **Powers in progressions.** I checked the complete intersection, Vojta height reduction using the fixed-family lemma, common-factor reduction, residue gap, shortest spans and varying-exponent abc argument. [Hajdu and Tengely](https://doi.org/10.1007/s11139-020-00331-5) classify fixed progressions. Problem 2 has a real ambiguity. Its prose and §3 example at lengths 17–19 support the shift −8 for cubes. The displayed root alone gives −2. The former convention is used correctly in POWERS. The literal root shift has leading constant 1 for odd exponents, smaller than the centered constant. Keep the claim eventual and separate the abc-dependent extra statement.
* **Completed functions.** I checked the reflection signs and imaginary constants, weighted variation limit for signed measures, diffuse and atomic defects, contour recovery with positive-support tests, the rightmost-divisor rate and the finite-grid argument. The mass defect and the rightmost displacement require different hypotheses. Keep the quotient, support and symmetry qualifications visible. The cited Artin statement concerns the uncompleted function. The passage to gamma factors also uses functional equation and trivial-divisor cancellations. [Booker's distributional axioms](https://arxiv.org/abs/1308.3067) and [compact-window Weil tests](https://arxiv.org/abs/2608.24827) are relevant comparisons. No new arithmetic family satisfying the tests was demonstrated.
* **Clocks.** I checked finite branching and the last-gate substitution, the generic stabilizer, uniform consecutive-shift bound, field elimination across time quantifiers, signed layer witnesses and the torus recursion. The cached SkolemZeroSet and EffectiveSubspace statements match the recurrence order, zero modulus, height normalization and rank parameter used. Preserve algebraic inputs, one time per observation, finite choices, and negated relation atoms in the existential decoder. The existence of a computable Skolem map gives a mathematical algorithm by composition, with no executable extraction or runtime claim here. Compare [Towsner](https://arxiv.org/abs/2306.12239) on small groups and [Nieuwveld, chapter 5](https://people.mpi-sws.org/~jnieuwve/Papers/thesis.pdf) on Presburger expansions by recurrences, whose signatures differ.

## Edition boundary

I also saw the openings of two in-progress manuscripts. The Serre draft proposes a leading constant with a remainder, beyond the two-sided order in CLASSIFICATION. For the twist argument, a per-slice square-root bound alone cannot absorb a count of exceptional slices of order $B^{n-1/2+\gamma}$ for positive $\gamma$. Check the additional estimate in the completed edition. The clock draft adds an inclusion invariant and interdefinability, beyond DICHOTOMY. Neither extension is endorsed by this reading. Review final manuscript bytes separately.

## Reviewed research snapshots

Paths are relative to the repository root.

```text
e8bc64f41d228193e6edd1126caf273aa78c06dbfa25cc2ce9382d68b586aa9b  research/uniform-specialization/SHARP.md
037a98a375a5df97e32c0cda4459fc6d7f77a4a3895c75f7e9f55f075eab82bc  research/uniform-specialization/SERRE.md
d2f23ae27d7bead8d7e4b809c9ee643c1b293424b9893b5b657e01a90a023a0d  research/uniform-specialization/CLASSIFICATION.md
7b9da9018fa71a0aae9c5d3bab2be68191cc1cca642f9ed56134344f72b12fe5  research/uniform-specialization/POWERS.md
bfd78ca9f91e47fb76054906efc3da606f1fdf520532d4db38717aea36a066c8  research/spectral-converse/CONVERSE.md
194a17ce78df09b1c63ab30cc71e6642eeea9cf37ce8191e1d3d755b09a00478  research/exponential-elimination/DICHOTOMY.md
74d6a31c2796bfbc4f1e67eed0649de6388dc8db1ce1c867b4666c3ff91e1532  research/exponential-elimination/ELIMINATION.md
b1e263dbf7f6fa615f28b0fcc03af3348f64cd9a9b05aba1b0c2c679fbf3ff4a  research/exponential-elimination/TORUS.md
```
