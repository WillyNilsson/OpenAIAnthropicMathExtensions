# Quantum completion: finite operational theorems and analytic review

Willy Nilsson directed and orchestrated this work. ChatGPT developed the mathematics, formal proofs, manuscript changes, diagnostics and internal reviews. This is a continuation of the three-paper GitHub release in PR13, using the repository's existing paper identities OAME-014, OAME-015 and OAME-016. It does not create an additional paper or assert an external-publication decision.

## What changed

The main new result is a complete formal proof of the **finite Bell formation problem**, connecting the classical Fourier optimization to the actual optimal quantum channel. The earlier release supplied a coefficient-matrix construction, with the remaining operational interfaces stated explicitly as gaps. Those finite interfaces are now closed. A second complete formal theorem supplies the known finite Rains distillation foundation for the matrix-envelope manuscript. The analytic review also produced a stronger filtering estimate and new adversarial diagnostics.

### Bell formation: an attained optimum over every allowed channel

For every positive copy number `n`, resource Schmidt rank `M ≥ 1`, and normalized nonnegative law `P` on `n` signs, the actual quantum trace-distance optimum equals

\[
\min_{q\ge0,\ \sum q\le1,\ B(q)\le M}
\frac12\left(\sum_s|P(s)-q(s)|+1-\sum_s q(s)\right).
\]

Here `B` is the literal Walsh Fourier l1 budget. Both the quantum and classical optima are attained. The target is the actual mixture of Bell-sign projectors, the resource is the normalized rank-M maximally entangled projector, and the distance is `Tr sqrt(ΔᴴΔ)/2`, where `Δ` is the difference of the compared states. The operational quantifier covers every complex-linear map that is completely positive on every finite ancillary space, trace preserving on every matrix, and completely positive after the actual input/output partial-transpose conjugation. No supplied trace-norm inequality, Fourier realization or output-support premise substitutes for those definitions.

The construction includes positive mass outside the equal-word support. The converse permits arbitrary output density matrices with complex entries, and its measurement includes the positive complement effect. Resource rank one uses a separate constant channel. The per-law physical completion requires `n ≥ 1`; the zero-copy endpoint is deliberately outside that assertion.

The finite target is defined by the exact computational-basis Bell-sign projectors used in the manuscript. The customary identification of an i.i.d. tensor power with its product-law mixture under tensor-factor regrouping remains a written specialization; the formal arbitrary-law theorem does not assume or require that identity.

For exchangeable targets, exact permutation averaging and reconstruction reduce the minimum to `n+1` plus-count variables. The formal Krawtchouk matrix is the manuscript's binomial matrix, and the count minimizer compares against every feasible Boolean law. The zero-error criterion is also proved as a known benchmark.

Principal declarations:

- `Extensions.BellFormationOptimum.operational_finite_optimum`
- `Extensions.BellFormationOptimum.operational_finite_error_iff`
- `Extensions.BellFormationOptimum.operational_zero_error_iff`
- `Extensions.BellSymmetry.exists_count_minimizer`

### Distillation: the established finite Rains theorem

For arbitrary independent finite input laboratories `A,B`, every positive trace-one input `rho`, and Bell target rank `M ≥ 2`, all attainable operational squared fidelities are precisely the values of

\[
\operatorname{Tr}(T\rho),\qquad
0\preceq T\preceq I,\quad -M^{-1}I\preceq T^\Gamma\preceq M^{-1}I.
\]

The proof constructs an actual channel from every feasible test and derives a feasible test from every allowed channel through its actual trace dual. Compactness proves equal attained maxima. At `M=1`, both maxima are one. Equality of **all attainable values** would be false at that endpoint and is not asserted. The target is on `M×M`; arbitrary unequal dimensions describe the input laboratories.

Principal declarations:

- `Extensions.PPTDistillationFinite.rains_finite_optimum`
- `Extensions.PPTDistillationFinite.operational_fidelity_iff`
- `Extensions.PPTDistillationFinite.rank_one_optimum`

This is a formalized dependency due to Rains, not a new distillation formula or a formal proof of the proposed general asymptotic computability theorem.

### Stronger written filtering theorem

The Bell manuscript now includes an additional fixed-block schedule with extra logarithmic Fourier budget `O(sqrt(N)(log N)^3)` and total-variation error `O(1/log N)`, at every sufficiently large integer length. The previous polynomial-error schedule is retained. The complete proof tracks the filter normalizer, retained window, independent random reserve, clipping, binomial shifts and Fourier frequencies. The threshold is not uniform while the optimizing finite block changes. The proof remains written.

## Verification and source identity

The source reservation is `8d5f80ba0a41dad7210025764b77349a00d7f411`, based on main `aa8d588612f2f24338605ac7244ff4e3065bc9f3`, on branch `formalize/2026-12-14-quantum-completion`. The [verification receipt](verification/ROOT_VERIFICATION.json) binds the completed local gates to exact proof-input and manuscript hashes. The public scientific source is [`02ce4fcf8c394fa73c7caa250ad9c7529eb0437f`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/02ce4fcf8c394fa73c7caa250ad9c7529eb0437f). Every recorded proof-input, manuscript and PDF hash was compared against that exact Git commit and matched. This subsequent handoff adds source and coordination metadata without changing the verified mathematical files. The reservation commit alone is not evidence that the later proofs were present or checked.

The combined clean gate passed: strict compilation, ordinary replay, exhaustive axiom/registration audit and fresh imported-environment replay. This worktree's project build cache was removed first; only the pinned dependency cache was retained. The root now contains 1,197 public theorem declarations across 110 modules, with 233 declarations and 13 modules added by this continuation. Every audited declaration depends only on the permitted standard axioms `propext`, `Classical.choice` and `Quot.sound`. Counts describe source organization, not independent discoveries or percentages of mathematical completeness.

All 153 unit tests, numerical replay, bibliography checks, pinned PDF generation and release-hash checks passed. The two revised PDFs were visually inspected; the other 14 PDF files are byte-identical to the starting edition. The release checker first caught two missing BibTeX entries for the new literature citations. Those entries were added and all downstream release tests passed on rerun; the initial failure and its repair are preserved in the receipt. No proof input or check was weakened.

The [finite Bell semantic review](finite-semantic-review.md), [Rains review](rains-semantic-review.md), and [complementary PPT review](ppt-semantic-review.md) compare actual definitions, quantifiers, dimensions, norms and endpoints. Each identifies authorship overlap and exact reviewed hashes. These are AI reviews, not independent human expert reviews.

The [analytic audit](analytic-audit.md) re-derives the delicate potential-theory, weighted-solution, Gaussian-positivity and boosting estimates. It found no definite counterexample or missing hypothesis in the reviewed argument. New reproducible diagnostics include exact physical Schur-sector spectra and 45 explicit filtering constructions. A non-strict positive scalar polynomial has a negative physical sector at every power, confirming why the proof must fix strictness before degree tends to infinity. The diagnostics test specific failure modes and do not establish the general analytic theorem.

## Literature and remaining scientific obligations

The [literature update](literature-update.md) credits the general one-shot formation construction to Wang–Wilde, the finite distillation characterization to Rains, the exact-cost hierarchy to Lami–Mele–Regula, and the earlier conditional treatment of this Bell family to Horodecki–Oppenheim–Horodecki. The corrected additivity history and exact-versus-vanishing-error distinction are explicit. Existing repetition attributions remain intact. This is a focused comparison, not a settled priority determination.

| Work | Current completed scope | Still written or requiring assessment |
| --- | --- | --- |
| Bell formation, OAME-015 | Full finite operational optimum, trace distance, off-support completion, attainment and count reduction | Filtering, potential theory, asymptotic curve, half-pair point and strong converse |
| PPT distillation, OAME-016 | Full finite Rains operational optimum, arbitrary input dimensions and rank-one maximum | Matrix inverse, Gaussian positivity, probability boost, fidelity exponent and computable stopping |
| Repetition, OAME-014 | Previous release's actual two-copy Werner theorem; no proof-source change in this continuation | General tensor/Ramsey, memory, type/entropy and all-copy regularization claims |

The supervisor should assess the strongest defensible external edition of each existing manuscript using these exact sources, the primary literature and the remaining analytic obligations. Ordinary source publication remains authorized. This handoff grants no external venue approval. Historical source editions, archived manuscripts, publication-ledger entries and prior verification receipts remain unchanged. The four-laboratory specialist's priority, sources and active branches are outside this task. The final pre-publication fetch also observed the disjoint repetition-tensor specialist reservation at `315793575ba07c90028ddfbf9293978a0ca51c09`; this continuation changes no repetition proof or manuscript source. The verified source update is supplied through a public PR for the supervisor's integration process.

## Reproduction

Run the repository's documented contribution gates from a clean checkout:

```bash
python3 tools/coordination.py check
python3 -I -S -B verify.py
bash tools/lean-ci.sh
python3 tools/diagnostics.py
python3 tools/evidence.py --update
python3 tools/coordination.py dashboard --write
python3 tools/papers.py
bash tools/pdf-ci.sh
```

The two additional research diagnostics are:

```bash
python3 -B research/quantum-completion/analytic-checks/spin_smoothing.py
python3 -B research/quantum-completion/analytic-checks/bell_filtering.py
```

The first uses exact rational/integer arithmetic and Python's standard library. The second uses NumPy double precision; cleanup bounds and numerical limitations are recorded in its report. The observed environment was Python 3.12.16 and NumPy 2.3.5, with the NumPy version pinned in `analytic-checks/requirements.txt`. Runtime fields in the saved reports naturally differ on reproduction. After reviewing the rebuilt PDFs, use the repository's `papers.py --publish`, unit tests and `papers.py --check` working-edition checks. Preserve external editions separately.
