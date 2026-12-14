# Independent semantic review: logarithmic kernel and weak limit

**Date:** 14 December 2026. **Reviewer:** a separate ChatGPT agent under Willy Nilsson's direction. This agent implemented Tail and therefore does not present this as an independent review of Tail. The present review examines Kernel and Weak, their actual definitions, and their use of the established Tail interface. It is an internal AI review, not independent human peer review.

## Exact reviewed sources

The new files are reviewed as working-tree bytes above reservation commit `48a0d05c64135f5706f0686c611cbf02ebed7040`; that commit is not claimed to contain these later proofs.

| Source | SHA-256 |
| --- | --- |
| `Extensions/LogPotentialKernel.lean` | `cd1b0969bb2fa7070265aa9da0bda0e095a4e2d4a3082fc6928650c6dd56d029` |
| `Extensions/LogPotentialWeak.lean` | `e3eafa85f6a528bedc17845c4f0cf8a0e98b324017baf3b0f0f5b9fa67c7847b` |
| Imported Tail interface, recorded for dependency identity | `a6fcdaa35c455b51df397de8b6b77c409d006a7dc48fcfbd7083db7365489f4e` |

These are the final module-matching namespaces: `Extensions.LogPotentialKernel`, `Extensions.LogPotentialTail` and `Extensions.LogPotentialWeak`, with explicit opens for dependencies. The reviewer reversed only those namespace/open edits and exactly recovered all three previously reviewed source hashes. The mathematical proof bodies are unchanged.

Both owning agents reported successful strict targeted compilation and stable sources. This review did not repeat compilation. The pinned Mathlib definitions of finite-term extended-real continuity, limsup addition, and convergence from liminf/limsup were inspected to check their infinity side conditions.

## Conclusion

**No substantive mismatch was found between the displayed hypotheses, actual mathematical objects and the intended abstract normalized upper-limit theorem.** No proof placeholders, custom axioms or unsafe declarations occur in these two sources. Their bounded claims are appropriate for the compact-metric logarithmic-potential core; this does not establish the later chordal, polynomial or Bell cost-curve bridges.

## Kernel checks

`logKernel M x z` is exactly `Real.log (max (dist x z) (Real.exp (-M)))`. The maximum is strictly positive, so applying the total real logarithm never substitutes `Real.log 0` at a singularity. `logKernel_self` gives the correct value `-M`. The lower bound, antitonicity and diameter-dependent upper bound all have the correct directions.

`truncated` is the actual Bochner integral against the underlying probability measure. Integrability is proved from the continuous kernel on the compact space. The mass-one normalization is used in the lower bound and the bounded-continuous integral estimate; no missing measure-mass factor is suppressed.

`tendsto_integral_bcf` correctly splits a moving test function into its difference from the limit test and the fixed limit test. The first integral is bounded by the supremum norm because every measure is a probability measure; the second converges by the actual weak topology on `ProbabilityMeasure`. Spatial continuity of the kernel in the bounded-continuous norm then gives `tendsto_truncated` for simultaneous weakly convergent measures and moving points.

Joint continuity is converted into continuous-map convergence and then uniform convergence over the compact spatial domain. This is a genuine uniform fixed-cutoff result over all of `X`, rather than merely pointwise convergence labelled uniform. The compact-domain hypothesis is present where required. General convergence theorems do not need the diameter-at-most-one assumption; that assumption is used only for the explicit nonpositivity and zero-cutoff statements.

## Weak-limit and normalization checks

`potential μ x` is the extended-real infimum of all natural cutoff integrals. Antitonicity proves that the cutoffs converge to this infimum, retaining the possibility of negative infinity. The formalized object is this truncation-defined potential. The later Integral module, reviewed separately, now identifies it with the actual ordinary logarithmic integral at points carrying the local-mass hypothesis; it does not replace the extended-real definition at uncontrolled singular points.

For `limsup_potential_le`, each numerator is bounded above by each of its finite cutoffs. The corresponding moving cutoff integral converges by Kernel. Bounding the limsup by every limiting cutoff and taking their infimum proves the required upper inequality. No local-mass or finite-value hypothesis is imposed at the moving numerator, including when its limiting potential is negative infinity.

The anchor argument uses the tail error tending to zero and the lower bounds actually derived from `SmallBall`. The two eventual quantifiers in the intermediate assembly lemma are sufficient: a cutoff is fixed before the measure-index limit is taken. `tendsto_potential_anchor` discharges those intermediate quantitative premises from the local-mass hypothesis, and `tendsto_potential_anchor_toReal` uses Portmanteau transfer and the proved finite anchor before applying continuity of `EReal.toReal`.

`normalizedPotential μ a x` subtracts the anchor potential from the numerator potential. The theorem assumes local mass control only eventually along the measure filter, which proves eventual finite anchors and a finite limiting anchor. Its limsup-addition proof explicitly excludes both infinite values for the negative limiting anchor. It therefore does not rely on an invalid cancellation of infinities or an unjustified continuity of extended-real addition.

`limsup_normalizedPotential_le` consequently has the intended quantifier structure: weak measure convergence, arbitrary convergent numerator points, one fixed anchor and eventual uniform local-mass constants. `tendsto_normalizedPotential_bot` covers the singular case explicitly: when the limiting numerator is negative infinity, the normalized values converge to negative infinity. It does not replace that conclusion with a real-valued surrogate or assert unsupported equality at finite numerator values.

## Scope preserved

The generic normalization is `potential(x) - potential(a)`. The later chordal/polynomial application must still supply its actual metric, root measures, factorization identity and any fixed additive normalization such as `-(1/2) log 2`. The current theorem does not assert endpoint equality, full chordal geometry, a positive-polynomial approximation theorem, an obstacle/Riesz construction or the analytic Bell cost curve. Compact-envelope and uniform-potential corollaries in Envelope, and the actual-integral bridge in Integral, have their own [separate semantic review](envelope-integral-semantic-review.md).
