# Dephased Bell formation: internal review record

14 December 2026. ChatGPT/Codex review under Willy Nilsson's direction.

## Decision and scope

This is a proposed written determination of the vanishing-global-error formation cost under completely PPT-preserving CPTP maps. The exact finite operational theorem is formalized: arbitrary normalized sign laws, all allowed quantum channels, the literal global trace distance including off-support mass, attained minima and the exact count reduction. The continuation also formalizes the actual tensor target, the operational/normalized-law rate equivalence, and the complete mean-constrained cost identity, including both deterministic endpoints and attainment of every fixed-size minimum. The potential-theoretic extremal curve, exponential strong converse and the two sharper quantitative schedules remain written arguments requiring specialist review. No independent human review or end-to-end certification of the full asymptotic manuscript is claimed.

The [detailed analytic audit](../research/quantum-publication/reviews/Bell_Audit.md) records the source comparison, the integrated filtering improvement, the exact half-pair normalization and the previous finite checks. The public edition adds actual matrix completion and dilution components; their precise compiled scopes appear in the generated theorem registry. A scalar LP certificate alone is not represented as a proof of a quantum channel.

## Finite construction

The formulation permits output mass outside the equal-word support. The completion uses explicit two-word swap blocks, treats the zero/low-budget branch with a positive filler, and uses the stated mixing coefficient above budget one. The new finite chain proves the Boolean-character realization, actual Choi/operational equivalence, arbitrary-channel converse, literal Schatten trace norm, exact error and simultaneous attainment. The weighted-swap witness permits arbitrary complex outputs, and the measurement includes the positive complement effect. Permutation averaging gives an exact minimizing law on n+1 plus-count variables, with the displayed binomial Krawtchouk matrix. The theorem covers n≥1 and M≥1; n=0 is not asserted for the off-support construction.

The [finite semantic review](../research/quantum-completion/finite-semantic-review.md) checks those identifications and distinguishes the reviewer's authored portions from independently read modules. The [operational handoff](../research/quantum-completion/bell-operational-handoff.md) and [count-reduction handoff](../research/quantum-completion/bell-symmetry-handoff.md) give the exact scopes and source hashes. The combined root verification is recorded separately from these focused checks.

The standard-library [root checker](../diagnostics/bell-formation.py) independently builds Krawtchouk coefficients from binomial expansion and reads decimal certificates as exact rational numbers. Machin's formula and alternating-series remainders enclose pi; a Bernoulli coupling bounds the target-law perturbation. It verifies all 40 certificates, 114 completion-block examples and the exact n=64 preparation threshold of 46 input Bell pairs. The displayed n=64 bounds are generated directly from this checker.

## Prior work and novelty boundary

The manuscript distinguishes zero-error cost, vanishing-error cost, LOCC cost and distillation. [Lami–Mele–Regula](https://arxiv.org/abs/2405.09613) and [Mele–Sen–Lami](https://arxiv.org/abs/2611.41528) supply exact-cost context, rather than the claimed vanishing-error curve. [Barber–Pirandola](https://arxiv.org/abs/2611.33317) study noisy-Bell distillation using scalar polynomials and harmonic measure. The use of these methods is credited; the formation optimization and its error criterion are stated separately.

The literature comparison supports treating the curve as a candidate contribution. It does not settle priority or replace mathematical review. The half-pair point means coherence c=2/pi, equivalently sign-flip probability 1/2−1/pi, with resource units explicitly converted from nats to Bell pairs.

The [follow-up source comparison](../research/quantum-completion/literature-update.md) additionally credits Wang–Wilde's one-shot criterion and general channel construction, while explicitly avoiding their subsequently corrected general additivity claim. Horodecki–Oppenheim–Horodecki's earlier treatment of the same family identifies an operational cost only under additional monotonicity and continuity assumptions. The finite operational formalization does not by itself settle novelty of the asymptotic curve.

The [new analytic audit](../research/quantum-completion/analytic-audit.md) re-derives the positive-polynomial interface, singularity control and limit order. It also supplies the integrated smaller-overhead filtering schedule: for each fixed mean-correct block, the extra logarithmic Fourier budget is O(sqrt(N)(log N)^3), with total variation O(1/log N), at every sufficiently large integer length. The earlier polynomial-error schedule remains available. This is a quantitative tradeoff, with no uniform bound while the optimizing finite block changes.

## Completed mean-cost bridge

The [new semantic and primary-literature review](../research/bell-asymptotic-bridge/semantic-literature-review.md) checks the source-level meaning of the complete bridge. The actual one-copy matrices and their tensor powers are defined independently of the sign mixture; their equality follows after the explicit Alice/Bob coordinate regrouping. Rates use the literal extended-real limsup at all positive lengths. Measured-law normalization and integer resource rounding are proved to have vanishing overhead.

For every normalized block of plus-count mean `m*p`, the forward theorem constructs actual filtered sign laws, an independent clipped reserve and a coordinate average. Its source concentration, count atom, positive normalizer, binomial shift estimate, output error and Fourier budget are proved on their actual definitions. The generic finite endpoint constructs an actual CP/TP/PPT channel. The asymptotic proof uses `q=floor(N/a)+1`, filter power eight and window `N^(1/4)`, first increasing every integer target length at fixed `a≥2`, then taking `a` to infinity. Its displayed error envelope and logarithmic remainder converge in Lean; no convergence premise is supplied.

The converse appends an actual independent reserve with a parameter proved to lie in `[0,1]`, correcting the mean exactly. Total variation controls the bounded mean observable, so the additional length and cost vanish. At `p=0,1`, the mean constraint forces a singleton law, and the cost is exactly `log 2`. These are endpoints in plus probability; the separable coherence-zero target corresponds to `p=1/2`.

The exact-mean probability fiber is compact and nonempty. The minimum Fourier budget is attained, and its logarithm divided by the positive block length has the same infimum as the formal `MeanBlock` definition. The exported `Extensions.BellMeanAttainment.iid_quantumCost_eq_iInf_finite_minimum` directly identifies the operational tensor-state cost with that infimum on the whole closed interval. Finite-size attainment does not assert an optimal finite block length or a computable rate of convergence to the infimum.

The manuscript's new fixed-accuracy proposition matches this fully checked construction. Its earlier `N^(3/4)` schedule and square-root/logarithmic schedule remain written quantitative refinements. The elementary binomial derivative and inverse-square-root shift bound are verified dependencies, with no claim of novelty in probability theory.

## Provenance and remaining obligations

The original `coin.md`, `price_audit/coin.md`, complete source kit and the pre-integration revised manuscript are preserved in the [immutable package](../research/quantum-publication/PROVENANCE.json). The actual public root build has its own strict compilation, axiom and fresh-kernel evidence. Counts from the earlier project are not combined with it.

The finite operational/count interfaces, asymptotic Fourier formulation and qualitative mean-cost identity are closed. Further formalization should target the potential-theory/positive-polynomial approximation interface, the analytic evaluation and strong converse, and the two written quantitative schedules if their exact tradeoffs are needed. The repository formalization queue retains those obligations. The proposed curve and half-pair point are not upgraded by the mean-cost theorem's proof status.
