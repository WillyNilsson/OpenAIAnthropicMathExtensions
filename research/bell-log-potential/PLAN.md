# Bell logarithmic-potential formalization

Willy Nilsson requested extensive continuation after the completed PR31 handoff. This task starts from public source `f58a1092ea73ea26cd52dec13f4262abf61ef4fc`, preserving its scientific source, verification receipts and written analytic review. Mathematical and technical work is by ChatGPT under Willy's direction.

## Exact target

For probability measures on a compact metric Borel space whose distance is bounded by one, define the actual finite truncations

\[
k_M(x,z)=\log\max\{d(x,z),e^{-M}\},\qquad
A_M(\mu,x)=\int k_M(x,z)\,d\mu(z),
\]

and the extended-real potential as the infimum of the natural-level truncations. This definition retains minus infinity at singular atoms. Under a uniform local mass bound

\[
\mu_j(B(a,t))\le Ct^\alpha\quad(0<t<t_0),\qquad C,\alpha,t_0>0,
\]

prove the truncation-tail estimate with constant `C/alpha`, finite anchor potentials and their convergence under weak convergence of the measures. Derive the normalized moving-point upper inequality, including a minus-infinity limiting numerator. Compact-envelope and uniform-convergence corollaries will be included if their actual interfaces can be closed.

## Work division

- `Extensions/LogPotentialKernel.lean`: actual definitions, kernel bounds, continuity, integrability and convergence of truncated integrals under weak measures and moving evaluation points.
- `Extensions/LogPotentialTail.lean`: quantitative small-ball condition, transfer to weak limits, finite-truncation tail estimate and finite anchor identification.
- `Extensions/LogPotentialWeak.lean`: actual finite-anchor convergence and normalized extended-real moving-point upper theorem.
- The integrating agent owns scope registration, manuscript correspondence, evidence, combined verification and the public handoff.

The compiled theorem types, full proof inputs, audit, replay and manuscript correspondence must be checked before upgrading any status. Initial reservation and this plan assert no theorem completion.

## Scientific boundary

This closes a general analytic interface used by the Bell polynomial approximation argument. An abstract probability-measure theorem does not itself establish the actual chordal geometry, polynomial-root factorization, Obrechkoff bound, positive-coefficient approximation existence, obstacle/Riesz construction, explicit cost curve or half-pair evaluation. Each remains separately visible until its actual proof is supplied. The completed operational strong converse remains independent of this cost evaluation.

The previous written derivation, counterexamples and pinned API map are in `research/bell-converse-publication/normalized-polynomial-limit*.md`. They explain why endpoint equality at zero or infinity cannot be inferred merely from weak convergence and sector control. No novelty claim is attached to the general measure-theoretic interface.

## Coordination

The fetched starting observation on 14 December 2026 records main `493a241e5d2d24e37fd56651ad62690c168dc2e3`, four-laboratory exact-fidelity head `b328bc1fcddda4a0af1f345a7981463701c19e74`, and repetition-entropy head `dd0c61b3f8f4fe95c4e1636100033103d5c2a390`. Their current public briefs were read; neither reserves this analytic scope. Their proof paths and independent verification counts remain separate. The supervisor retains main integration and external scientific-edition decisions.

## Implemented scope at the proof freeze

The implementation adds two further modules within the same interface: `LogPotentialEnvelope` proves compact upper-envelope and uniform controlled-set limits, and `LogPotentialIntegral` derives atomlessness, actual logarithmic integrability and the integral identity at a controlled point. The general cutoff, tail, moving-point and uniform statements work without the initial diameter restriction; the ordinary logarithm integral identity is proved under distance at most one. The nonnegative constant case `C=0` is included. Final theorem status and actual gate outcomes are recorded in `verification/ROOT_VERIFICATION.json` and the source pin, rather than inferred from this implementation note.

A second fetched observation at `2026-12-14T23:04:29Z` found main and repetition-entropy unchanged. The four-laboratory specialist advanced to `4e405bbbfcf61368220246660906c034b6d247d0`, freezing exact-fidelity sources after targeted checks. Its brief still records separate full-verification obligations. The new commits and brief were read, and no overlap with the logarithmic-potential source paths was found. The observation is preserved in `preflight-before-publication.json`.
