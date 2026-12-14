# Lean coverage and reproducibility review

## Work completed

All 17 attached original Lean modules have been copied unchanged into a runnable pinned Lake project and compiled with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The historical package required a separate installation and a Windows-only verification entry point. The revision includes the exact toolchain, a transitive dependency manifest, and a cross-platform Python verifier.

Three new modules contain 16 formal lemmas. `FormationCertificate` proves the finite noisy-pair overlap dual bound for every finite real transform, its trace-distance lower-bound form, and the scalar inequality for completing a subnormalized output. `RepetitionBridge` proves the asymptotic-to-finite logical step: positive supermultiplicative optima with an eventual exponential upper rate at the one-copy value must be exactly multiplicative at every finite length. `WernerTwoCopy` proves the arbitrary complex-matrix trace inequality, the exact scalar two-copy maximum, and its algebraic switch.

The first successful complete axiom audit checked 3,008 imported declarations, of which 1,885 are theorem constants including automatically generated equations and auxiliary proofs. Every transitive axiom dependency was among `propext`, `Classical.choice`, and `Quot.sound`. The source contains 851 explicitly named theorem/lemma declarations, with 835 inherited and 16 new. Neither number counts distinct publishable findings.

## Publication implications

The new coverage removes elementary certificate and limit-order mistakes from several dependencies and gives a reproducible formal artifact. It does not certify the universal tensor theorem, the CEMI consequences, the analytic noisy-Bell cost formula, or the general computability results. In particular, the logarithmic rate bound in `RepetitionBridge.supermultiplicative_rigidity` is an explicit hypothesis, not a theorem about the tensor norm. The Werner physical reshaping and marginal identities remain outside the formalized scalar relaxation. The finite noisy-pair operational SDP equivalence also remains written mathematics.

The next formalization target with the best connection to the repetition proof is the weighted Gram estimate for maps `V_s` sharing a common value on a vector. It should include the positive definite covariance inverse and the full averaged cross-term identity. Formalizing only a finite sum rearrangement would offer less assurance than this matrix inequality. After that, the universal-covariance domination and the limiting selection theorem are the principal uncovered dependencies.

## Files for the parent deliverable

Use the clean export directory `work/lean_submission`, or the ZIP produced from it. Do not copy the working `.lake` directory or compiler distribution. Leanchecker uses the same Lean kernel, so fresh replay is not a claim of verification by an independently implemented checker.

The release includes the original sources, the three additions, the complete axiom audit, source hashes, pinned dependencies, portable verification, the original scope notes, and final logs. The final fresh kernel replay passed with exit code zero in 618.276 seconds, finishing at 2026-12-14 11:43:20 UTC. The portable full verification command passed all 21 source compilations, the complete axiom audit, and the fresh replay. Evidence is recorded in `logs/verification.json` and `logs/verification.txt`.
