# Actual finite count comparison

Recorded on 14 December 2026. This note describes the ten count modules owned by
the coordination/classical agent. Each module has passed strict development
compilation with the repository's pinned Lean toolchain and
`-DautoImplicit=false -DwarningAsError=true`. The subsequent combined source
rebuild, complete axiom audit and fresh kernel replay passed at 21:25:57 UTC,
followed by the guarded explicit display and separate raw-body audit. Those
receipts, their source bindings and the exact output review are recorded in
`REGISTRY_INTEGRATION.json` and `EXPLICIT_DISPLAY.md`; the earlier individual
development checks are not substituted for that combined evidence.

## Main endpoint

`Extensions.RepetitionCountLaw.pairSingleton_count_gaussian_lower`, in
`RepetitionCountLocal.lean`, proves a lower bound for the probability of an actual
histogram under independent pairs and singletons. It takes a finite nonempty
alphabet, a symmetric pair probability law `μ`, its probability marginal `r`,
strictly positive diagonal entries of `μ`, and a raw singleton weight `u` bounded
below by a positive number `δ`. Normalization of `u` is deliberately unnecessary:
support-face restrictions of physical outcome laws may be subprobabilities.

Write `s = card A`, `N = card P`, `f = card S`, `n = 2N + f`,
`c = diagonalWeight μ = (product_i μ(i,i))/2`,
`T = pairVarianceBudget A P = 2(1+4s)N`, and
`E = sum_i (k_i - n r_i)^2`. Assume `N > 0`, `s ≤ f`, `η > 0`,
`η ≤ r_i`, `δ ≤ u_i`, `sqrt(T) ≤ cN/2`, and
`sqrt(E) + sqrt(T) + f < cNη`. Then the theorem proves

```text
(1/2) * exp(-(E + T + s*f^2)/(c*N*η/2)
            - ((s-1)/2)*log(n) - s) * δ^f
  ≤ countLaw (pairSingleton μ u) k.
```

Every probability on the right is an explicit finite sum over actual words.
There is no supplied local counting estimate, assumed central limit theorem,
Gaussian approximation premise, or asymptotic probability object. The audited
development command for this endpoint reported only `propext`,
`Classical.choice` and `Quot.sound`.

The parent integrates this estimate with the exact tilt identity, bounded filler
construction and finite second-moment tail bound. Those steps belong to
`RepetitionCountUniform`, `RepetitionCountTilt`, `RepetitionEntropyRemainder`
and `RepetitionTypeRemainder`; the physical output-set and final variational
theorems belong to the other explicitly reserved modules.

## Construction and interfaces

| Module | Actual object or proved bridge |
| --- | --- |
| `RepetitionCountLaw` | Finite count vectors whose entries sum to the word length; literal histogram pushforward; uniform average over all site permutations; exact iid pair/singleton word law; a half pair-law, half iid comparison law. |
| `RepetitionCountMultinomial` | Exact iid histogram probability `Nat.multinomial * product_i r_i^k_i`, proved by coefficients of the polynomial expansion over actual words. |
| `RepetitionCountParity` | A bounded singleton histogram repairing every residual parity, with exact remaining diagonal-pair counts. |
| `RepetitionCountDiagonal` | Positive diagonal-mixture weight and an explicit normalized residual pair law with the same marginal and symmetry. |
| `RepetitionCountPushforward` | Composition, product and iid identities for literal finite pushforwards. |
| `RepetitionCountLatent` | Independent environment/diagonal letters, an exact map to the original pair law, and the literal residual-plus-diagonal count decomposition. |
| `RepetitionCountRestriction` | Exact iid marginal after restriction to any finite subset of sites. |
| `RepetitionCountConditional` | Actual conditional count sum given an environment; exact averaging to the original pair law; lower bound from the explicitly contained diagonal/singleton count event. |
| `RepetitionCountBounds` | Quantitative parity filler, actual singleton mass lower bound, and Stirling-based diagonal count lower bound for each good environment. |
| `RepetitionCountLocal` | Averaging over the actual good environment, whose probability is at least one half, yields the stated local count estimate. |

All ten use namespace `Extensions.RepetitionCountLaw`. This is intentional:
the sequence extends one actual finite-law API. `RepetitionCountEnvironment`
(a separate agent's file) proves the normalized environment law's second-moment
bound and good-event probability. The parent owns the Stirling and iid-moment
modules. No helper assumes the final count estimate.

The literal comparison law is

```text
comparison μ u x = (symLaw (pairSingleton μ u) x + iid u x)/2.
```

When both input laws are probabilities it is normalized. For raw nonnegative
restricted weights it remains a well-defined nonnegative comparison weight.
`countLaw_symLaw` proves symmetrization preserves histogram masses.
`symLaw_eq_of_counts_eq` proves its probability is constant on each histogram.
The exact count statistic therefore supports the parent's sufficient-statistic
identity for relative entropy, rather than a heuristic type-count replacement.

## Reproduction and source integrity

Development compilation uses

```bash
python3 research/repetition-formalization/round3/dev_compile.py \
  research/repetition-formalization/Extensions/RepetitionCountLocal.lean
```

The helper links the separately pinned dependency cache and already compiled
predecessor imports; it is not the clean combined verifier. The complete
verification procedure is in `VERIFICATION_PLAN.md`.

These source hashes identify the individually compiled count files at this
checkpoint. A later exact-source verification receipt is authoritative for the
frozen combined run.

| File | SHA-256 |
| --- | --- |
| `RepetitionCountLaw.lean` | `4ba4a617d00cc59e1c5be62eaf8a9da9459638e05b0e7410c34cb5ff67afbf5d` |
| `RepetitionCountMultinomial.lean` | `89f9f8472e86b67091e4736a2f18be4f6cf4ae023a528312ff731007d8fdc2a0` |
| `RepetitionCountParity.lean` | `25a840e80d38333ad6a01309597885d12fa17cc6e5e8682b0d11246726505c33` |
| `RepetitionCountDiagonal.lean` | `e1b024ae166b30b0378ca33677d5cadfd9689319f2e7948202feec1c6b0614ad` |
| `RepetitionCountPushforward.lean` | `b2adb00ae06116a73c77d453bdfd40664eb6618d69196662c393caf45e81688e` |
| `RepetitionCountLatent.lean` | `f1f8a036ff43addca9f056d848712cefacab1d8793631fe796d53bbc84fdc45a` |
| `RepetitionCountRestriction.lean` | `1cae165436ef520f2dcb2c613ca53f7119d97b8b29f139e95bfec1ce2f183f70` |
| `RepetitionCountConditional.lean` | `246b73a766ed6cecaddd9b5df880f67162b45cc1443b402059f6ce00f8944e7d` |
| `RepetitionCountBounds.lean` | `39958a7a19864e59917f25e924de8c3efd6060ac526422820c1e2a77c83348cf` |
| `RepetitionCountLocal.lean` | `15be14d4e4f878154e9384aeffd134ddc3b70b7e8ae41f0e59b57a06291d4de7` |

## Successor cautions

The count type is finite; no `Fintype` instance on real-valued frequencies is
postulated. Explicit `DecidableEq` instances on site types must be preserved
through product and subtype Fintype APIs under the pinned strict transparency
rules. When a concrete pair-valued map occurs inside a filter, unfold that map
before simplifying the equality, so stale semireducible arguments do not
produce an apparent mismatch in the generated decision procedure.

The final count theorem requires a sufficiently large number of pairs and an
interior count vector. Uniform constants, all small lengths and arbitrary
support faces are discharged in the parent's and other agents' later modules;
they are not extra conclusions of this local theorem alone. No novelty,
independent human review or publication status follows from these proof files.
