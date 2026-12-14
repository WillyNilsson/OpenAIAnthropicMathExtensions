# Internal AI semantic review of the tensor and operational interfaces

**Review date:** 2026-12-14.
**Reviewer:** the `covariance_sqrt` agent in the same supervised AI workflow.
**Review type:** cross-agent source review, not external peer review and not an independently implemented proof checker.

## Conclusion and scope

I found no mathematical mismatch or undisclosed conclusion premise in the reviewed versions of `RepetitionMixed`, `RepetitionOperational`, `RepetitionPurification`, `RepetitionLaw`, and `RepetitionLimit`. Their matrix conventions, complex optimizations, normalization, zero cases, and limiting quantifiers agree with the corresponding central tensor and finite operational statements in `notes/repetition.tex`.

The original verification configuration still covered only the earlier foundation packet. During this review the supervisor changed the audit and verifier to include the full round-two module inventory and a separate v2 claim register, then applied the three concrete verifier corrections identified in Section 8. I checked those changes and found no remaining blocker in them. This review does not itself constitute the clean source rebuild, recursive axiom audit, fresh full-closure Lean-kernel replay, or sealed publication binding.

**Status when Sections 1–8 closed:** the supervisor stopped the first round-two verification attempt while extending the general complex `h_∞` claim from a regularized supremum to an actual root-limit theorem. That additional theorem was pending in `RepetitionComplexRate` at that point. The later coverage update in Section 9 records its inclusion in the final configuration. The interrupted attempt is not successful evidence.

The reviewer did not author the five mathematical modules reviewed here. The reviewer did author `RepetitionTensorTheorem` and several of its selection/covariance dependencies; references to that integration module below are interface checks, not a claim of independent review of the reviewer's own work. The later `RepetitionOperationalProduct`, `RepetitionEffectBound`, `RepetitionRate`, `RepetitionMeasurement`, `RepetitionTail`, and `RepetitionComplexRate` modules are not covered by the mathematical conclusions in Sections 2–6.

### Reviewed mathematical source snapshots

The working checkout was based on `aa8d588612f2f24338605ac7244ff4e3065bc9f3`; that base commit does not contain the new working-tree proofs. The following SHA-256 values identify the versions actually reviewed. Table paths are the canonical compiled module paths. The current repository files are under `research/repetition-formalization/Extensions/`, as recorded in [SOURCE_LAYOUT.json](SOURCE_LAYOUT.json); relocation did not change their proof bytes.

| Source | SHA-256 |
| --- | --- |
| `Extensions/RepetitionMixed.lean` | `0706982dd576b8965c083643a3e3f41219869a32c4fe7b08adac742e1ae7c3f2` |
| `Extensions/RepetitionOperational.lean` | `b7a6eb2a75a63073335be1a1ac4579b0ddf6094ed9177f523e9e060ae46cc6ad` |
| `Extensions/RepetitionPurification.lean` | `1d593afa8e9eb3639dff5cbfb9a75636408270b21592f3d5137ad28fa924b324` |
| `Extensions/RepetitionLaw.lean` | `0c99395657542a753c37192a6f105f7383c168f09817a9b965c9773d3aa94122` |
| `Extensions/RepetitionLimit.lean` | `ed4d2549126c57e6667e6cfa9a8c2de8b154ef618a456b407530388b83010a27` |

The manuscript comparison covers `tn:main`, the finite estimate and ordered-limit argument after `tn:finitebound`, `op:purification`, `op:finite`, `op:gproduct`, and the finite even-copy part of `op:realexact`. It does not assess novelty, priority, experimental consequences, the separate memory theorem, or the whole manuscript.

**Role terminology:** In this internal review, “supervisor” refers to the coordinating Specialist II agent that maintained this proof packet. The separate publication supervisor did not perform those source edits or reviews and retains the integration and external-publication decisions.

## 1. Statement mapping

| Manuscript object or claim | Actual Lean object or endpoint | Review result |
| --- | --- | --- |
| Positive local Hilbert–Schmidt norm `b` | `RepetitionPolar.positiveLocalNorm` | Actual supremum over positive local matrices with `hsSq = 1`, with zero inserted for degenerate cases. |
| Complex injective norm | `RepetitionPolar.complexLocalNorm` and `positiveLocalNorm_eq_complexLocalNorm` | Arbitrary complex local matrix tests and absolute complex trace are retained. |
| Tensor product grouped by laboratory | `RepetitionTensorPower.localTensor` | Literal Kronecker product transported by an explicit basis equivalence. |
| General mixed positive-input multiplicativity | `RepetitionTensorTheorem.positiveLocalNorm_localTensor` and `complexLocalNorm_localTensor` | The final integration discharges the identical-square premises of the intermediate mixed-input lemma. |
| Physical separable support `h` | `RepetitionOperational.support` | Supremum over normalized complex product vectors; finite classical mixtures are handled by `separableStates` and `separable_score_le_support`. |
| `g(Y) = sqrt(h(Y ⊗ conjugate(Y)))` | `RepetitionPurification.pairValue Y` | Uses the full transpose `Yᵀ`, which equals entrywise conjugation for the positive/Hermitian scores to which the physical theorems apply. |
| `h(Y^⊗n) ≤ g(Y)^n` | `RepetitionLaw.support_copies_le_pairValue` | Actual grouped-copy support, with no restriction on correlations within a laboratory. |
| Exact real even-copy law | `RepetitionLaw.real_even_repetition` | Positivity plus `Yᵀ = Y` supplies the product-basis reality condition; all local inputs remain complex. |
| Bound for a concrete separable input | `RepetitionLaw.separable_repetition_bound` | Literal real Born trace for a state in the finite convex hull of normalized pure product states. |

Sources: [Mixed](../Extensions/RepetitionMixed.lean), [Operational](../Extensions/RepetitionOperational.lean), [Purification](../Extensions/RepetitionPurification.lean), [Law](../Extensions/RepetitionLaw.lean), and [the manuscript](../../../notes/repetition.tex).

## 2. Mixed positive tensor theorem: complex indices and actual norms

`mixed_trace_squared` quantifies over arbitrary complex local tests `X_l` on `H_l × G_l` and assumes only `hsSq (X_l) = 1`. It does not assume that those tests, or the later reshuffled tests, are positive or Hermitian. This matters because the residual tests in the tensor proof need not have either property.

The rectangular realignment is explicit:

```text
realign X (a₁,a₂) (b₁,b₂) = X (a₂,b₂) (a₁,b₁).
```

The apparent reversed indices are required by the trace pairing. `mixed_trace_realign` proves the complete identity by a finite index equivalence. It uses `star (star (operatorVector Ω))` in the displayed dot product, so the scalar contraction contains the entries of `Ω` with the intended orientation rather than an unintended conjugated score.

The polar comparison uses the actual positive matrices `sqrt(Z Z†)` and `sqrt(Z† Z)`. `doubleLeft_pairing` and `doubleRight_pairing` then use Hermiticity of the global scores to identify these quadratic forms with tests of the literal doubled operators `Ω ⊗ Ω` and `Ψ ⊗ Ψ`. The use of Hermiticity is explicit; no reality assumption is substituted. `doubleLeft_hsSq`, `doubleRight_hsSq`, `leftRoot_hsSq`, and `rightRoot_hsSq` preserve the required Hilbert–Schmidt normalization.

The doubled local tests can be nonpositive. Their scores are bounded using `trace_productMatrix_le`, which is the already-proved unrestricted complex local bound. Positivity is used for the two global scores and for the polar Gram square roots where it is mathematically required.

`mixed_of_identical_squares` is an explicitly conditional intermediate theorem. Its two identical-square hypotheses are not hidden in a replacement definition of the norm. The final `RepetitionTensorTheorem` supplies them using its unconditional actual-sequence theorem and `RepetitionMixed.powerNorm_two`. The reverse inequality is the actual product-test construction from `RepetitionTensorPower.positiveLocalNorm_localTensor`. The import direction and the inspected proof terms do not form a circular proof of identical powers.

No equal-dimension assumption is made. Rectangular matrices handle unequal local dimensions, and no division by a score is used in this mixed reduction. Zero scores and empty alphabets are consequently allowed by the actual statements.

## 3. Physical support and normalization

`support Y` is defined from normalized complex vectors in each complete laboratory register. For an `n`-copy score, the local basis is `Fin n → H_l`; a local vector is therefore an arbitrary vector on that full register. The definition does not impose a tensor product over the `n` copies within a laboratory.

`productPureStates` consists of literal rank-one projectors on normalized product vectors. `separableStates` is their real convex hull, so it allows arbitrary finite shared classical mixtures. `separableStates_density` proves positivity and trace one. `separable_score_le_support` proves the required score bound for every such state by linearity and convexity. This is the finite-dimensional separable-input model used by the manuscript.

The vector-to-matrix normalization is correct: `rankOne_hsSq v = (vecSq v)^2`, so a unit vector gives a local rank-one matrix with Hilbert–Schmidt square one. Conversely, `matrixOfVector` uses the adjoint-shaped convention

```text
matrixOfVector x a b = conjugate(x (b,a)).
```

This is necessary because `Tr(|T><T| M)` contains `M(b,a)`. `doubleVector_pairing` proves the exact pairing, and `matrixOfVector_hsSq` proves normalization preservation. The reverse construction in `support_doubleVector` explicitly recovers every complex local matrix test. No real-only optimization is introduced.

**Scope clarification:** the implementation uses suprema, while the manuscript writes maxima. It does not prove optimizer attainment in these operational modules. For positive finite-dimensional scores this is the same numerical support function, and the proof does not need attainment. The formalized results should be described as exact variational equalities and bounds, not as a separate formal theorem that a maximizing state has been constructed.

## 4. Purification and the conjugate pair

`purificationVector T` retains an actual rectangular coefficient matrix `T`. An extra `Option.none` laboratory holds its purifying index, while each original laboratory keeps its own index at `Option.some l`. The theorem `support_purification` proves

```text
support(rankOne(purificationVector T)) = support(T * T†)
```

without imposing trace normalization on `T` or on its Gram operator. This matches the manuscript's use of arbitrary positive scores, not just density matrices or effects.

For the forward inequality, the extra unit vector is bounded by the actual vector Cauchy–Schwarz inequality. For the reverse inequality, `exists_unit_inner` supplies the maximizing direction only when the contracted vector has positive squared norm. The zero contraction is handled separately. Thus singular, zero, and empty-purifier cases are not passed through an invalid normalization.

The paired purification has coefficients

```text
T(a,r) * conjugate(T(b,s)).
```

`pairedPurification_gram` computes its Gram matrix as `localTensor (T T†) (T T†)ᵀ`. This is the complete transpose of the second score, not a partial transpose. Since `T T†` is Hermitian, this transpose is exactly its entrywise conjugate. The proof checks this identity at matrix-entry level, including both independent purifying sums.

`pairSpaceEquiv` groups each laboratory with its own conjugate copy, including the purifier. `copySpaceEquiv` similarly groups all copies of the purifier into one extra laboratory. `support_reindex` and `positiveLocalNorm_reindex` preserve the unrestricted local optimizations under these equivalences. These constructions do not artificially separate columns within a laboratory.

`support_conjugate_pair` and `purification_norm_eq_pairValue` therefore give the actual operational meaning of the purified Hilbert–Schmidt norm. `pairValue` is defined for all matrices, but its interpretation as the manuscript's physical `g` is used with positive scores or explicit Gram operators. No general non-Hermitian identity between transpose and conjugation is assumed.

## 5. Finite operational repetition and boundary cases

`RepetitionLaw.sqrt_gram` uses the actual positive matrix square root, so every positive score has the required purification, including singular and zero scores. `support_copies_le_pairValue` applies the actual tensor theorem to the copied rank-one purified operator and then uses the proved operational identification. There is no supplied repetition law, guessed purification norm, or abstract scalar sequence replacing the physical optimization.

`real_even_repetition` assumes `0 ≤ Y` and `Yᵀ = Y`. Together these imply entrywise reality in the displayed product basis: Hermiticity gives `conjugate(Y_ab) = Y_ba`, and transpose symmetry gives `Y_ba = Y_ab`. The proof retains arbitrary complex laboratory vectors. The intermediate `support_even_eq_pairValue_sq` is a direct regrouping identity; positivity is supplied in the final physical theorem.

The source statements include `n = 0`. This is a consistent extension of the manuscript's `n ≥ 1`: the zero-copy basis is a singleton, the zero-copy score is the unit scalar, and both sides use the convention `x^0 = 1`. At positive copy count, a zero score yields zero support. Empty local alphabets use the explicitly inserted zero in the support definitions. The purification proof and the final tensor theorem do not silently assume unit vectors exist in an empty space.

**Claim boundary:** the reviewed `RepetitionLaw` proves the finite all-copy bound, exact real even-copy equality, repeated `pairValue` multiplicativity, and bounds for concrete separable inputs. At the reviewed snapshot it did not itself define and prove the root-limit statement for `h_∞`, prove mixed-input `g` multiplicativity, or prove `g(Y)^2 ≤ h(Y^2)`. Those obligations belong to the separately developed Rate, OperationalProduct, and EffectBound modules. Their final theorem statements and evidence must be included before the whole `op:control` theorem is marked complete. The separate memory theorem and other manuscript claims are not covered by these finite laws.

## 6. Ordered limits and polynomial rigidity

The quantifier order in [RepetitionLimit](../Extensions/RepetitionLimit.lean) is correct:

```text
for every fixed k > 0,
for every fixed blocks ≥ 2,
for every tolerance η > 0,
there exists N = N(k, blocks, η),
for all n ≥ N, the finite residual inequality holds.
```

No common threshold for all tolerances or all block counts is assumed. `finite_of_eventual_ratio` evaluates the eventual bound at `n = k + N`, combines it with supermultiplicativity, and divides by the positive value `a_N`. This directly bounds the fixed increment `a_k`; it does not assume a limit of the ratios `a_n / a_(n-k)` or monotonicity of the sequence.

`ordered_gram_limits` first sends the tolerance to zero through `1/(t+1)` while `k` and the block count are fixed. It then sends the block count to infinity through `m+2`. The constants `D` and `J_l` are held fixed in both limits. They may grow arbitrarily with `k`, which is changed only after those limits are complete. The only required sign for identifying the limiting square roots is `C_l ≥ 0`, giving `sqrt(C_l^2) = C_l`. Continuity is used rather than an unproved monotonicity in the error parameter.

The whole finite error remains multiplied by `a_(n-k)`. There is no comparison of a fixed additive error with an exponentially small sequence value.

`polynomial_rigidity` uses a fixed proposed violation at an integer `n`, amplifies it along the multiples `j*n` by supermultiplicativity, and contradicts exponential growth of the ratio against a fixed polynomial overhead. It does not assume asymptotic multiplicativity. Positivity is required precisely for the divisions; the final actual-matrix theorem handles the zero operator before invoking this positive-sequence argument.

The abstract `hfinite` premise in `exact_powers_of_finite_gram` is transparent and legitimate for this scalar assembly lemma. It is discharged by `RepetitionTensorTheorem.eventual_powerNorm_bound` for the actual `powerNorm` sequence. It is not retained as a premise of the final tensor theorem.

## 7. Full source and reuse inventory for round-two verification

The original audit imported the existing root union and only these six new foundation modules:

```text
RepetitionPolar
RepetitionGram
RepetitionContraction
RepetitionCovariance
RepetitionMarginal
RepetitionFinite
```

A static import-closure check initially found 36 local sources outside that audit: 31 round-two Repetition modules and five reused Observation modules. Merely copying those sources into a verification directory did not compile or audit them. The supervisor's v2 audit now explicitly imports them and emits `MODULE` records.

The observed 31-module round-two inventory is:

```text
RepetitionBlockContraction       RepetitionClassical
RepetitionConditioning          RepetitionConvex
RepetitionDeFinetti             RepetitionEffectBound
RepetitionFiniteAssembly        RepetitionHaarMoment
RepetitionInsertion             RepetitionLaw
RepetitionLimit                 RepetitionMeasurement
RepetitionMixed                 RepetitionOperational
RepetitionOperationalProduct    RepetitionPrefactor
RepetitionPurification          RepetitionQuantumMixture
RepetitionRamsey                RepetitionRate
RepetitionSelection             RepetitionSquareRoot
RepetitionStateSpace            RepetitionSymmetric
RepetitionTail                  RepetitionTensorPower
RepetitionTensorTheorem         RepetitionTomography
RepetitionTraceNorm             RepetitionUniversal
RepetitionVectorized
```

These are module names under `Extensions`. This inventory includes modules that were still being developed when first enumerated; it is not a declaration that all of them were frozen or semantically reviewed by this report. The later `RepetitionComplexRate` addition is intended to become the 32nd round-two module. Re-enumerate after the final freeze and require exact coverage. `RepetitionBridge` is an existing root module; `RepetitionAudit` is verification tooling, not a new scientific theorem module.

### Observation reuse

All five reused files were checked with `git hash-object` and matched [coordination.json](coordination.json). Their recorded source is commit `4310383dbd33a9ddf228bd6396debe6e27d4cad2`, under `research/four-lab-formalization/Extensions/`. They remain attributed to the observation workstream and are not counted as newly proved repetition results.

| Reused module | Matched Git blob |
| --- | --- |
| `ObservationUnitaryHaar` | `1354e2f529c444dce236f72fc9deafc064658b6b` |
| `ObservationTensorInvariant` | `45868add77a5b6f0e32588767861b102049dadca` |
| `ObservationPermutation` | `1e33096ddcc42903fc546775817de8e3aab85e21` |
| `ObservationTensorBlocks` | `ce0441eb450db116e04cacc8a41313cbeba9ce92` |
| `ObservationTensorHaar` | `c8be6f638df9176a2b6a6f4fe54f218afb84fc71` |

The source/hash inventory should continue to cover the complete existing `Extensions` root union as well as the new and reused modules. Reporting theorem counts separately for the six foundations, round two, and reuse prevents attribution or scope inflation.

## 8. Review of the verifier and seal

Sources reviewed: [verify.py](../verify.py), [seal.py](../seal.py), [RepetitionAudit.lean](../Extensions/RepetitionAudit.lean), and [the workflow](../../../.github/workflows/repetition-foundations.yml).

### What the v2 edits already correct

- The audit explicitly imports the complete new and reused packet, and emits every imported local module name before inspecting its declarations.
- The verifier compares that emitted set with its copied Lean source inventory, excluding only the audit module that it explicitly builds and runs separately.
- The recursive axiom check applies to all project declarations, including private and generated declarations, before filtering the public theorem report. The allowlist remains exactly `propext`, `Classical.choice`, and `Quot.sound`.
- The v2 receipt records source-module groups and separate theorem counts. Its scientific scope is expressed in terms of actual extracted theorem types.
- The seal selects `round2/claims.json` for v2, accepts an explicit claim-register path, and uses a separate v2 seal schema. The old foundation claim register and old verification evidence were left unchanged.
- The existing no-overwrite behavior is preserved: verification requires a new or empty output directory, and sealing refuses an existing `seal.json`.

### Concrete findings and their resolution

1. **Resolved: disabled validation gates under Python optimization.** The verifier uses Python `assert` for pins, source scans, theorem counts, allowed axioms, module coverage, and final hash stability. Python removes these statements under `-O` or `PYTHONOPTIMIZE`. The supervisor added an explicit `if not __debug__: raise SystemExit(...)` before argument parsing. I exercised `python3 -O research/repetition-formalization/verify.py --help`: it exited with code 1 and the expected refusal, before creating any verification output. Normal source verification retains the assertions; optimized execution cannot silently bypass them.

2. **Resolved: nonrecursive source inventory.** The original verifier used `Extensions.glob("*.lean")`, while the seal used `rglob("*.lean")`. The supervisor changed verification to `rglob`, and I checked the actual edited source. A nested source can no longer be silently omitted from the verifier's source-derived expected-module set.

3. **Resolved: metadata needed a direct relation to the hashed audit log.** The supervisor changed the v2 seal to reparse `MODULE` lines from the already hash-checked `axioms.txt`, reject duplicate module records, and compare the result with the source-derived expected set. It also reparses `AUDIT` rows, checks them through the theorem-map validator, compares the selected actual rows with `theorems.json`, and checks the combined theorem count. I checked these actual edits. The coverage and theorem register are now checked against the log rather than only against receipt metadata. This is a post-run consistency check, not another proof replay.

4. **Release check: validate module groups as data.** I checked that the six foundation, 31 then-current round-two, and five reused module sets were disjoint and present in the current static audit closure, with no missing local source. Repeat this check after adding `RepetitionComplexRate`; ideally retain it as an executable invariant. Keep the required flagship endpoint names in the claim inventory and compare their full compiled types. Module presence and theorem counts alone should not be treated as proof that the final unconditional statements survived an edit.

5. **Bind reuse provenance.** Carry the existing source commit, original path, Git blob, and actual local source hash for each reused Observation module into the sealed evidence or source-binding record. The current files matched those blobs during this review; the final evidence should preserve that attribution check.

These are verification-engineering findings. They do not identify a mathematical gap in the five reviewed proof modules. The supervisor owns the script changes and the full verification run; this reviewer did not edit the scripts or proof modules.

### Tooling snapshots checked after the three fixes

| Source | SHA-256 |
| --- | --- |
| `verify.py` | `9d4334b4c0ef73a9888cc65b89d9e238bf9ede20c0de837ee21725277a637d58` |
| `seal.py` | `a0d760649d33ba9b3eaa8a9322612eacee2915f25755bb703ba65fa2669460e2` |
| `Extensions/RepetitionAudit.lean` | `6305b1a7a3c0bfbf55234f5b6ff1bd4b8d285053c65dd81412371cc986f0262a` |

Both Python files parsed successfully. These hashes identify the reviewed 31-module configuration; adding the pending 32nd module will intentionally change the verifier/audit hashes and requires the new verification receipt to record them.

The supervisor reported stopping the first run with exit status 130 before fresh replay. On inspection its raw `verification.json` still contained `result: "running"`, an empty stage list, and no completion time. That receipt should remain preserved as incomplete, with any interruption explanation recorded separately. It must not be relabeled as a successful run. The verifier's refusal to reuse a nonempty output directory supports using a fresh directory for the restarted run.

### Workflow and immutable evidence recommendations

The inspected workflow's pull-request path filter covers `Extensions/Repetition*.lean` but not Observation-only or other root-dependency changes. Since the audit deliberately rebuilds the complete root union, include `Extensions.lean` and `Extensions/**/*.lean` in that filter. Keep the dependency-fetch input enumeration consistent with the final recursive source inventory.

Use a new round-two verification output and a separate `round2/claims.json`; do not overwrite the historical foundation receipt, theorem list, seal, compressed logs, or source-binding record. Preserve the raw verifier receipt when adding the seal and later publication binding. If logs are compressed for the repository, record both the original and compressed hashes, as the earlier evidence does, and use deterministic compression metadata.

The current upload configuration retains top-level JSON and text logs for 30 days. For a durable reproducible packet, retain the sealed JSON and compressed logs in the round-two evidence directory, and include the exact proof/configuration source snapshot or bind every source hash to a subsequently published immutable Git tree. Include the verifier, seal, audit source, claim register, and reuse-provenance record in that binding. A working-tree base `HEAD` alone does not identify uncommitted proof sources.

The existing trust-boundary wording is appropriate and should remain explicit: cached external compiled dependencies are reused and pinned by their source revisions; they are not rebuilt from source by this pipeline. A fresh Lean-kernel replay checks the imported declaration closure in a new process but is not an independently implemented kernel. The seal is a source/evidence consistency check and performs no additional mathematical replay. If reused external binary artifacts are hashed, that improves artifact identification but should not be described as a source rebuild.

Before publishing a full-round-two success claim, the completed evidence should show the exact source inventory, the complete imported-module set, strict build success, the full exported theorem types and recursive axiom dependencies, successful fresh replay, an unchanged-source seal, and immutable source binding. This internal AI review remains a separately labeled semantic assessment.

## 9. Final coverage addendum — 2026-12-14

I checked the frozen final configuration. `Extensions/RepetitionAudit.lean` explicitly imports `Extensions.RepetitionComplexRate`, and `verify.py` includes it in the 32 round-two modules, separately from the six foundation modules and five reused Observation modules. The workflow's pull-request path filter now includes both `Extensions.lean` and `Extensions/**/*.lean`, covering changes to the root and every nested local Lean source. This resolves the path-filter recommendation above.

The new source is no longer pending inclusion: `RepetitionComplexRate` contains the general complex root-limit endpoint and is covered by the final audit. Its mathematical review belongs to the separate coordination reviewer. This addendum checks inclusion and workflow coverage only; it does not extend this reviewer's mathematical conclusions to that module.

The final clean run started in `/workspace/scratch/ec5bde2533fa/repetition-round2-final-verification`. At this addendum's preparation, its raw receipt reported `result: "running"`, with start time `2026-12-14T18:45:33+00:00` and no finish time. A successful completed receipt, seal, and immutable source binding remain separate release requirements. The interrupted first attempt remains preserved separately.

| Final configuration source | SHA-256 |
| --- | --- |
| `Extensions/RepetitionAudit.lean` | `b2697ae45e8a5dd0dbf757cd0fd2174e95d76cb92f21f00241be797d570c1b7d` |
| `verify.py` | `c1221f56a765ecf33f164a152c99bea85762eb72437374abf2d2dcc4957b4ba1` |
| `seal.py` | `a0d760649d33ba9b3eaa8a9322612eacee2915f25755bb703ba65fa2669460e2` |
| `.github/workflows/repetition-foundations.yml` | `8b6e9ddefad74c1e7082755e3ee1be3534476fd36c6e15ee07ccc6efbb36f71e` |
| `Extensions/RepetitionComplexRate.lean` | `097599ce7e291ab7f398621ea8f3cabbd412e16242078a155efbd26d4ab11464` |

### Later integration boundary — 2026-12-14

The supervisor subsequently reported that the existing global research check rejects a standalone packet placed under root `Extensions/`. I confirmed the source-level cause: `tools/evidence.py.modules()` enumerates every `Extensions/**/*.lean` file, while `tools/Audit.lean` exports all public theorems from the modules imported by the root. Global registry validation requires exact agreement with that complete exported set. The current root imports/registry do not incorporate this standalone packet, and the audit-tooling file itself also falls into that root source inventory. This is a repository packaging/integration blocker, not a discovered mathematical counterexample.

Moving the standalone sources under `research/repetition-formalization/Extensions/`, then explicitly mapping them to the same `Extensions.*` layout in the scoped clean snapshot, preserves the mathematical module identities while keeping the global root contract intact. The verifier and seal must record both paths and hashes, derive module coverage from the compiled layout, and reject silent destination collisions. A new complete verification is required after that change. The preceding configuration hashes and run directory describe the pre-packaging review only; they do not certify the relocated release. The supervisor owns these changes. I have edited no Lean or verification scripts.

**Relocation completed:** [SOURCE_LAYOUT.json](SOURCE_LAYOUT.json), recorded at `2026-12-14T18:56:40+00:00`, lists all 44 packet files with their current repository paths, unchanged SHA-256 values, and canonical compiled paths. I checked the current layout: 44 packet Lean sources and 97 inherited root Lean sources. The layout-record SHA-256 is `a3f193e5a10fee46b4d02296cf07cd8d12e477deb87ec6d2abb13af3329ae0c4`. The root source gate needs no exemption. The separate coordination reviewer is checking the adapted verifier/seal; this addendum does not claim their post-relocation replay has succeeded.
