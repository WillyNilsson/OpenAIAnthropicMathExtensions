# Independent analytic and verification-program review

Reviewer: ChatGPT agent `label_lower_algebra`

Date: 2026-12-14

## Outcome and independence

The independently inspected analytic construction, arithmetic conversion,
unconditional lower bound, attained minima and same-quantum-family wrapper
pass this semantic review. The inspected clean verifier, provenance registry,
ordinary declaration audit, direct-body auditor, raw runner and hosted workflow
also pass this source-level review. No substantive mathematical error,
unjustified final premise, missing inherited pin or verification-program
source-binding defect was found in the versions identified below.

This reviewer authored `ObservationLabelLowerAlgebra.lean` and
`ObservationLabelLowerWitness.lean`. Those two modules are therefore not
represented as independently reviewed by their own author. The reviewer did
not author or edit any of the independently inspected files listed below.
Only this review file was written during the independent-review task. No
additional Lean compilation or kernel replay was launched for this review.
This is internal AI review, not independent human expert review.

This record is a semantic and verification-program review ahead of the final
source freeze. The completed clean compilation, fresh replay and raw-body
execution must be established by their own actual receipts. A successful
development compile or this review does not supply those runtime outcomes.

## Exact inspected inputs

Paths are relative to `research/four-lab-label-lower`, except the workflow's
explicit relative path. The source bytes were reread and their hashes checked
after the wrapper's finite-instance normalization and raw-runner strengthening.

| Independently inspected file | SHA-256 |
| --- | --- |
| `Extensions/ObservationChebyshevCutoff.lean` | `aa612d1f621df8d951dfa112f82e6808a55ddc97ffda8b7f98128ba7e4c434c3` |
| `Extensions/ObservationLabelLowerArithmetic.lean` | `5f0b132b127791f11fb526d67c74764e3bee42e20cde2f8ff78a6d710f8338fb` |
| `Extensions/ObservationLabelAdmissible.lean` | `ab153cfb9e373bd3e9c23634e2049b36f5bc1f12281832d4141627bb849a9938` |
| `Extensions/ObservationLabelLowerBound.lean` | `13b02a023544fa9f331fe7ba9c4f9fb0e5f669028a22aed86492b38379385725` |
| `Extensions/ObservationLabelOptimality.lean` | `fb19d4d7bfe115c654af2f168a3a5164adcc0380078395feba91d227b289554c` |
| `Extensions/ObservationLabelLowerAudit.lean` | `dad63cb7473480a58ae31044bb6accd50f16ad0b74db1e2a5694659f21e5c2a7` |
| `verify.py` | `949db3aa77dd8f488effc90c5721e1672d8e5a23c73817836c13d2b9d994d510` |
| `UPSTREAM.json` | `a39bcb33bf10dac146f830e5c9f61e79025f0003b5e3325956d5ea99c8606be7` |
| `verification-extra/RawAxiomAudit.lean` | `24dacda535b6d5e4ec2e4dd3f59e482adb580730d18b8f9589997fc953ca25d1` |
| `verification-extra/run_raw_audit.py` | `a45a3a1bc46172d86071b89651fd36edd5185f86625b573dac4cceed81d1d3b2` |
| `../../.github/workflows/four-lab-label-lower.yml` | `1838d891483c3dd42c6732e9f1efbc01b7195884dc0d37f0dc05b4ad97f6c445` |

The review's two authored modules had hashes
`08ebf73e1214286d3463e10e7692346d52db34de4aa8930c49aba2977b49bf89`
(`ObservationLabelLowerAlgebra`) and
`64ae6163a9c122d462c38c95e52b1e85a18ccdf3e4e517960e9b79ab56ff3a0a`
(`ObservationLabelLowerWitness`). Their earlier strict compilation was
observed, but author self-checking is distinguished from the independent
review above.

## Actual Chebyshev cutoff

The cutoff is the explicit polynomial obtained from
`1 - T_h.comp (1 - C (2/a) * X)` by `Polynomial.divX`, scaled by
`a/(2*h^2)`. Its constant coefficient is proved zero before using the `X`
division identity. The value at zero is proved through the derivative of
`T_h` at one, with `h >= 1` and `a > 0` explicitly required for normalization.
No assumed removable-extension theorem or supplied polynomial witness is
present in the public construction.

The degree bound is proved from polynomial composition and the exact `divX`
degree formula. The identity after multiplication by x is valid even at zero.
On `[0,a]`, the affine argument lies in `[-1,1]`; the actual Chebyshev interval
bound proves nonnegativity and the weighted upper estimate. The mean-value
argument uses the pinned Mathlib theorem
`Polynomial.Chebyshev.abs_iterate_derivative_T_real_le` and the proved identity
`derivative_T_eval_one`. These primary source statements were also inspected.
They bound the actual derivative by `h^2` and supply `V <= 1` uniformly up to
zero. Combining `0 <= V <= 1` with the weighted bound proves the required
`x*V^2 <= a/h^2` estimate.

The final lower-bound module instantiates this very polynomial at
`h=floor(k/4)` and `a=falseMass/h`, and discharges all its conditions. There
is no cutoff-existence, coefficient estimate or differential inequality left
as a premise of `label_count_lower_bound`.

## Arithmetic and the admissible family

For k >= 4, the arithmetic file proves the three needed integer facts:
`floor(k/4) >= 1`, `4*floor(k/4) <= k`, and
`k <= 8*floor(k/4)`. It combines the actual finite witness inequality with
`b <= delta <= 1/4`, `b > 0`, and `delta > 0`, giving the explicit uniform
constant 1/2048. The k=3 branch uses the actual square-matching estimate.
All divisions have positive denominators proved at the point of use.
The constants are uniform throughout the full displayed parameter regime;
no asymptotic threshold or hidden dependence on delta is introduced.

`MomentFamily` contains exactly strict positivity, total mass one, negative
mass at most delta, and the moment equations from two through k. It contains
no cardinality premise. `ExactFeasibleCount` adds only the nonzero next
moment. Finite reindexing is proved, so enumeration by `Fin ell` does not
restrict the finite label problem.

The unconditional lower theorem assumes k >= 3, 0 < delta <= 1/4 and
`MomentFamily`. Positivity of the negative mass is derived from the actual
second-moment equation and normalization. It is not an extra assumption on
the caller. The theorem does not require the next moment to be nonzero.

The two minimum theorems use natural-number well-ordering on the actual
feasible count predicates. Feasibility is supplied by the existing exact
real-label construction. Lower and upper bounds are applied to the attained
minimum itself. Consequently both minimum problems satisfy

```
k^3 / (2048 * delta^2) <= minimum <= 131072 * k^3 / delta^2.
```

This establishes the matching uniform order with and without the nonzero
next-moment condition. It does not claim optimal numerical constants or a
numerical algorithm for evaluating the exact real labels.

## Same-family quantum wrapper

The reviewed final wrapper is
`ObservationLabelOptimality.exists_fourLab_with_matching_label_bounds`.
Its only mathematical inputs are n, k, `1 <= n` and `3 <= k`. It obtains the
same H, p, c and `OptimizedFourLabCertificate` from the previously proved
quantum existence theorem, extracts their actual label conditions, and
applies the new unconditional lower bound to those labels.

At `d=2^n`, the wrapper derives the necessary label count
`k^3*d^4/2048`. It uses the actual helper-register cardinality identity,
with `card J = 4*card I`, to obtain the helper-C lower bound
`k^3*d^12/2048`. The existing optimized certificate supplies the upper bound
and all its state, geometry, observation and operational fields for those
same witnesses. The final finite-instance normalization merely expands
`Bits`, `Helper`, `LocalHelper` and finite product/function cardinalities; it
does not change a hypothesis or substitute a different state family.

`helper_dimension_lower_bound` explicitly assumes the moment-family
conditions for the complementary-label register. The reviewed wrapper does
not itself prove that physical four-frame blindness implies all those
conditions. It also makes no dimension lower-bound claim for unrestricted
quantum constructions. A later reverse observation bridge must be checked
through its own actual compiled endpoint before enlarging that scope. The
prior n=1 fidelity-bound qualification and the distinction between first
nonzero signal and fixed-error discrimination remain unchanged.

## Independent inherited-source and import checks

I independently reconstructed the import graph from source headers, resolving
all candidate source locations and comparing bytes when multiple candidates
existed. For the audit version hashed above the result is 78 project modules:
8 new modules including the audit and 70 inherited mathematical modules.
There are 74 distinct direct Mathlib imports; the only other direct import
is `Lean`.

The independently reconstructed inherited module/path mapping equals the
70 unique rows of `UPSTREAM.json` exactly. Every row's SHA-256 and Git blob
was independently recomputed. Every source was byte-compared with its exact
`source_commit:source_path` Git object. All comparisons passed. The four
unique upstream commit identifiers are precisely the commits fetched by the
workflow. There is no missing pin, unused pin, duplicate module/path row or
divergent source alias in this graph.

At this checkpoint the crossing-moment work is not imported by the audit
and is not included in the 78-module count or this scientific review. An
additional import or changed source after this version requires an explicit
review addendum or separate review rather than silently extending this one.

## Verification-program review

The clean verifier requires a new or empty output directory, rejects Python
optimization, checks the exact Lean release/commit and all locked dependency
revisions, and checks tracked dependency-source cleanliness. It constructs a
new Lean import path from the clean project output plus the dependency cache,
without inheriting the development worktree's project outputs.

Every project source in the resolved audit closure is copied to an isolated
snapshot, hashed, and compiled strictly in dependency order. The program
rejects divergent module aliases and requires exact equality between the
actual inherited closure and its provenance registry. Lean source, toolchain,
manifest, Lake configuration, verifier and pin-registry inputs are all
recorded. Original inputs and copied scientific snapshots are rechecked after
the fresh replay.

The ordinary audit inspects private and generated project declarations before
filtering the public theorem inventory. The Python verifier checks the actual
module inventory, unique theorem names and allowed axiom sets. It then invokes
`leanchecker --fresh -v` on the combined audit module and requires exit zero.
A log marker alone cannot produce a passed receipt. Exceptions are recorded as
failed or interrupted; success is written only after the final input checks.

The supplemental Lean auditor walks actual `ConstantInfo` types and stored
bodies. It follows expression constants, projection parents, mutual blocks,
inductive/constructor data and recursor rules with a global visited set.
Private/generated roots are included, and unsafe/partial declarations are
counted rather than skipped. It does not use exported axiom-dependency
summaries. The summary and allowed axiom set are checked by the separate
runner. Unsafe/partial counts are observations to inspect in that summary;
the allowed-axiom check alone is not a promise that those counts are zero.

The raw runner requires a successful strict-compilation stage for every
scientific source and authenticates its original and snapshot bytes against
the exact supplied proof-source commit. The reviewed strengthening also
compares every main nonmodule input, the raw scanner, raw runner and workflow
with that commit's exact bytes. All those inputs and the compiled project
artifacts are hash-guarded before and after the raw execution. Its raw
success does not promote a still-running main replay to success; the two
results remain separate.

The workflow fetches all four upstream source commits needed by the registry,
gets the actual Mathlib import closure, checks lock files, runs the strict
combined verifier followed by the raw auditor, and uploads receipts and logs
even on failure. The action versions are pinned. It does not bypass a failed
proof step or replace the replay with a type-only check.

## Trust and runtime boundaries

These checks use Lean's kernel in separate processes, not a separately
implemented proof checker. Compiled external imports are reused rather than
all rebuilt and authenticated from source. The raw scanner is an executable
inspection whose code, Lean runtime and imported declaration representation
remain trusted. Source pins and explicit program binding make the checked
inputs reviewable; they do not prove the entire compiler/runtime supply chain.

No completed clean-build, hosted-run, fresh-replay or final raw-audit outcome
is asserted by this source review. Those claims must cite the actual frozen
source and completed checking records after the runtime gates finish.
