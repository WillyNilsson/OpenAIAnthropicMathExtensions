# Independent source and verification-adaptation review

## Review status and independence

Review date: 2026-12-14. Reviewer: research formalization child agent
`label_lower_design`, separately reading work authored by root,
`four_lab_scope_review`, and `label_lower_algebra` in this packet.

This is a source review and independent provenance/import-closure inspection.
It is **not** an additional clean build, fresh kernel replay, hosted run, or an
independent implementation of Lean. The combined verification remains pending
at this review checkpoint. No claim is made that every newly added module has
completed development compilation; the later core/erasure/audit additions
still require actual checking in the clean runner.

The reviewer authored `ObservationExactDecoder.lean`; its mathematical proof is
explicitly excluded from this independent review. The reviewer also authored
parts of the previous packet's verification baseline. Accordingly, the checker
review below is an independent review of **root's new adaptation and its
preservation of the frozen baseline**, together with fresh byte/provenance
checks. It is not presented as an author-independent review of the entire
inherited checker design. No inherited mathematical proof is newly certified
by this review solely because its provenance was checked.

The initial source checkout was reservation commit
`9297d8b9b7246f7eb8759945275d5eb6bacfb95f`, based on completed PR28 head
`7798edf53cd771b2f7e9a16eedace03331efe3b0`. The new proof files were not yet a
published frozen source commit. The hashes below identify the bytes read.

## Findings and review timing

No substantive mathematical or scope defect was found in the integral-decoder
proof, exact core/labelled composition, same-family construction, finite
erasure profile, or verifier adaptation at the hashes recorded below. This
source assessment is distinct from the pending compilation and replay gates.

The initial import closure contained 98 project modules. After the core-source
endpoint, erasure-algebra split, and final audit signatures were added, the
reviewer reconstructed the closure again: **100 project modules, eight new
including the audit and exactly 92 inherited mathematical modules, with 77
distinct direct Mathlib import roots**. All 92 source-byte/provenance checks
were repeated successfully at that final source-read checkpoint.

One endpoint-completeness issue was reported to root: the exact unlabelled
decoder value and general labelled optimum did not alone constitute a literal
unlabelled `coreCut` channel-optimality endpoint. A specialization to a singleton
label still requires transport across a different source type. Root accepted
this finding and added a direct core-source optimum in
`ObservationExactCoreOptimum.lean`. The new source and completed audit signature
list were then independently read. Their literal core-source theorem statements
close the source-level coverage gap without assuming a singleton-label
transport. Actual successful Lean checking of those additions remains a
separate pending gate.

## Integral realization of the existing decoder

`ObservationExactIntegralDecoder.lean` uses the existing definitions of
`leftStep`, `rightStep`, `integratedMap`, and `LocalIntegralClosure` directly.
Its finite-step lemmas choose the discrete measurable space and counting
measure on the actual finite outcome type. Finite summability establishes all
three required integrability conditions: the local Kraus Choi density, the
continued branch Choi density, and the local effect density. The actual finite
completeness equation becomes integrated completeness through
`integral_count`.

The equality between the integral and finite maps is proved as an equality of
complex-linear maps using `integratedMap_apply`; it is not supplied as a
hypothesis. The concrete decoder then uses the previously proved completeness
of its C measurement and its outcome-dependent D measurement/B correction.
`afterC_localIntegralClosure` has depth one and
`highMap_localIntegralClosure` has depth two.

These depths belong to the existing grouped BD versus A(label,C) recursive
closure. The actual four-laboratory local realization is provided separately
by the inherited local Kraus-factorization and operational-decoder identities.
The new proof does not identify every grouped local operation with a
four-laboratory local operation, or assert representation of arbitrary
jointly measurable adaptive policies. The generic counting-measure lemmas
require a common finite local output type, exactly as their statements say.
There is no code-rank, source-fidelity, or final-channel-PPT assumption hidden
in the concrete membership theorem.

## Exact labelled composition and same-source scope

The reviewed `bellValues` set contains actual complex-linear channels acting
on `labelCut W`, with the specified class predicate and actual Bell overlap.
It does not build the claimed upper bound into the feasible set.
`ExactBellOptimum` records both memberships of the concrete `highMap`, its
attained value, and an upper bound for every actual CP/TP/completely-PPT-
preserving channel. The three `IsGreatest` conclusions establish attainment,
not merely an upper bound or a possibly unattained supremum.

The classes are precisely the existing finite grouped-LOCC grammar, the union
over finite depths of `LocalIntegralClosure`, and `IsPPTChannel`. The explicit
decoder is a literal four-laboratory local protocol by the inherited
`labelDecoderKraus_local_form` and `highMap_overlap` bridge. The converse is
stronger because it applies to the full grouped PPT class; no unrestricted
measurable-policy representation is asserted.

The scalar evaluation permits arbitrary real weights because it is a linear
matrix identity. The universal weighted optimum correctly requires
nonnegative weights. Normalization is additionally required for the simplified
physical fidelity formulas. With `b = falseMass p c` and
`f = totalWeight H / card(Bits I)`, the two formulas are

\[
F_+ = 1-b(1-f), \qquad F_- = f+b(1-f).
\]

The same existing `highMap` attains both values. Their signs follow the actual
convention that a true label selects the type-zero core.

The final same-family certificate extends `OptimizedFourLabCertificate` for
the exact same code, weights, colors and source matrices. That parent extends
`RealFourLabCertificate`, whose `firstSignal` field is already the literal
inequality of the two `fourTwirl` matrices at `Fin (k+1)`. Therefore ignoring
the separately returned first-signal inequality while unpacking the previous
existence theorem loses no conclusion.

The quantitative gap factors as `(1-2b)*(1-f)`. The proof uses the inherited
`b ≤ d⁻²`, code-weight bound, and `d = 2^n ≥ 2` to obtain a strictly positive
lower bound for every `n ≥ 1`, including `n = 1`. The final existence theorem
retains `k ≥ 3`; it does not silently invoke the stronger `k ≥ 5` hypothesis
required by the prior packet's separate necessity/equivalence results.

## Literal unlabelled core optimum

`ObservationExactCoreOptimum.lean` defines `CoreChannel` on the existing
`coreCut` of the unlabelled source, with no auxiliary label register. Its
`coreMap` is the C helper measurement followed by the existing `afterC`
protocol. Membership in the finite grammar and the depth-two integral closure
uses the actual measurement-completeness identities.

The source proves the local Kraus factorization, sums every branch, and
transports the whole output matrix to the existing `decode` through the
explicit BD/AC regrouping and terminal swap. `coreMap_exact` consequently
uses the actual decoded core value. The universal `codedCore_ppt_bound`
separately transports the inherited positive and negative `typedCover`
majorants to the actual partial transpose on this same input type, then
evaluates their exact trace. Its only operational premise is `IsPPTChannel F`;
rank, normalization, a supplied fidelity bound, or a supplied decoder value
are not premises.

The feasible-value set `coreBellValues` uses actual channels on this input.
The three `IsGreatest` endpoints cover the finite grouped grammar, the union
of finite integral depths, and the full PPT class. These statements provide
the previously missing literal unlabelled universal-optimum endpoint in both
core types. The grouped-cut/four-laboratory realization distinction remains
the same as for the labelled theorem.

## Finite erasure interpretation

The other-author `ObservationErasureAlgebra.lean` defines the restricted code
matrix on the actual finite erased set, and phase-guess probabilities as
normalized cardinalities of its literal fibers. Translation by a selected
preimage identifies each nonempty fiber with the actual linear kernel;
phases outside the image have empty fibers. Rank-nullity and finite vector-space
cardinality give the reciprocal `2 ^ rank` probability. The zero phase lies
in the image, so it attains the best conditional probability. The randomized
guess bound correctly requires nonnegative weights summing to one.

The annihilator equivalence identifies the literal terminal-character
constraint with the kernel of the transposed restricted code. Rank invariance
under transpose therefore gives the character-count formula with denominator
`card(Bits I)`. The known unerased contribution is handled by an explicit
translation of the guessed phase. These arguments need no full-rank or
nonempty-index assumption.

`ObservationErasureProfile.lean` uniformly averages over the actual powerset,
with weights summing to one. Expanding the survival indicator as a product
over the erased set gives the product of the existing per-coordinate weights.
The interchange of finite sums then yields `totalWeight H / card(Bits I)`.
Its last theorem connects this independently defined classical value with the
actual decoder's Bell overlap by equality of the two scalar values.

This is the stated boundary: the new source does not additionally identify
every quantum measurement outcome and Bayesian posterior with a common
probability-space construction. That stronger distributional equivalence is
not needed for the exact-fidelity theorem, whose actual quantum output is
calculated separately. The review does not treat the imported, reviewer-authored
decoder proof as independently reviewed by reading this scalar composition.

## Independent provenance and closure checks

A separate read-only Python inspection reconstructed imports from the actual
source files instead of trusting a recorded module count. It checked the
candidate source roots and rejected divergent aliases. The inherited module
name/path map exactly equalled the 92 `UPSTREAM.json` rows. The previous audit
module is absent from the provenance rows and inherited closure.

For **every** row, the inspection loaded the precise `source_commit:source_path`
using `git show`, compared those bytes with the local source, recomputed its
SHA-256, and recomputed its Git blob using `git hash-object --stdin`. All checks
passed. The previous 70 provenance rows were compared as whole JSON objects
and are unchanged. The 22 previous-round mathematical files are all pinned to
the frozen proof source `c832b4ba6f676325a2af6d11d8016a1d9c134c1b`.

| Source commit | Authenticated rows |
| --- | ---: |
| `02ce4fcf8c394fa73c7caa250ad9c7529eb0437f` | 16 |
| `74e818eebaff252e0b3a43f116f5782aa0da1e73` | 1 |
| `76aeb0c4f84e9919bf46b914b50e2b95efa45afe` | 39 |
| `e215e5e7b592105079254634c57e9bf46d420b02` | 14 |
| `c832b4ba6f676325a2af6d11d8016a1d9c134c1b` | 22 |

## Verifier and workflow preservation

The main verifier's adaptation changes the packet identity, audit module,
scientific-scope text, and adds the previous packet's source root. The checked
gates are preserved: exact Lean version/commit; locked dependency commits and
clean tracked sources; isolated import/output directories; exact inherited
closure-to-pin equality; exact provenance blobs and hashes; source snapshots;
strict source compilation; axiom allowlist; exact audited module closure;
separate `leanchecker --fresh`; and before/after source/snapshot guards.
`lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` remain immutable
recorded inputs alongside the checker and provenance file.

The raw scanner changes only its imported audit module and namespace. Its
direct `ConstantInfo` traversal still includes every project declaration,
private/generated and unsafe/partial declarations included, and follows stored
types/bodies and recursive metadata. It fails on missing constants or open
free/metavariable expressions. Its allowed axiom names remain exactly
`propext`, `Classical.choice`, and `Quot.sound`.

The raw runner preserves authentication of every main proof and configuration
input against the caller's exact proof-source commit. It also authenticates
the raw scanner, runner, and new workflow against that commit, snapshots the
scanner, guards the relevant source/compiled inputs and Lean executable, and
checks the exact raw root-module set and completion marker. It records the
main verifier's status separately and never upgrades a running replay to a
passed replay. No self-referential source-commit literal is introduced.

The workflow fetches all five required provenance commits, obtains only the
closure's requested Mathlib cache roots, preserves strict compilation and
both audits, and binds the raw audit to the checked-out `$GITHUB_SHA`.
On a pull request that is the checked-out merge commit; source equality,
rather than an assumed relationship to a branch name, is the binding.
Read-only repository permissions, credential non-persistence, pinned action
commits, hashed installer, bounded concurrency/timeout, and unconditional
artifact preservation remain unchanged. Downloaded evidence must retain the
two distinct verifier/raw-audit directories rather than conflate their
`verification.json` receipts.

## Final audit and trust boundary

The completed audit imports both the literal core optimum and final labelled
family. Its explicit prints expose the core/label feasible-value sets, the two
certificate structures, and the erasure experiment definitions. Its explicit
checks cover actual decoder entries, integral membership, universal core
bounds and all three core maxima, their labelled counterparts, the erasure
rank/guess/character-average/scalar-bridge endpoints, the positive gap, and
the final same-family existence theorem. No renamed supporting lemma is used
as a substitute for one of these central statements.

The new project closure is intended to be rebuilt from source into fresh
outputs, but Mathlib/dependency compiled imports remain a pinned-cache trust
boundary. Neither the source checks nor this review authenticate every cached
dependency binary by rebuilding its source. Fresh replay covers the safe
imported proof closure using the same Lean kernel, not an independently
implemented kernel. The raw scanner is an additional dependency inspection,
not a replacement proof checker, and trusts Lean's runtime and imported
`ConstantInfo` representation.

At this checkpoint the standalone core source, split erasure files, and final
audit signatures have all received the additional source read and hash/closure
refresh. Local checking was paused because import-only compiler probes were
stalling under shared resource pressure. No compiler/trust setting was relaxed,
and the reviewer did not mirror, remove, or modify another task's resources.
The planned clean hosted run must establish actual strict compilation, both
audits, and fresh replay. Earlier successful development compilations are not
treated as successful checking of later additions or of the final combined
closure.

## Reviewed source bytes

| File, relative to repository | SHA-256 |
| --- | --- |
| `research/four-lab-exact-fidelity/Extensions/ObservationExactIntegralDecoder.lean` | `25fcdf7ed282db0ddfab2e8335613484bbb3ecf96eefd7a6137f75acb7091037` |
| `research/four-lab-exact-fidelity/Extensions/ObservationExactLabelFidelity.lean` | `e882becf8abc59641173a7ca62a93591f4fde1508415c594c4a1b1e5ed4722e3` |
| `research/four-lab-exact-fidelity/Extensions/ObservationExactFourLab.lean` | `630df7c1bd056e35354a35e96572844cedd4d26854f438a87b57303a1d907e80` |
| `research/four-lab-exact-fidelity/Extensions/ObservationExactCoreOptimum.lean` | `c30ee435640751d15adeedf5cf9e002aceb62be3f070221ff9b2bc0be9938aa2` |
| `research/four-lab-exact-fidelity/Extensions/ObservationErasureAlgebra.lean` | `b170dcc8c4cc2402440214757da5a7191161d73070ab521d9f66b88144b90fab` |
| `research/four-lab-exact-fidelity/Extensions/ObservationErasureProfile.lean` | `2933a2674b37d3f964ced3b5a8b42b360769d557f851171949ae694dd23908e6` |
| `research/four-lab-exact-fidelity/Extensions/ObservationExactFidelityAudit.lean` (completed signature list) | `855219b4c7218cb789f9247d01e0561ddd7acf7fcb28fe97b2edc2326ce23f1b` |
| `research/four-lab-exact-fidelity/verify.py` | `4e7e2d7b3095a1d03dca7d54d94156f5b72c5732bb1d8771f9ea405fcbd92765` |
| `research/four-lab-exact-fidelity/UPSTREAM.json` | `3e74e25bbf6d183141f2a71713b97bc00e6c8b75b5d1e665db8c4fa4fa319dd0` |
| `research/four-lab-exact-fidelity/verification-extra/RawAxiomAudit.lean` | `df4241a68df8439da0b28019e155643af05ee4e489de04a588f3bd042ef45286` |
| `research/four-lab-exact-fidelity/verification-extra/run_raw_audit.py` | `009cd099ec45bd9e5117aa972d5ac22ef53ce0fba12fb61dbde79c6b5833ab4c` |
| `.github/workflows/four-lab-exact-fidelity.yml` | `2d5e5aae99ca1eb1e5733a3200ba776048a2acc11eb04c99d4f55797f2ba1f3b` |

## Addendum: strict-compiler repair after the first hosted attempt

Root reported that hosted run `49408220122`, on draft source
`cc9e633b5fc0b30f85490e019c7415caa6a5b348`, reached the literal core-optimum
module and rejected its unused `Fintype.card_ne_zero` simp argument under
warnings-as-errors. That run did **not** complete the combined verification.

The reviewer compared the current core module with that exact source commit.
The only change is `simp [Fintype.card_ne_zero]` to `simp` in the type-zero
branch of `codedCore_ppt_bound`. No theorem statement, hypothesis, definition,
checking option, or workflow input changes. The source-level review found no
mathematical or scope change. The repaired core source has SHA-256
`d4de78f679ff248b71b6b178ede1afad277509a20c0867d5a8816dba297bcd7f`.

The earlier table remains a record of the first reviewed checkpoint. This
addendum reviews the exact compiler repair without rewriting that history.
A subsequent complete strict hosted run, both audits, and fresh replay remain
pending; neither the failure diagnosis nor this small repair is evidence that
those later gates passed.

## Addendum: final-family elaboration repairs and audit import order

Root reported that hosted run `49409545941`, on source
`b328bc1fcddda4a0af1f345a7981463701c19e74`, successfully compiled 96 project
modules, including the literal core and labelled optimum modules, before
failing in `ObservationExactFourLab`. That partial progress is not a successful
combined verification, axiom audit, or fresh replay.

The reviewer compared the latest source directly against that exact commit.
The family module has only two proof changes. First, an explicit `change`
expresses `2 ≤ d` as the real cast of the terminal cardinality before
`exact_mod_cast` uses the already proved natural-number inequality. This only
unfolds the local abbreviation `d`; it adds no hypothesis. Second, the helper
dimension field is filled using
`simpa only [Fintype.card_prod, Fintype.card_fun] using hhelper`.
This rewrites actual finite product/function cardinalities so different
enumeration instances agree on the same dimension. The inherited lower bound,
actual helper type, and certificate fields are unchanged. No theorem statement,
scientific premise, or operational class changes. The final family module has
SHA-256 `6e52e6c9c98b171769ebd5a72c068b0276e5b48e2297730a01ea801b33dd7bb1`.

The audit change only moves the `ObservationErasureProfile` import before
`ObservationExactCoreOptimum` and `ObservationExactFourLab`, so the strict
topological build reaches the previously unchecked erasure source sooner.
The imported module set, declaration-inspection code, axiom allowlist, and
every explicit printed/checked endpoint are unchanged. The reordered audit
has SHA-256
`b7b9a01f80b3a31303a959316e5adf9267080a5201be03f4364f20ec767d93a9`.
An independent import walk again found exactly 100 project modules, exactly
the 92 inherited module/path pins, and 77 Mathlib roots.

No mathematical or scope issue was found in these proof-only repairs or the
audit reorder. The reviewer performed no local compile. The next complete
hosted strict build, both audits, and fresh replay remain pending; this
addendum preserves the earlier hash-specific review history.

## Addendum: erasure-profile elaboration repairs and recovered local checks

The reviewer compared the final `ObservationErasureProfile` directly with
source `b328bc1fcddda4a0af1f345a7981463701c19e74`. Its definitions, public
theorem statements, hypotheses, and imports are unchanged. The repairs make
three existing proof steps explicit: case analysis normalizes the decision
instances for the same universal predicate over a finite set; a displayed
finite double-sum interchange and division calculation replace implicit
simplifier rearrangement; and the last bridge rewrites the already proved
type-one decoder specialization directly. The factors remain exactly the
number of erased subsets, `2 ^ card J`, and the terminal cardinality,
`card (Bits I)`. No rank, nonempty-index, or other scientific assumption is
introduced. The last theorem still states equality of the independently
defined classical half-erasure optimum and the actual quantum decoder's
full-Bell value; it does not assert a probability-space identification of
measurement outcomes and classical posteriors.

The final profile source has SHA-256
`5ccf4616426c9b1be8b32a91dc85908bac6383ad4ebc5f282866f2054a147f78`.
The independently authored `ObservationErasureAlgebra` source is unchanged
at `b170dcc8c4cc2402440214757da5a7191161d73070ab521d9f66b88144b90fab`.
No mathematical or scope defect was found in this proof-only patch. This
review remains independent of the erasure author's implementation; the
reviewer does not claim independent review of the decoder module that the
reviewer authored.

After local imports recovered, the erasure author produced strict native
development receipts with `autoImplicit=false`, warnings as errors, one
Lean thread, exit code 0, and no timeout: 4.781 seconds for algebra and 10.282
seconds for the profile. The reviewer read both receipts and authenticated
their before/after source hashes, compiler executable hash, original log
hashes, and actual generated `.olean` hashes. Both original compiler logs
are empty. The receipts, relative to this packet, are:

| Development receipt | SHA-256 |
| --- | --- |
| `build/erasure-algebra-recovered-native-dev-check.json` | `256cfca6d5a1408467d26c9d07df7f0cfeb387eee7477c6224d0f4c1e2acadb3` |
| `build/erasure-profile-recovered-native-dev-check.json` | `155b317a325f95c2af2b8bdcf03e564fca1aa6f9b25246c213b583065efdb4a8` |

The reviewer ran no compiler for this addendum. These two source-specific
development checks reuse existing compiled imports and establish neither a
clean combined source rebuild nor the final main/raw audits and fresh kernel
replay. Those later gates require their own completed, source-bound receipts;
the earlier failed and pending checkpoints above remain preserved as history.
