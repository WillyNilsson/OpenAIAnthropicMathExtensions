# Proposed manuscript and registry integration for OAME-014

**Prepared:** 2026-12-14.
**Status:** proposed text; no manuscript, global registry, root release or PDF was changed.
**Target:** `notes/repetition.tex`, SHA-256 `9a2d6ebcc08bd4702d0e5b05c209a0d7254649c31a0901f17836ea7ee90ab768`.

## 1. Application gate

**Current checkpoint:** the final local combined build, complete declaration audit, full fresh kernel replay, seal and source binding have passed. The separate hosted packet run [49370517945](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49370517945) also passed every stage and the seal on source `19d94001873ab44b8525d5d090843b60299c9afa`. The fully populated claim lists are ready; coordinated root release integration remains the supervisor's next action.

Apply the text below only after the final packaged 32-module round-two packet has a successful completed verification receipt and seal, the exact source snapshot is bound to an immutable published tree, and the supervisor has synchronized the complete root audit and generated claim map. At initial preparation, `/workspace/scratch/ec5bde2533fa/repetition-round2-final-verification/verification.json` still reported `result: "running"`. Specialist II subsequently relocated all 44 packet source files, without changing proof bytes, to `research/repetition-formalization/Extensions/`. The [source-layout record](SOURCE_LAYOUT.json) gives each current repository path and canonical compiled path. That packaging change requires a new complete verification run. These proposed passages describe the intended verified release, not an unfinished or superseded run.

The associated [REGISTRY_INTEGRATION.json](REGISTRY_INTEGRATION.json) supplies replacement templates for `positive-hs-tensor` and `real-test-pair-law`, mandatory flagship declarations, a complete module-based population rule for their supporting declarations, current packet source hashes and queue changes. Copy full compiled theorem types and axiom dependencies from the completed run's evidence; do not treat prose summaries as extracted types. Qualified Lean names are stable across packaging. The proposed source hashes now use the repository paths in `SOURCE_LAYOUT.json`; the corresponding compiled module paths still begin with `Extensions/`.

This is internal AI integration work. The author wrote `RepetitionTensorTheorem` and several dependencies, and separately reviewed other agents' operational interfaces in [OPERATIONAL_REVIEW.md](OPERATIONAL_REVIEW.md). The new `RepetitionComplexRate` mathematics is assigned to the coordination reviewer. No independent human review, scientific priority assessment or independently implemented proof checker is claimed.

## 2. Scope to report

| Manuscript result | Main actual endpoint | Formal scope and boundary |
| --- | --- | --- |
| `tn:main`: positive operator tensor multiplicativity | `Extensions.RepetitionTensorTheorem.complexLocalNorm_localTensor`; `positiveLocalNorm_localTensor` | Arbitrary finite complex laboratories; positive global scores; unequal local dimensions; regrouping by laboratory. Local complex matrix tests are unrestricted apart from Hilbert–Schmidt normalization. |
| `tn:main`: exact tensor powers | `Extensions.RepetitionTensorTheorem.powerNorm_eq_pow`; `complexLocalNorm_copies` | Every natural copy count, or any finite copy index. Zero scores and empty alphabets are included. No supplied asymptotic upper bound or assumed multiplicativity survives in the final statements. |
| `op:finite`: all-copy conjugate-pair control | `Extensions.RepetitionLaw.support_copies_le_pairValue` | Actual support over normalized complex product vectors; each laboratory can entangle all its copies. The companion state bound covers their real convex hull. |
| `op:gproduct`: control-value multiplicativity | `Extensions.RepetitionOperationalProduct.pairValue_localTensor` | Distinct positive scores, arbitrary finite local dimensions, literal regrouped product. |
| `op:chain`: general complex root limit and inequalities | `Extensions.RepetitionComplexRate.tendsto_supportRoot_regularized`; `operational_control_chain` | Complete root sequence, including zero scores. The general complex limit is bounded by the conjugate-pair value; equality with that value is not asserted. |
| `op:realexact`: real-score equalities | `Extensions.RepetitionLaw.real_even_repetition`; `Extensions.RepetitionRate.regularizedSupport_eq_pairValue` | Positivity and `Y.transpose = Y` in the displayed product basis. All local inputs remain complex. Exact even lengths and the full root limit are covered; odd finite values are not generally determined. |
| `op:tail`: half-exponent all-success bound | `Extensions.RepetitionTail.support_repetition_half_rpow`; `separable_repetition_half_rpow` | Effects `0 ≤ M ≤ I`; literal support and the Born score of each grouped separable input; zero and zero-copy cases included. |
| `op:tailbound`: finite binary upper tail | `Extensions.RepetitionTail.tail_binary_relativeEntropy_closed`; `tail_eq_zero_of_support_zero` | Actual Born distribution. The entropy formula assumes `0 < h(M) < t ≤ 1`; the zero-support case is separate and exact for positive copy count and threshold. No matching type-law lower bound is supplied. |

The formal support functions use suprema. The numerical variational identities agree with the manuscript's finite-dimensional maxima, but this packet does not separately prove optimizer attainment or construct a maximizing state. It also does not supply practical Ramsey selection thresholds.

## 3. Exact replacements in the verification section

### A. Replace the old finite-components paragraph

Replace the complete paragraph beginning `The companion Lean development checks specific finite components.` and ending `the upper bound remains a hypothesis.` with the following two paragraphs. Leave the immediately following `WernerTwoCopy` / `WernerQuantum` paragraph unchanged.

```latex
The companion Lean development proves the positive operator tensor
theorem, Theorem~\ref{tn:main}, for actual finite complex matrix
tensors. \texttt{Extensions.\allowbreak{}RepetitionTensorTheorem}
proves multiplicativity both for the positive local
Hilbert--Schmidt norm and for arbitrary complex local matrix
tests, with unequal local dimensions permitted. Its exact
tensor-power theorem includes the zero operator and zero-copy
cases. The development constructs the uniform common-subset
mixture, universal covariance and square-root comparison,
arbitrary-coordinate Gram estimate, and ordered limiting
argument. The final theorem assumes neither permutation
symmetry nor a supplied asymptotic upper bound. The earlier
\texttt{Extensions.\allowbreak{}RepetitionBridge} result remains
a separately scoped conditional sequence lemma; it no longer
describes the boundary of the tensor formalization.

The operational development proves the two-copy control
identities and inequalities in Theorem~\ref{op:control}, and
the half-exponent all-success and finite binary upper-tail
bounds in Theorem~\ref{op:tail}. These statements use the
literal grouped-copy operators, normalized complex product
inputs, their finite classical mixtures, and the Born
distribution of the separate binary measurements. They allow
arbitrary entanglement among the copies within each laboratory.
\texttt{Extensions.\allowbreak{}RepetitionComplexRate} proves
existence of the full root limit for arbitrary positive complex
scores. The exact even-copy law and equality of that limit
with the two-copy control value retain the product-basis
reality hypothesis; local inputs remain complex. The finite
tail theorem includes the complete-success endpoint, with
zero single-copy support handled by a separate exact theorem.
The formal variational definitions use suprema; optimizer
attainment is not a separate result of this packet.
```

### B. Replace the old verification-and-boundary paragraph

Replace the complete paragraph beginning `These modules use Lean 4.33.1 and the` and ending `and entropy interpretations remain written proofs.` with this exact paragraph:

```latex
These modules use Lean 4.33.1 and the
\href{https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474}{pinned Mathlib revision}.
The separate round-two evidence records a strict clean build
of the combined local source closure, the complete imported
module inventory, the actual compiled theorem types and
recursive axiom dependencies, and a fresh Lean-kernel replay.
Only \texttt{propext}, \texttt{Classical.choice} and
\texttt{Quot.sound} are permitted. An unchanged-source seal
and immutable source binding identify the checked proof and
configuration files. Pinned compiled external dependencies
are reused rather than rebuilt from source; the fresh replay
uses Lean's kernel, not an independently implemented checker.
The historical foundation evidence and the preserved
pre-integration evidence remain separate, and reused
Observation modules retain their source attribution. The
constructive finite-outcome type and histogram law, its
entropy remainder, the memory and CEMI arguments, and the
all-copy separable Werner entropy interpretation remain
outside this formalized packet. A finite binary upper-tail
bound does not establish those asymptotic claims. Internal
AI review does not constitute independent human review.
```

The sentence about an immutable source binding is gated on that binding actually existing. A branch base commit that omits the new proof sources does not satisfy it. Likewise, a successful individual-module build is not a substitute for the final clean combined receipt and replay.

The existing first paragraph of the verification section may remain: its statement that finite numerical computations do not certify uniform selection or the order of limits is correct. The replacement above distinguishes the actual formal proof from those diagnostics. The existing paragraph about `tensor_audit_checks.py` is unchanged and remains a numerical-diagnostic claim, not formal evidence.

## 4. Companion consistency edits

### Abstract

Replace the final abstract sentences:

```latex
Specific algebraic and
sequence components are checked in Lean; the full mathematical
arguments have not been independently reviewed or fully formalized.
```

with:

```latex
The positive operator tensor theorem and the two-copy control,
real even-copy and half-exponent repetition laws are formalized
in Lean. The constructive type law, memory arguments and
all-copy separable entropy interpretation remain written
proofs, and the work has not received independent human review.
```

The source currently places `Specific algebraic and` on the same line as the preceding sentence. Apply this as a text replacement, preserving that preceding sentence.

### Final paragraph on practical thresholds

Replace only:

```latex
Sharper constructive
thresholds and a full formalization of the covariance
and Gram argument would strengthen the verification of
the main theorem.
```

with:

```latex
Sharper constructive
thresholds would improve the quantitative content of the
selection argument; the formal proof establishes the required
uniform existence without providing a practical threshold.
```

Keep the preceding statements about general complex effects and undetermined odd finite lengths. The general complex root-limit theorem does not prove equality with the conjugate-pair bound.

### Optional submission-summary refresh

After the supervisor integrates the claims and generated evidence, the following is a concrete replacement for `research/registry.json:papers.repetition.submission.plain_summary`:

> A positive-operator Hilbert--Schmidt tensor theorem gives a universal half-exponent upper bound and an exact even-copy law for scores real in a product basis, while all local optimizations remain complex. These central tensor and operational results, including the general complex root limit and finite binary upper-tail bound, have Lean proofs. The constructive general type law, memory/CEMI consequences and all-copy separable Werner relative-entropy formula remain written or partially formalized. The work has received internal AI review, not independent human review.

This summary is proposed only. It does not change submission state, requested trust classification, scientific-priority language or publication authorization.

## 5. Registry and queue integration

The concrete JSON proposal follows the existing registry schema: a dictionary of claims keyed by ID, with `title`, `kind`, `scope` and a list of qualified `formal` declarations. `tools/evidence.py` forbids `uses` on a `lean` claim because kernel declarations carry their proof dependencies. Accordingly, the two proposed replacements remove their old `uses` fields. The earlier conditional `repetition-sequence-rigidity` claim stays unchanged; its explicit premise is not erased or relabeled.

The supervisor must synchronize the complete public theorem set with the root audit before regenerating registry evidence. `tools/evidence.py` enumerates every root `Extensions/**/*.lean` source; `tools/Audit.lean` exports every public theorem in the imported root modules. Merely adding the flagship endpoints to the registry would therefore be insufficient. The JSON templates specify 17 mandatory flagship names and an exact partition of all six foundation and 32 round-two modules between the two claims. The companion JSON now contains the complete lists populated from the actual strict compiled rows: 625 declarations for the tensor claim and 128 for the operational claim, with all 17 flagship names retained separately. The population covers all 753 packet records exactly once. Recheck this complete coverage and existing-name collisions against the supervisor's final integrated root before applying it. Supporting lemmas remain evidence for these two scientific claims, not additional scientific discoveries.

The current standalone checkout location is `research/repetition-formalization/Extensions/`, mapped to the same `Extensions.*` module layout in the clean compiled snapshot. [SOURCE_LAYOUT.json](SOURCE_LAYOUT.json) records 44 relocated files with unchanged proof bytes. The inherited root retains its 97 source modules; no audit exemption is needed. The receipt and seal must bind both paths and their common source hash, and must reject silent overlay collisions. The five reused Observation modules keep their original attribution and require coordination with that workstream if they later enter the global root registry. `RepetitionAudit` remains scoped verification tooling inside the packet. Specialist II implemented the packaging change; this proposal edits no Lean or verification script.

Keep `repetition-analytic-closure` **active**, and add only `positive-hs-tensor` and `real-test-pair-law` to its `closed_claims` after the evidence gate is met. Its broader target includes work that this packet does not close. Preserve the old foundation evidence and add the completed round-two evidence as a separate record.

| Claim to retain | Status to retain | Remaining mathematical work |
| --- | --- | --- |
| `repetition-type-law` | `written` | Actual attainable pair-law optimization; constructive histograms and parity; singleton columns; bounded total relative-entropy remainder; exact-type and asymptotic lower-bound arguments. |
| `repetition-memory` | `written` | Rotated recovery, positive-map resolvent, invariant pinching and four-factor trace argument in the actual memory setting, including the limiting CEMI consequences. |
| `werner-separable-entropy` | `partial` | All-copy regularization, symmetry, convex duality and the separable-set entropy correspondence. The existing finite two-copy physical optimum remains a separate formal result. |

The finite binary Chernoff result is an upper bound for the actual test. It is not the constructive general type/histogram law. The packet also does not establish a formal family proving dimension-uniform sharpness of the one-half exponent; retain that distinction when mapping `op:sharp` or updating a summary.

No changes to the manuscript, global registry, formalization queue, root release, publication-intake register, generated appendix or PDF are performed by this proposal. Those shared integration and publication actions remain with the supervisor.
