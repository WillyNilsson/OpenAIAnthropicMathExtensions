# Four-laboratory theorem: actual-state formalization

The lower-order observation bridge is implemented for the existing explicit rational labels: the same normalized positive labelled states have identical full joint Haar averages through the prescribed copy order. The clean strict rebuild, all-declaration axiom audit and combined fresh kernel replay have all passed. Exact commands, source hashes and logs are preserved with the result.

This implements the first target in [P1 request #12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12). The full four-laboratory Bell-separation theorem remains incomplete. The exact distinction between the checked generic construction and the remaining physical claims is recorded in [claims.json](claims.json).

Research direction and orchestration: Willy Nilsson. Mathematical and technical work: ChatGPT. The research supervisor retains integration, scientific assessment and external publication responsibility.

## Exact source and ownership

Checked proof-source commit: **`8490e7580781f672c2c365f3f7743a092313e82b`**. The [source binding](verification/source-binding.json) records the exact source/tree identity and the successful pre-commit verification run.

Discovery source: `0ea48977eb5831fd03b8fa08d5ce628e680fb21a` on `research/2026-12-14-observation-thresholds`. The relevant statements are Proposition 69 (`powercriterion`) and Theorem 67 (`allorders`) in `research/observation-thresholds/observation.tex`. The [specialist handoff](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/0ea48977eb5831fd03b8fa08d5ce628e680fb21a/research/observation-thresholds/README.md#p1-request-for-the-formalization-specialist) specifies the actual-state lifting target.

Implementation branch: `formalize/2026-12-14-four-lab-state-bridge`; [PR #14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/14). This branch owns its new proof directory, task, brief and dedicated verification workflow. The discovery manuscript and existing proof files remain unchanged. The imported `ObservationComparison.lean` is checked against exact Git blob `4bcd2e3a7e1b792a6cebd0c95a4d4693a6bb1fb5`.

Before publication, the discovery branch advanced to `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3`. This contribution preserves that update. Its proof import and dependency pins are byte-identical to the checked snapshot; every recorded input hash was rechecked in the publication tree. The new manuscript sections in that discovery update are outside this proof certificate.


## Main proved statement

The principal theorem is **`Extensions.ObservationFourLabBlindness.tagged_haar_blindness`**, in [ObservationFourLabBlindness.lean](Extensions/ObservationFourLabBlindness.lean).

Let `E` denote all retained systems and `H` the original helper. For arbitrary finite bases, suppose `W false` and `W true` are complex positive semidefinite trace-one matrices on `E × H` whose partial traces over `H` agree. Let `R > 1` and let `k` be any natural number. Use the existing exact rational label distribution `Tag R k` with probabilities `p_l` and type function `c_l` to form

\[
\omega_+=\sum_l p_l |l\rangle\langle l|\otimes W_{c_l},\qquad
\omega_-=\sum_l p_l |l\rangle\langle l|\otimes W_{1-c_l}.
\]

The formal matrices are indexed by `E × (Tag R k × H)`. The label belongs to the helper. The theorem proves positivity and trace one for both actual matrices, equality of their reductions after tracing out the entire enlarged helper, and

\[
\mathcal T_m(\omega_+)=\mathcal T_m(\omega_-)
\qquad\text{for every }m\le k,
\]

where `jointTwirl` is the actual matrix-valued integral

\[
\mathcal T_m(\omega)=
\int_{U\in U(\mathrm{Tag}\times H)}
  (I_{E^{\otimes m}}\otimes U^{\otimes m})
  \omega^{\otimes m}
  (I_{E^{\otimes m}}\otimes U^{\otimes m})^\dagger
  \,d\mu_{\mathrm{Haar}}(U).
\]

The copies are explicitly reindexed into retained-system and helper coordinates. The Haar measure has total mass one. The unitary acts on the **whole label-plus-data helper**, and the same unitary is used at every copy. Every retained-system row and column index remains open, including off-diagonal coherences. This is equality of the complete averaged matrices, so any measurement applied to these equal matrices has the same outcome probabilities.

There is no remaining dimension, commutant completeness, normalization, integrability, contraction-formula or supplied-average-equality premise in this rational-label endpoint. Its only scientific premises concern the original core states and their common reduction. The construction proves the required helper dimension bound internally. It covers the zero-copy and small-`k` boundary cases as well as the manuscript's `k >= 3` range.

**Label orientation:** `ObservationComparison.choice = true` denotes a positive signed label. For the manuscript convention `T_i = 1` on negative labels, use `W true = W_0` and `W false = W_1`. This preserves the later high/low fidelity orientation.

## What the proof establishes along the way

| Module | Mathematical role |
|---|---|
| `ObservationPermutation` | Derives open permutation contractions, their decomposition over actual cycles, and constancy of labels from the block matrix entries. Different cycles may reuse the same label. |
| `ObservationLabelStates`, `ObservationLabelMoments` | Lifts the existing finite cancellation to complex matrix entries and supplies the literal signed-power-sum interface. |
| `ObservationLabelDensity` | Proves positivity, normalization, common reduction and the enlarged-helper dimension bound for the actual tagged matrices. |
| `ObservationTensorInvariant` | Proves that the actual collective-unitary commutant is the span of copy permutations when copy count does not exceed helper dimension. Its final premise concerns actual unitaries; the all-matrix variant is derived. |
| `ObservationTensorBlocks` | Identifies the copied state with its regrouped matrix, matches the contraction orientation to permutation traces, and preserves all retained-system blocks. |
| `ObservationUnitaryHaar` | Proves compactness of the actual unitary group and constructs probability Haar measure normalized on the entire group. |
| `ObservationTensorHaar` | Proves continuity and integrability of the actual conjugation map, invariance of its average, preservation of permutation traces and equality of full joint averages. |
| `ObservationFourLabBlindness` | Composes the entire chain for the same normalized positive tagged states. |

Singleton cycles use equality of the original helper reductions. Accordingly, cancellation is required only at orders two through `k`; the first signed moment remains unrestricted. This retains the label bias used by the later Bell-conversion argument.

The general real-label theorem `jointTwirl_labelled_eq_of_signed_moments` takes precisely those signed power sums and preserves an explicit stable-dimension condition. It is not presented as the dimension-free general-label version of Proposition 69. The rational physical endpoint discharges its own size condition.

## Verification and reproducibility

[verify.py](verify.py) checks Lean 4.33.1, the exact compiler commit, the full dependency lock and the tracked source state of each pinned dependency. Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. It snapshots the exact proof inputs, builds all modules into new isolated outputs with `-DautoImplicit=false -DwarningAsError=true`, and inspects the compiled environment.

The environment audit checks **every project declaration in this closure**, including private and generated declarations, and recursively checks their axiom dependencies. The exported theorem inventory is generated from the compiled environment, with actual types and axioms. The main endpoint is also printed with explicit parameters so the normally hidden `Fin m` copy type is visible. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The final gate is one `leanchecker --fresh -v Extensions.ObservationFourLabAudit` process. According to the [pinned checker source](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean), this replays all imported and local constants from an empty environment. It uses the Lean kernel in a separate process; it is not an independently implemented external verifier. The new proof sources are rebuilt against pinned compiled dependency imports, and their imported proof constants are freshly replayed. The run does not recompile every dependency from source.

The [verification receipt](verification/verification.json) records all twelve successful stages, including the 748.283-second fresh replay. The audit inspected 293 project declarations and exported 117 theorem records, including the unchanged imported comparison module; these are coverage inventories, not a count of completed scientific claims. The [theorem inventory](verification/theorems.json) registers every exported theorem in the composed closure. The [source binding](verification/source-binding.json) separately connects the checked bytes to the published proof commit. Independent AI source/type reviews checked the cycle proof, actual unitary commutant, measure normalization, retained-system operator, and final wrapper. These are not human expert reviews.

From a clean checkout with the pinned Lean and locked dependencies installed:

```bash
lake exe cache get
lake env python3 research/four-lab-formalization/verify.py --output build/four-lab-verified
```

A read-only dependency cache may instead be supplied with `--deps-root`. The output directory must be new or empty. The dedicated GitHub workflow invokes the same verifier and retains its generated evidence; a workflow that merely checks the unrelated root project does not cover this nested extension.

## Remaining four-laboratory work

The next substantive target is the **same coded core states** used in the manuscript: their actual matrices, positivity, normalization, common reductions and spectra. That supplies the concrete physical instantiation for the generic observation theorem above and fixes the objects for the next two bridges.

The opposing-cycle invariant must then establish the first difference at order `k+1`, including the nonzero factor and Hermitian observable. The conversion proof must establish the actual unconditional full-size squared Bell-fidelity bounds under the stated finite-round LOCC model, connecting the partial-transpose converse and the code-erasure decoder to those same states. Optimal real-label size and the polynomial helper-dimension claim remain separate; the rational tag construction does not prove that dimension estimate. The full moment-necessity direction also remains unformalized here.

The full Theorem 67 is therefore not marked verified. Known-source conversion and unknown persistent-frame observation retain their distinct definitions. A first nonzero invariant does not establish reliable discrimination at fixed error. The main claim registry and proof queue remain unchanged pending the supervisor's integration of the precisely scoped result.

The next bounded construction and a direct isometry-based proof route are specified in [NEXT_CORE_TARGET.md](NEXT_CORE_TARGET.md).
