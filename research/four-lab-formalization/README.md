# Four-laboratory theorem: actual quantum states and observation thresholds

The explicit coded states now realize the observation part of Theorem 67: the same two positive, normalized matrices have identical global spectra and every proper four-party reduction, identical persistent-C-frame averages through `k` copies, and different averages at `k+1` even with four independent persistent frames. A complete local measurement-and-correction protocol also achieves the high source's Bell-overlap lower bound `1-d⁻²`.

**Verification passed.** The clean build completed all 28 compilation/audit stages. The audit inspected 874 project declarations and generated 392 exported theorem records, allowing only `propext`, `Classical.choice` and `Quot.sound`. The separate-process fresh replay of the full imported closure passed in **800.547 seconds**. A separate [GitHub runner](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49334766290) rebuilt the same source tree and passed its fresh replay in **478.063 seconds**.

Checked proof source: **`01a824014df42bfa2464ea3e113520e4fda4069f`**, tree `36e4c650611d054e1f9d2740d64390d10bad5e75`. The new [verification receipt](verification/coded-cores/verification.json), [theorem inventory](verification/coded-cores/theorems.json), [source binding](verification/coded-cores/source-binding.json), and [hosted check](verification/coded-cores/hosted-check.json) register the exact scope. The historical certificate in `verification/` still covers the earlier generic bridge; it is preserved separately. Counts are coverage inventories, not a count of complete scientific discoveries.

This continues [P1 request #12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12) in [PR #19](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/19), stacked on the earlier actual-state bridge in [PR #14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/14). The full Bell-separation and optimal-dimension theorem remains incomplete. The supervisor retains integration, scientific assessment and external publication responsibility.

Research direction and orchestration: Willy Nilsson. Mathematical and technical work: ChatGPT.

## Sources and exact mathematical scope

The scientific source is `0ea48977eb5831fd03b8fa08d5ce628e680fb21a`, particularly Theorem 67 (`allorders`), the coded preparation (`codedphase`), and Proposition 69 (`powercriterion`) in `research/observation-thresholds/observation.tex`. The preserved discovery branch subsequently advanced to `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3`. Its manuscript and proof files are unchanged by this continuation.

The prior generic bridge was checked at proof source `8490e7580781f672c2c365f3f7743a092313e82b`; its immutable [source binding](verification/source-binding.json), [receipt](verification/verification.json) and [theorem inventory](verification/theorems.json) remain available. The comparison module is still imported at exact Git blob `4bcd2e3a7e1b792a6cebd0c95a4d4693a6bb1fb5`.

The current implementation branch is `formalize/2026-12-14-four-lab-coded-cores`. Its scope is the same concrete quantum states throughout, without supplied density, common-marginal, computed-witness or Haar-equality premises.

## The actual prepared states

For finite terminal bit indices `I` and raw-coordinate indices `J`, let `H : Matrix I J (ZMod 2)` be a binary matrix. Write

\[
G=(\mathbb F_2)^I,\qquad d=|G|,\qquad L=16^{|J|}.
\]

Each helper has one flag and one data qubit per raw coordinate. Its local basis is `J → (ZMod 2 × ZMod 2)`. The definitions implement the flag signs and, for type one, the swap of the two helper data qubits. From these entries the proofs derive actual unitary representations

\[
R_{T,u}=\bigotimes_{j\in J}Y_T^{(H^{\mathsf T}u)_j},\qquad
W_T=\frac1{dL}\sum_{a,b\in G}|a,a\rangle\langle b,b|\otimes R_{T,a+b}.
\]

`preparedState_eq_codedCore` identifies this Fourier matrix with the literal uniform preparation over `y : J → ZMod 2`: a normalized phase-Bell projector indexed by `Hy`, tensored with records `(I + (-1)^y_j Y_T)/16`. This establishes the connection to the protocol's physical preparation rather than assuming it.

The Gram construction proves positivity and trace one. An explicit global controlled unitary conjugates the two matrices, giving equal characteristic polynomials. This global unitary certifies the spectrum; it is not asserted to be a local protocol.

Four entrywise partial-trace identities imply equality on every proper subset of the four laboratories. The generalized reduction function sums exactly the discarded coordinates, including the empty retained set. For the labelled states, the entire label register is retained whenever C is retained and traced whenever C is discarded.

Physicality, preparation equivalence, matching spectra and proper reductions hold for arbitrary binary `H`. Actual full row rank, `H.rank = Fintype.card I`, and `Nonempty I` are needed for the strict witness. Injectivity of `Hᵀ` is derived from rank-nullity.

## End-to-end observation statement

The main endpoint is **`Extensions.ObservationFourLabThreshold.coded_fourLab_threshold`**, in [ObservationFourLabThreshold.lean](Extensions/ObservationFourLabThreshold.lean).

For any full-row-rank binary `H`, at least one terminal bit, `R > 1` and `k ≥ 3`, construct the exact rational labels from the original comparison proof. The two sources are `rationalCorePlus H R k` and `rationalCoreMinus H R k`, with the label inside laboratory C. Positive labels select type zero in the plus state; reversing the assignments defines the minus state.

The theorem proves all of the following about this same pair:

1. Both matrices are positive semidefinite and have trace one.
2. Their characteristic polynomials agree, backed by an explicit global unitary conjugation.
3. Their reduced density matrices agree on every proper subset of A, B, C and D.
4. For every `m ≤ k`, their full joint matrix-valued Haar averages agree when only C has an unknown unitary. This unitary acts on the whole label-plus-helper space and is reused across copies; all A, B and D indices remain open.
5. At `k+1` copies, their full matrix-valued averages differ when all four laboratories independently draw Haar unitaries, each reused across copies.

These are the two observation experiments specified in Theorem 67. The compiled lower-order conclusion is the C-only average, and the higher-order conclusion is the four-local average. A separate theorem identifying the lower-order four-local average by iterated averaging is not part of this certificate.

### Why the first difference survives

For `m = r+4`, the witness uses `(01)(23)` at both terminals, fixing later copies, a full `m`-cycle at C, and its inverse at D. The proof evaluates the literal contraction of `W_T`, including all terminal sums, to

\[
L^{1-m},\qquad
L^{1-m}\frac1{d^2}\sum_{u,v\in G}
4^{|\operatorname{supp}(H^{\mathsf T}u)\cap\operatorname{supp}(H^{\mathsf T}v)|}.
\]

The second coefficient is strictly larger for a full-row-rank code and nonempty terminal bit set. The actual full C cycle forces the orthogonal label to be constant over all copies, producing exactly the signed power sum at that order. Its nonzero value at `k+1` is derived from the rational-label construction. Products of local copy permutations commute with the four independent collective unitaries, so their trace difference survives the actual normalized product-Haar integral.

The lower-order proof derives the complete collective-unitary commutant in the needed dimension range, its permutation-trace separation, continuity, integrability and full retained-system equality. The rational labels discharge their own dimension restriction. Singleton cycles use the common helper reduction and impose no first-moment balance condition.

`coded_fourLab_hermitian_witness` also extracts an actual Hermitian observable, proves that it commutes with every collective local frame, and proves different real expectations on the two actual four-Haar averages. Hermiticity of those integrable matrix averages is derived.

A first nonzero invariant establishes exact distinction. It does not establish a fixed decision error from `k+1` copies.

## A complete local decoder and the high-source bound

The decoder is an actual finite family of Kraus matrices. Each branch factors into identity at A, an outcome-dependent phase unitary at B, a local bra at C, and a local bra at D. For the labelled version, C's bra includes its label. C and D announce their classical measurement outcomes and B applies the prescribed correction.

`decoderKraus_complete` and `labelDecoderKraus_complete` prove that the summed effects equal the identity. The resulting output retains every outcome, is positive semidefinite and has trace one. `decode_type_zero_core` proves that this protocol maps the same type-zero coded state to the exact full `d`-dimensional Bell projector.

For the labelled plus state, positivity of the other branches gives

\[
\operatorname{Tr}(\Phi_d\,\Lambda(\omega_+))\ge 1-\frac1{R-1}.
\]

`rationalCorePlus_overlap_dimension_bound` chooses `R = d²+1` and proves the achievable bound `1-d⁻²`. The target `Φ_d` is a normalized rank-one Bell projector, so this trace overlap is the manuscript's unconditional squared fidelity. The theorem concerns this explicitly factored protocol. A generic inductive formalization of all finite-round LOCC protocols and the low-source converse remain separate obligations.

## Verification and reproducibility

[verify.py](verify.py) checks Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, the complete dependency lock, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and the tracked source state of every pinned dependency. It snapshots all project inputs and rebuilds them into isolated output with `-DautoImplicit=false -DwarningAsError=true`.

The compiled-environment audit inspects every project declaration, including private and generated declarations, and recursively checks dependencies against only `propext`, `Classical.choice` and `Quot.sound`. Exported theorem types and axiom lists are generated from the environment, not inferred from source-name searches. Principal endpoints are also printed with explicit parameters to expose the copy types and helper spaces.

The final gate is `leanchecker --fresh -v Extensions.ObservationFourLabAudit`, which replays imported and local constants from an empty environment in a separate process using the Lean kernel. It is not an independently implemented verifier. New project sources are rebuilt against pinned compiled dependency imports; the run does not recompile every dependency source. Independent AI reviewers also check statement correspondence and operational meaning; those reviews are not human expert reviews.

From a clean checkout with the pinned Lean and locked dependencies installed:

```bash
lake exe cache get
lake env python3 research/four-lab-formalization/verify.py --output build/four-lab-verified
```

A read-only dependency cache may be supplied with `--deps-root`. The output directory must be new or empty. The dedicated GitHub workflow invokes this same verifier and preserves the machine-generated logs, source identities and theorem inventory.

## Remaining central work

The low-source upper bound still needs its universal operational converse on these same matrices. A direct partial-transpose majorant route can reuse the repository’s existing PPT-channel machinery; exact erasure-decoder optimality can follow the central theorem. The good-code existence argument must supply the weight bound at `|J|=4|I|`. The optimal real-label family is needed for `dim D=d⁸` and `dim C=O(k³d¹²)`; the explicit rational labels used here do not establish that sharper size. The full moment-necessity direction also remains unformalized.

The next substantive proof sequence is recorded in [NEXT_CORE_TARGET.md](NEXT_CORE_TARGET.md). The main claim registry and proof queue remain unchanged because this work has its own scoped intake and the supervisor owns central integration. No verification status for the complete Theorem 67 or publication-readiness upgrade follows from this partial certificate.
