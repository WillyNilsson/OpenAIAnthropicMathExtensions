# Four-laboratory release assessment

**Review date:** 14 December 2026. Final live check: 18:39 UTC / 19:39 Europe/Stockholm.  
**Repository:** [WillyNilsson/OpenAIAnthropicMathExtensions](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions).  
**Reviewed endpoint:** [PR24 at `08f9402f9e7ddcdc691978c0353fa164b61276c7`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/24), with frozen proof source [`76aeb0c4f84e9919bf46b914b50e2b95efa45afe`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/76aeb0c4f84e9919bf46b914b50e2b95efa45afe).

## Decision

**The scoped rational-label four-laboratory result is ready for source integration and accurately scoped public presentation.** This bounded review found no concrete mathematical defect, substituted premise, or source/evidence mismatch in its principal endpoint. The actual PPT converse and the existence of a suitable full-rank binary code have now been proved. They should no longer be listed as wholly open.

The result does **not** close the optimized helper-C dimension in the manuscript's full Theorem 67. It also does not formalize the manuscript's general observation laws, exact type-one/weighted optimum equalities, or a representation theorem for every abstract continuous-outcome LOCC policy. A release must retain these distinctions. No source correction was needed or made by this audit.

This is an AI-assisted mathematical and source/evidence review, not independent human review, a new local Lean replay, a novelty certification, or venue acceptance. The public Git source and passed checks support the specific declarations below.

## 1. Exact editions and verification

The requested ancestry was checked with Git. All three ancestry edges hold.

| Stage | Exact PR head | Frozen proof source | Added scientific scope |
|---|---|---|---|
| [PR8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/8) | `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3` | Same manuscript edition | Observation manuscript and existing rational-label algebra; the later quantum/operational endpoints are not attributed retroactively to this head. |
| [PR14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/14) | `0ee7082056707fe16f47831f2064ef2012bc1a0f` | `8490e7580781f672c2c365f3f7743a092313e82b` | Actual normalized Haar average of the complete joint states, retaining the non-helper indices; rational tags discharge the dimension condition. |
| [PR19](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/19) | `4310383dbd33a9ddf228bd6396debe6e27d4cad2` | `01a824014df42bfa2464ea3e113520e4fda4069f` | Actual coded preparations, common spectra and proper reductions, first surviving four-frame signal, and complete high-source decoder. |
| [PR24](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/24) | `08f9402f9e7ddcdc691978c0353fa164b61276c7` | `76aeb0c4f84e9919bf46b914b50e2b95efa45afe` | Actual positive cover and universal PPT converse, internal good-code existence, finite adaptive protocols/reset, and combined rational-family certificate. |

The proof-source trees are respectively `c7a2d94d923fbd9da37e4357202e72158e96029d`, `36e4c650611d054e1f9d2740d64390d10bad5e75`, and `e5cc68ad3fb4fc11d5518b79101dac927a323963` for PR14, PR19, and PR24. Their evidence heads include later receipts and handoff material. Historical receipt claims were checked against their own edition rather than assuming every old audit wrapper remained unchanged in PR24.

| Proof edition | Bound inputs | Strict stages, excluding fresh replay | Exported theorem records / inspected project declarations | Recorded local fresh replay |
|---|---:|---:|---:|---:|
| PR14 | 14 | 11 | 117 / 293 | 748.283 seconds, exit 0 |
| PR19 | 31 | 28 | 392 / 874 | 800.547 seconds, exit 0 |
| PR24 | 61 | 57 | 875 / 1,899 | 884.618 seconds, exit 0 |

The audit recomputed the relevant input, receipt, log, inventory, and upstream-source hashes. All checks passed. The reproducible checker is [check_source_evidence.py](check_source_evidence.py), with detailed results in [source-evidence-check.json](source-evidence-check.json).

### Latest hosted PR24 evidence

[Dedicated run 49356579079](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49356579079) succeeded. Its actual checkout was merge commit `ba991b1ae2afe72fd64e3cda6564db2ce023fe36`; that tree equals the exact PR24 head tree, `a1599e1c5052fe89324280dacd4be0a4da98486e`. Thus this is evidence for the reviewed head, not merely a similarly named branch.

The hosted run rebuilt the same 61 inputs, exported the identical 875-record theorem inventory, and passed fresh imported-closure replay in **516.363 seconds**. Artifact `16794666518` was downloaded and all 62 evidence files preserved. Its archive SHA-256 is `45f93f7d7da25ac1ca050bd4c9853b7441407c7e5995d63dec4856971669c9e4`; the receipt SHA-256 is `c64435294b6f6a71c3c08c9431dc5814b3c01d31d45bde8cbab7669994fd095a`.

The earlier proof-source run [49351288170](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49351288170), with a 503.839-second fresh replay, remains valid historical evidence and was not overwritten. The later exact-head run is additional evidence.

At the final live check, [Check research 49356579074](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49356579074) and [Research coordination 49356579044](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49356579044) also succeeded. Check research includes the locked central project audit/replay, numerical replay, theorem-index and release-hash checks, manuscript assembly, and PDF checks. The dedicated workflow is the evidence for the separate four-laboratory imported closure; generic repository success does not prove every written manuscript theorem. Live observations are in [final-live-observations.json](final-live-observations.json).

### Trust boundary

Lean is pinned to 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. All nine locked dependency revisions and recorded tracked-source cleanliness were reconciled. The standard recursive audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

The separately recorded direct-body audit traversed 58,313 reachable declarations from all 1,899 project roots, found the same three axioms, and found no reachable unsafe or partial declarations. Its 142.569-second successful receipt correctly preserves that the main local replay was still running when this supplementary audit finished. The later main completion is separate evidence. The raw scanner is executable review infrastructure, not a separately proved checker; all replay still uses Lean's own kernel and runtime, and cached external dependencies were not wholly rebuilt from source. This audit authenticated recorded evidence and read proof/definition boundaries; it did not itself repeat the long Lean run.

## 2. What the principal theorem actually proves

The endpoint is [`Extensions.ObservationFourLabConverse.exists_fourLab_rational_separation`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/08f9402f9e7ddcdc691978c0353fa164b61276c7/research/four-lab-converse/Extensions/ObservationFourLabConverse.lean#L232):

```lean
(n k : ℕ) (hn : 1 ≤ n) (hk : 3 ≤ k) :
  ∃ H : Code n, RationalFourLabCertificate n k H
```

`Code n` is an actual binary `n × 4n` matrix. With `d = 2^n`, both sources use that same code and the same finite rational labels at `R = d²+1`; only the label assignment of the two cores is reversed. The 18 certificate fields concern these same matrices. Positivity, trace one, spectra, reductions, Haar equalities, signal, protocols, converse and dimensions are not assembled from unrelated existential witnesses.

| Manuscript clause | Checked declaration/field | Precise conclusion and boundary |
|---|---|---|
| Theorem 67: actual density matrices | `highPositive`, `highTrace`, `lowPositive`, `lowTrace` | Positive semidefinite complex matrices of literal trace one. The earlier preparation identity ties them to the coded phase-Bell/flag-data construction. |
| Same spectra and every proper four-party reduction | `sameCharacteristicPolynomial`, `properReductions` | Same characteristic polynomial and actual partial traces for every proper subset of the four laboratories. An explicit global unitary identity is also in the imported closure. |
| Persistent C-only blindness through `k` | `blindThrough`; `ObservationFourLabBlindness.tagged_haar_blindness` | Equality of the complete joint averaged matrices for every `m ≤ k`; the other systems remain open. Haar acts on the whole labelled C laboratory and the same frame is reused across preparations. |
| First signal after four independent unknown frames | `firstSignal`; `ObservationFourLabThreshold.coded_fourLab_threshold` | Actual four-Haar averaged matrices differ at `k+1`. The Hermitian invariant witness is separately constructed. This is nonzero distinguishability, not a fixed-error sample-complexity bound. |
| High-source conversion | `highProtocol`, `highFidelity`; `high_source_operational` | A complete finite local protocol attains unconditional Bell overlap at least `1-d⁻²` for the known source basis. |
| Low baseline | `lowProtocol`, `lowFidelity`; `low_source_operational` | A complete product reset attains exactly `1/d` on the same normalized low source. |
| Low-source converse | `lowConverse`; `low_source_ppt_bound` | Every actual CP/TP/completely-PPT-preserving complex-linear channel on the unequal `BD | A(label,C)` input has full-target Bell overlap at most `(1+(81/128)^n)/d+d⁻²`. |
| Good code | `ObservationCodeExistence.exists_good_fourfold_code` | Full row rank and the displayed code-weight bound are proved internally for every `n≥1`; neither is an input assumption of the final endpoint. |
| Helper D | `helperD` | Exact dimension `d⁸`. |
| Optimized helper C | No certificate field | Open. The rational tags do not establish `O(k³d¹²)`. |

The complete source map already in PR24, [CLAIM_MAP.md](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/08f9402f9e7ddcdc691978c0353fa164b61276c7/research/four-lab-converse/CLAIM_MAP.md), is consistent with these boundaries. The reviewed manuscript blob is `7f574b7bc029a8eaae2742aad2f785c68b42875a`, SHA-256 `ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`, identical at the requested ac6d56b and PR24 editions. The full earlier request manuscript differed, but its five named target statement environments were recorded as unchanged; do not describe the entire earlier manuscript as byte-identical.

## 3. Adversarial checks on the new mathematical bridges

**The PPT bound is an actual matrix/channel statement.** `ObservationLocalOperations.IsPPTChannel` requires complete positivity, complex trace preservation on every matrix, and complete positivity after conjugating the channel by actual input/output partial transpose. The cut reindexing retains the whole C label and allows unequal input-side dimensions. `ObservationPPTBound.bell_overlap_le_majorant` derives the scalar bound from `Q ± Γ(ρ) ≥ 0` using PR21's actual dual-channel Rains test. No desired fidelity or trace-norm inequality is supplied as a premise.

**The source-specific cover is constructed.** In `ObservationCodedCover`, the type-one partial transpose equals a self-adjoint involution times a commuting positive cover. The identities `(I±V)Q(I±V)†/2 = Q±VQ` prove both required positivity inequalities. `coreCover_trace_re` evaluates the cover trace as `Σ_u 2^{-wt(Hᵀu)}`. `ObservationLabeledCover` keeps this construction as labelled blocks and proves the reversed source puts the unfavorable core on label mass at most `1/(R−1)`. These are the actual matrices entering the endpoint.

**Good-code existence is discharged.** `ObservationCodeExistence` averages the nonzero-word weight over all binary matrices, giving `(2^n−1)(3/4)^(4n)`. A finite averaging argument produces a code no worse than this. Since the bound is below one, any nonzero kernel word—which would contribute one—is excluded, yielding full rank. The algebraic estimate gives `(81/128)^n`. The final theorem chooses this code internally.

**The high protocol retains four-party locality.** `ObservationCodedFidelity.labelDecoderKraus_local_form` factors each branch into A's identity, B's announced-outcome phase unitary, C's label/helper measurement bra, and D's measurement bra. `ObservationOperationalDecoder` first measures C, communicates its outcome, then measures D and applies the correction at B. Its exact action agrees with the earlier decoder after the cut reindexing. The formal finite-protocol grammar is bipartite `BD | AC`, but the explicit matrix factorization and communication order certify that this particular achiever does not need a joint quantum operation within either grouped side.

Bell overlap here is squared fidelity with the **full normalized dimension-d Bell state**. Output is unconditional, includes every branch, and is not renormalized after a successful outcome. The bounds need not yield a strict numerical high/low gap at every smallest parameter value; the asymptotic separation remains the stated use.

## 4. Remaining obligations and release wording gates

1. **Optimized real labels are the next theorem-level priority.** The current label cardinality is `∏_{j=2}^k(1+R^j)`, with `R=d²+1`, and helper C includes a factor `d⁸`. A new real-label existence certificate must produce positive probabilities summing to one, small negative mass `≤δ`, signed moments 2 through `k` equal to zero, the next moment nonzero, and `k≤|L|≤Ck³δ⁻²`. Setting `δ=d⁻²` then yields the intended C dimension. The candidate analytic route and constant in `NEXT_TARGET.md` are proposals, not completed proofs.
2. **Exact attainment and optimum formulas remain separate.** The majorant proves the needed upper bound. It does not by itself prove the erasure decoder's exact type-one optimum, the posterior/rank calculation, exact trace-norm equality, or the manuscript's exact weighted optimum identities. Those are stronger than the inequalities in the current rational-family endpoint.
3. **Continuous policies retain a representation boundary.** `LocalIntegralClosure` proves a recursively defined integrable channel class is PPT. Nodewise integrable Choi data and pointwise continuation membership do not prove a joint-history measurable representation of every abstract continuous-outcome policy. The repaired name and handoff explicitly acknowledge this. The universal PPT channel inequality and concrete finite protocols remain valid independently of that missing representation theorem.
4. **Other manuscript laws remain written mathematics.** This packet does not formalize the fixed-base general observation law, two-way Gaussian experiment equivalence, or weak calibrated-readout laws. Neither theorem counts nor repository-wide CI should be used to advertise those claims as Lean-verified. Necessity of all the lower signed moments and the sharp lower label-size bound are also outside this endpoint.

Suggested publication sentence: **“Lean verifies the complete rational-label four-laboratory construction, including exact persistent-frame observation separation, a finite high-fidelity protocol, and a universal PPT low-source converse. The optimized helper-C size and several stronger manuscript claims remain outside the checked endpoint.”**

## 5. Integration and reuse

The review used a clean isolated checkout and did not edit any scientific source, owner branch, remote record, or submission. At the observed main `1d9d7a7a5be0313abf459aecad25ad9d71811167`, a read-only `git merge-tree` comparison with PR24 reported conflicts only in generated `docs/PORTFOLIO.md` and `docs/RESEARCH_RADAR.md`. This is a snapshot, not a guarantee against later concurrent updates.

Preserve the chain's ancestry when integrating PR8 → PR14 → PR19 → PR24, or preserve the same parents in a supervised combined integration. Regenerate both dashboards from the combined task/publication records instead of selecting one branch's stale generated output. Retain all historical receipt directories and source bindings. The successor integration head should receive its normal coordination and dedicated proof checks; changes to proof inputs or dependency aliases require fresh evidence for those changed inputs.

PR24 is independently reproducible from immutable PR20/21 snapshots. All **17** upstream entries match their original source blobs; all current canonical aliases at PR20 head `0390327574efb1f195697fbd25cd99575638d0a0` and PR21 head `3127d504abc02b52dba5cd654d51ef3941842b35` are identical. Therefore no upstream proof work needs to be duplicated or silently replaced to integrate this packet. PR24 actually calls `PPTDistillationFinite.test_of_channel`; it does not depend on importing PR21's full formation theorem or BellTraceNorm contraction. Separate review of those independent claims remains with the assigned foundation reviewer.

There is no substantiated proof defect requiring an emergency patch in this bounded review. The concrete release requirements are accurate scope, preserved evidence, and correct reconciliation of shared generated files. External submission decisions and venue compliance remain the supervisor's responsibility.
