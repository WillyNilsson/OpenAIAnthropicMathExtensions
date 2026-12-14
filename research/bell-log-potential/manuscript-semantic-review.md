# Manuscript correspondence review: logarithmic-potential limit

**Date:** 14 December 2026. **Reviewer:** ChatGPT under Willy Nilsson's direction. This is an AI semantic review, not independent human expert review. The reviewer authored `LogPotentialKernel.lean`; the present task checks the manuscript's correspondence with all five modules and does not constitute an independent review of the reviewer's own Kernel proofs.

**Verdict:** No substantive mathematical or formal-scope defect found in the new lemma. Three recommended scope clarifications were applied by the integration owner and inspected. The displayed hypotheses imply the actual exported theorem hypotheses; singular numerators retain their extended-real meaning. The remaining Bell application is expressly identified as written work. No proof source was changed and no Lean or Lake process was started for this review.

## Exact reviewed sources

| Source | SHA-256 |
| --- | --- |
| `notes/bell-formation.tex` | `8f58ec515bbb9c2b7b0518f58281b60613917df101d902ee4cf8f70765a7f8e2` |
| `Extensions/LogPotentialKernel.lean` | `cd1b0969bb2fa7070265aa9da0bda0e095a4e2d4a3082fc6928650c6dd56d029` |
| `Extensions/LogPotentialTail.lean` | `a6fcdaa35c455b51df397de8b6b77c409d006a7dc48fcfbd7083db7365489f4e` |
| `Extensions/LogPotentialWeak.lean` | `e3eafa85f6a528bedc17845c4f0cf8a0e98b324017baf3b0f0f5b9fa67c7847b` |
| `Extensions/LogPotentialEnvelope.lean` | `91a821cebab76c2134b62dff2261e6368534773be14a279ce231215d0ddbe383` |
| `Extensions/LogPotentialIntegral.lean` | `3a326f1b0e6483179e25f24e83f7affc23a5fe106ab888f6a64ade5e02f3ff49` |

The initial manuscript examined was `d0f7be9a4293700ea45c0b5e4cfac064b7a2984dbf9182f6ba74188c4e79fe06`. The final hash above incorporates the three accepted wording changes recorded below; the five proof-source hashes stayed unchanged. Scope: `lem:log-potential-limit`, its proof and following formalization paragraph, the adjacent polynomial-application interface, the new abstract wording, and the final formal-scope paragraphs.

## Statement-to-source correspondence

All declaration names below have their module-matching prefix `Extensions.LogPotentialKernel`, `Extensions.LogPotentialTail`, `Extensions.LogPotentialWeak`, `Extensions.LogPotentialEnvelope`, or `Extensions.LogPotentialIntegral`.

| Manuscript assertion | Actual exported source |
| --- | --- |
| Actual real cutoff integral; extended-real infimum over natural cutoffs | Kernel: `truncated`, `potential` |
| Same ball constants pass to the weak limit | Tail: `SmallBall.of_tendsto` |
| Exact error `(C/alpha) exp(-alpha M)` and finite anchor | Tail: `SmallBall.truncated_sub_toReal`, `SmallBall.potential_eq_coe_toReal` |
| Ordinary logarithm is integrable and its integral equals the anchor potential | Integral: `SmallBall.integrable_log_dist`, `SmallBall.potential_eq_integral_log_dist` |
| Finite anchor values converge | Weak: `tendsto_potential_anchor`, `tendsto_potential_anchor_toReal` |
| Normalized moving-point upper bound, including negative infinity | Weak: `limsup_normalizedPotential_le`, `tendsto_normalizedPotential_bot` |
| Compact upper envelope | Envelope: `limsup_sup_normalizedPotential_le` |
| Uniform finite normalized convergence | Envelope: `tendstoUniformlyOn_normalizedPotential_toReal` |

## Hypotheses and boundary cases

The manuscript works on a compact metric space with its Borel sigma-algebra and actual probability measures. This matches the ambient Lean instances. Its ball condition is on open metric balls, with `C >= 0`, `alpha > 0`, and `t0 > 0`; all three signs are present. Portmanteau uses the correct open-set inequality. Requiring the condition for every sequence index is stronger than the eventual condition exported in Lean.

The cutoff parameter `M` may be any real number satisfying `exp(-M) < t0`; the infimum defining the potential still runs over natural numbers. The Tail proof handles both natural cutoffs above and below `M`, so there is no missing cofinality or nonnegative-level hypothesis. The constant is exactly `C/alpha`, with natural logarithms and probability normalization. `C = 0` is allowed; `alpha = 0` is correctly excluded.

Finiteness precedes use of real values. Local mass decay proves that the anchor has zero mass, then proves actual logarithmic integrability and the ordinary integral identity. The totalized Lean value `Real.log 0 = 0` is therefore used only on a proved null set in that identity. By contrast, no ball condition is imposed on a numerator in the upper-bound theorem. That numerator is the `EReal` infimum and may equal negative infinity; it is not replaced by its totalized `toReal`. The displayed normalized subtraction is well defined because the anchor is finite. At a negative-infinite limiting numerator the Lean result even gives convergence to negative infinity.

The diameter bound supplies the displayed range `[-infinity, 0]`, nonpositivity of natural-cutoff kernels, and the exported ordinary-integral proof. The principal cutoff continuity/convergence, tail, moving-point, compact-envelope and uniform-convergence statements do not require it. Auxiliary assertions such as `logKernel_nonpos` and `logKernel_zero` do require it. The manuscript's central lemma retains the bound, so it never claims the ordinary integral identity under weaker formal hypotheses.

The compact-envelope endpoint is for **sequences**. It needs compactness of `K` and local mass control only at the fixed anchor; it does not need control at the points of `K`, finiteness of the limiting envelope, existence of a maximizing point, or a nonempty `K`. The abstract compactness proof explicitly obtains moving-point control along arbitrary diverging subsequences, which follows from the actual weak-convergence theorem. The manuscript's subsequence proof is sound at negative infinity as well as at finite values.

The last uniform assertion concerns an arbitrary set `K`; compactness of `K` is not an additional requirement because the ambient space is compact. It does require the **same constants simultaneously at every point of `K union {a}`**. In the generalized filtered endpoint, the order is `eventually i, for every x in K union {a}, SmallBall ...`, not `for every x, eventually i, SmallBall ...`. The manuscript's all-index uniform assumption supplies exactly this. Both numerator and anchor are then finite on the controlled family and limit. The proof uses genuine uniform convergence of each finite cutoff and the quantitative tail estimates, not an assumed uniform-potential conclusion.

## Scope wording and accepted corrections

The integration owner applied these three suggested clarifications, and their resulting text was inspected:

1. In the final module summary, **“normalized weak convergence”** became **“normalized moving-point upper bounds.”** This avoids suggesting equality at every uncontrolled moving numerator.
2. The generalized-filter sentence now distinguishes arbitrary nontrivial filters for anchor and moving-point statements from the sequence compact-envelope endpoint. It explicitly says that uniform convergence requires one eventual mass bound holding simultaneously on `K union {a}`.
3. The paragraph immediately after the proof now qualifies the diameter-independent cutoff results precisely:

> Continuity and convergence of the cutoff integrals, together with the tail, moving-point and uniform-convergence results, do not require $d\le1$. That assumption supplies the displayed nonpositive range and is used in the ordinary-integral identification.

The third change clarifies which cutoff results are meant and records the use of the diameter assumption for the nonpositive range. All three changes are accepted at the final manuscript hash above; no further correction is requested by this review.

## Remaining application and verification boundary

The new abstract and scope paragraphs claim the general measure-theoretic interface. The paragraph after the lemma explicitly leaves chordal-coordinate identities, actual polynomial factorization and the sector estimate as written application interfaces. The final scope paragraph likewise leaves the empirical-polynomial instantiation separate and does not upgrade the remaining potential-theoretic evaluation or the half-pair value. No new claim asserts a formal Obrechkoff theorem, Bergweiler--Eremenko construction, obstacle/Riesz analysis, or end-to-end analytic Bell cost curve. The two sharper filtering schedules also remain identified as written work.

This review checks source semantics and manuscript correspondence. It does not certify hosted CI, exact-source receipts, generated PDF bytes, imported-environment replay, or a new independent rebuild. Those remain the integration owner's separate evidence gates. No external mathematical assertion was newly needed or cited in this bounded review.
