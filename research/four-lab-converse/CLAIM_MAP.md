# Manuscript-to-Lean claim map: rational four-laboratory separation

This document maps the exact declarations at proof-source commit
[`76aeb0c4f84e9919bf46b914b50e2b95efa45afe`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/76aeb0c4f84e9919bf46b914b50e2b95efa45afe),
submitted in [PR24](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/24),
to the manuscript labels `allorders`, `codedphase`, `codefidelity`,
`weightprofile`, `weightedf`, `powercriterion`, `rationalpowers`, and
`labelsize` in [observation.tex][manuscript].

The scoped result is an actual **rational-label family** with the stated
spectral, marginal, observation, and operational separation properties,
and the exact helper-D dimension. The optimized helper-C dimension and
several stronger optimality/representation statements remain outside the
result. This is not a claim that the entire manuscript or every clause of
Theorem `allorders` has been formalized.

This is a source/statement map, not a verification receipt. It makes no
claim that the combined replay has completed. Compilation, recursive
axiom audit, copied-source checks, and fresh replay must be assessed from
the supervisor's separate evidence for the exact source commit.

## 1. Principal endpoint and quantifiers

The [principal declaration][aggregate] is:

```lean
Extensions.ObservationFourLabConverse.exists_fourLab_rational_separation
  (n k : ℕ) (hn : 1 ≤ n) (hk : 3 ≤ k) :
  ∃ H : Extensions.ObservationFourLabConverse.Code n,
    Extensions.ObservationFourLabConverse.RationalFourLabCertificate n k H
```

`Code n` is the actual binary matrix type
`Matrix (Fin n) (Fin (4 * n)) Bit`. The theorem selects the matrix
internally through
`Extensions.ObservationCodeExistence.exists_good_fourfold_code`.
Full row rank and the code-weight estimate are conclusions, not supplied
scientific premises.

For `d = 2^n`, the definitions
`Extensions.ObservationFourLabConverse.highSource` and `lowSource` use
`rationalCorePlus` and `rationalCoreMinus` with the same `H`, the same
finite label type, and the same label probabilities, at `R = d^2 + 1`.
Only the assignment of core types is reversed. Every field of
`RationalFourLabCertificate` concerns these same source matrices.

The generic composition declaration
`Extensions.ObservationFourLabConverse.rational_fourLab_certificate`
allows arbitrary finite row/column index types. Its code-rank, size, and
weight hypotheses are discharged in the final concrete existential
theorem above.

## 2. Physical and mathematical conventions

| Object | Exact convention in the formalization |
|---|---|
| Binary arithmetic | `Extensions.ObservationCodedOperators.Bit = ZMod 2`; `Bits I = I -> Bit`. `codeWord H u` is `H.transpose.mulVec u`. |
| Four physical laboratories | A and B have basis `Bits (Fin n)`. Each raw helper has basis `Helper (Fin (4*n))`, with one flag and one data bit per coordinate. C additionally contains the entire orthogonal label register. |
| Four-party basis | `Extensions.ObservationCodedLabels.LabelCoreIndex I J L = (Bits I x Bits I) x ((L x Helper J) x Helper J)`, in A, B, C, D order. |
| Core type | `codedCore H false` is manuscript type zero; `codedCore H true` is type one. For `labelledCore H p c`, `c l = true` selects type zero because the selected core is `codedCore H (!(c l))`. |
| Actual preparation | `Extensions.ObservationCodedStates.preparedState_eq_codedCore` identifies the uniform phase-Bell/flag-data mixture with the Fourier/Gram core used in every subsequent proof. `Extensions.ObservationCodedPreparation.preparedState_fourier` proves the literal formula `codedomega`. |
| Unknown local frames | In the lower-order experiment a single Haar unitary acts on the whole C laboratory, including its label, and is reused across copies. At the first higher order, four independent local Haar unitaries are each reused across copies. These are persistent frames, not independently redrawn frames per preparation. |
| Known-source conversion | The decoder uses the known source basis. It includes every outcome in the final channel; no conditional success renormalization is used. |
| Bell target | `Extensions.ObservationCodedFidelity.bellOverlap rho = Re(trace (phaseBell 0 * rho))`. `Extensions.ObservationLabeledCover.phaseBell_zero_eq_bell` identifies this with the normalized full Bell projector on `d x d` terminals. It is squared fidelity with that pure target. |
| Converse cut | `Extensions.ObservationLabeledCover.labelCutEquiv` sends `((a,b),((l,c),d))` to `((b,d),(a,(l,c)))`: BD on the first side, A plus the entire labelled C on the second. `labelCut_partialTransposeBD` proves equality with the first-factor `Third.pt`. |

The high decoder's output basis is BA. The exact action theorem
`Extensions.ObservationOperationalDecoder.highMap_labelCut` and the
Bell-swap identity `bellOverlap_swap` justify the overlap equality
`Extensions.ObservationOperationalDecoder.highMap_overlap`. No smaller
output Bell state is substituted for the full target.

## 3. Theorem `allorders`: clause-by-clause map

The field names below belong to
`Extensions.ObservationFourLabConverse.RationalFourLabCertificate`.
They identify the composed result, rather than treating an isolated
supporting lemma as the entire scientific claim.

| Manuscript claim | Exact certificate fields / declarations | Scope at the pinned source |
|---|---|---|
| For every `n >= 1`, `k >= 3`, construct the sources with terminal dimension `d = 2^n` | `exists_fourLab_rational_separation`; fields `terminalBits`, `terminalDimension`, `fullRank`, `codeWeight` | Actual existential code and actual rational-labelled source matrices. No numerical search or code-quality assumption remains in this endpoint. |
| Sources are density matrices | `highPositive`, `highTrace`, `lowPositive`, `lowTrace` | Positive semidefiniteness and literal trace one for the same matrices. |
| Clause 1: identical global spectra | `sameCharacteristicPolynomial`; `Extensions.ObservationCodedLabels.rationalCore_charpoly` | Characteristic-polynomial equality is the stated spectral certificate. The stronger explicit unitary identity `Extensions.ObservationCodedStates.codedLabel_unitary_conjugation` is also in the imported proof closure. That unitary is a global spectral certificate, not the conversion protocol. |
| Clause 1: every proper four-laboratory reduction agrees | `properReductions`; `Extensions.ObservationCodedLabels.labelledCore_all_proper_reductions` | Literal partial traces for every `S : Finset (Fin 4)` with `S != univ`, including reductions retaining C's label and the empty subset. |
| Clause 2: C-only observation agrees through order `k` | `blindThrough`; `Extensions.ObservationFourLabBlindness.tagged_haar_blindness`; `Extensions.ObservationFourLabThreshold.coded_fourLab_threshold` | Equality of the complete averaged joint matrices for every natural `m <= k`; in particular all requested `1 <= m <= k`. Other laboratory indices remain open. No restriction to a selected test family is substituted for matrix equality. |
| Clause 2: distinction at `k+1` survives all four unknown frames | `firstSignal`; `Extensions.ObservationFourLabThreshold.coded_rational_fourTwirl_ne` and `coded_fourLab_threshold` | Inequality of the actual four-Haar averaged matrices. The full-cycle contraction is evaluated, not supplied as a premise. |
| A physical Hermitian invariant witnesses the first signal | `Extensions.ObservationFourLabThreshold.coded_fourLab_hermitian_witness` | Additional imported theorem: a Hermitian observable commuting with every independent collective local frame and having different real expectations. It does not assert a fixed discrimination error from exactly `k+1` copies. |
| Clause 3: high fidelity at least `1 - d^(-2)` | `highProtocol`, `highFidelity`; `Extensions.ObservationFourLabConverse.high_source_operational` | An explicit complete finite adaptive protocol achieves the bound. Its four-local branch factorization and action agree with the original decoder. |
| Clause 3: achievable low baseline `1/d` | `lowProtocol`, `lowFidelity`; `Extensions.ObservationFourLabConverse.low_source_operational` | The explicit reset map attains exactly `1/d` on the actual low source. `Extensions.ObservationResetProtocol.resetMap_apply` proves its entire output is `trace X` times the separate zero-word product projector. |
| Clause 3: low fidelity at most `(1+(81/128)^n)/d + d^(-2)` | `lowConverse`; `Extensions.ObservationFourLabConverse.low_source_ppt_bound` | Uniform bound for every actual CP/TP/completely-PPT-preserving channel across BD versus A(label,C). The explicit finite protocol class is covered by `low_source_finiteLOCC_bound`. See the operational scope below. |
| Clause 4: helper D has dimension `d^8` | `helperD`; `Extensions.ObservationFourLabConverse.helper_dimension`, `helper_dimension_of_card` | Exact cardinality identity for the actual `4*n` helper coordinates. |
| Clause 4: helper C has dimension `O(k^3 d^12)` | No such field or declaration in this packet | Open. The rational label type is finite but does not establish this polynomial upper bound. The real-label construction is the prioritized next target. |

The C-only equality and the four-frame difference apply to the same
constructed pair. The result is an exact observation-order separation;
it is not a claim about a fixed-error sample complexity, efficient
physical preparation, or efficient classical evaluation of the large
matrices.

## 4. `codefidelity`, `weightprofile`, and `weightedf`

The manuscript states the exact type-one optimum

$$
 f_H=\frac1d\sum_u2^{-\operatorname{wt}(H^{\mathsf T}u)}
$$

and the exact labelled optima
`F_+ = 1 - b_*(1-f_H)` and `F_- = f_H + b_*(1-f_H)`.
The formalization distinguishes the following components.

| Component | Exact declarations | What is and is not supplied |
|---|---|---|
| Perfect decoding of type zero | `Extensions.ObservationCodedDecoder.decode_type_zero_core`; `Extensions.ObservationCodedFidelity.bellOverlap_bell` | The complete explicit decoder produces the full Bell state exactly. This is a channel-action theorem; the packet does not introduce a separate abstract LOCC-optimum object. |
| Hamming-weight expression | `Extensions.ObservationCodeExistence.hammingWeight`, `wordWeight_eq_hamming`, `totalWeight` | `wordWeight H u = (1/2)^(hammingWeight (codeWord H u))`; thus `totalWeight H/d` is literally the displayed profile, including the zero word. |
| Actual type-one partial-transpose majorant | `Extensions.ObservationCodedCover.partialTransposeBD_codedCore_one`, `coreCover_add_posSemidef`, `coreCover_sub_posSemidef`, `coreCover_trace_re` | Explicit `Q +/- (W_1)^(Gamma_BD)` positivity and cover trace equal to the weight sum. No hypothesis asserts the desired fidelity bound. These declarations do not assert `Q = abs ((W_1)^(Gamma_BD))` or an exact trace-norm identity. |
| Majorant implies a universal Bell upper bound | `Extensions.ObservationPPTBound.bell_overlap_le_majorant`, `bell_overlap_le_of_majorant_trace` | Actual linear channel and actual matrix inequalities imply the scalar bound. This uses the pinned PR21 channel/test foundation. |
| Full-rank code with the required exponential profile | `Extensions.ObservationCodeExistence.exists_good_fourfold_code` | Actual `n x (4*n)` code with `H.rank = n` and `totalWeight H <= 1 + (81/128)^n`, for every `n >= 1`. The finite average and rank argument are inside the proof. |
| Labelled high lower bound | `Extensions.ObservationCodedFidelity.labelDecode_overlap_lower`, `rationalCorePlus_overlap_dimension_bound` | At least the type-zero label mass, hence `1-d^(-2)` for the selected rational tags. Positivity supplies the contribution of the remaining branches. |
| Labelled low upper bound | `Extensions.ObservationLabeledCover.labelledCore_ppt_bound`, `labelFidelityBound`, `rationalCoreMinus_ppt_bound_dimension` | The exact weighted cover expression is bounded by `f_H+d^(-2)`. The label remains a physical block register at C throughout. |
| Attainment of type-one `f_H` by the erasure decoder | No declaration in this packet | Open. The converse does not formalize the independent-erasure posterior, its column-rank success formula, or a protocol attaining the complete profile. |
| Exact optimal equalities `weightedf` | No declaration in this packet | Open. The proven high lower bound and low upper bound suffice for the submitted separation inequalities but are not the two exact optimized equalities. |

## 5. Operational classes: what the channel quantifier means

`Extensions.ObservationLocalOperations.IsPPTChannel F` means all three:

1. `BellChannelRepresentation.CompletelyPositive F`, defined by positivity
   under every finite ancillary amplification.
2. `trace (F X) = trace X` for every input matrix `X`.
3. Complete positivity of
   `PPTDistillationChannel.transposeConjugate F`, the actual map
   `Gamma_out o F o Gamma_in`.

Inputs may have unequal finite dimensions. This is a larger converse
class than the explicitly constructed finite local protocols; no
equivalence with LOCC is asserted.

| Class or operation | Formal bridge | Interpretation boundary |
|---|---|---|
| Complete product-Kraus channels | `Extensions.ObservationLocalOperations.product_kraus_isPPTChannel` | Total completeness gives CP/TP/PPT. Product-Kraus form alone is not called LOCC. |
| Finite adaptive local protocols | `Extensions.ObservationFiniteLOCC.FiniteLOCC`; `Extensions.ObservationFiniteLOCC.FiniteLOCC.isPPTChannel` | Complete finite local instruments, classical announcements, outcome-dependent finite memories and continuations, and termination. The grammar is bipartite across the displayed grouped cut. |
| Actual high-source protocol | `Extensions.ObservationOperationalDecoder.highMap_finiteLOCC`, `highMap_labelCut`; `Extensions.ObservationCodedFidelity.labelDecoderKraus_local_form` | C measures its label and record; D measures; B corrects its phase using the records. The additional four-local factorization justifies this achievable protocol without treating every grouped operation as four-local. |
| Actual product reset | `Extensions.ObservationResetProtocol.resetMap_finiteLOCC`, `resetMap_apply`, `resetMap_bellOverlap` | Complete all-outcome channel with the literal product output and exact full-Bell overlap. |
| Recursive integral converse class | `Extensions.ObservationMeasuredLOCC.LocalIntegralClosure`; `.isPPTChannel`; `Extensions.ObservationFourLabConverse.low_source_localIntegralClosure_bound` | Nodewise integrable local Choi/effect densities and continued Choi densities, operator-integral completeness, and a natural construction-depth bound. Continuation membership is pointwise. |

`LocalIntegralClosure` is deliberately not named or claimed to be an
exact language of globally measurable adaptive policies. The nodewise
conditions do not enforce joint measurability of subtree choices in
earlier outcome history. The supplied channel converse remains sound,
but no representation theorem identifies every abstract continuous
instrument or globally measurable adaptive policy with this class.
The source also does not model an additional shared entangled resource
or establish an infinite-dimensional ancillary representation theorem.

Accordingly, the formal operational result consists of concrete
achievable finite protocols plus a uniform bound on the larger actual
finite-dimensional PPT-channel class, with the displayed inclusion
theorems. It does not prove existence of a maximizer for an independently
defined unrestricted LOCC set.

## 6. Remaining manuscript claims and completion boundary

The following are not established by this packet:

- The optimized real-label upper bound in `labelsize` and the resulting
  `dim C = O(k^3 d^12)` clause of `allorders`. The prioritized route is
  documented in [NEXT_TARGET.md](NEXT_TARGET.md).
- The matching label-cardinality lower bound in `labelsize`, or the
  necessity direction for the low moments in `powercriterion`.
- The exact type-one erasure attainment and optimized equalities in
  `codefidelity`/`weightedf`.
- A representation theorem for arbitrary abstract continuous instruments
  or jointly measurable adaptive policies.
- The manuscript's later statistical, rate, assistance, perturbation,
  full-rank-state, and numerical-certificate consequences merely by
  importing the present rational-family theorem.

A precise completion description is therefore: **the pinned source
contains an end-to-end existential rational-family theorem joining the
actual coded-state preparation, global spectrum and proper marginals,
exact persistent-frame observation threshold, internally selected
full-rank code, explicit high/reset finite protocols, universal PPT Bell
converse, and exact D dimension.** It does not contain the optimized C
dimension or claim full-manuscript formalization. Verification completion
for this source must be supported by its separately recorded receipt.

## Source anchors

The final aggregation source SHA-256 is
`800404ee83619832919683b122003f70efdec432abf84b0a9d1fcd6c806d24ce`.
The manuscript SHA-256 is
`ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`.

Exact source directories at the pinned commit:

- [New converse, code, channel, protocol, and aggregation modules][new-sources].
- [Inherited actual-state, preparation, observation, and decoder modules][old-sources].
- [Pinned upstream source inventory][upstream].
- [Declaration/axiom audit entry point][audit].

[aggregate]: https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/76aeb0c4f84e9919bf46b914b50e2b95efa45afe/research/four-lab-converse/Extensions/ObservationFourLabConverse.lean
[manuscript]: https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/76aeb0c4f84e9919bf46b914b50e2b95efa45afe/research/observation-thresholds/observation.tex
[new-sources]: https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/76aeb0c4f84e9919bf46b914b50e2b95efa45afe/research/four-lab-converse/Extensions
[old-sources]: https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/76aeb0c4f84e9919bf46b914b50e2b95efa45afe/research/four-lab-formalization/Extensions
[upstream]: https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/76aeb0c4f84e9919bf46b914b50e2b95efa45afe/research/four-lab-converse/UPSTREAM.json
[audit]: https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/76aeb0c4f84e9919bf46b914b50e2b95efa45afe/research/four-lab-converse/Extensions/ObservationConverseAudit.lean
