# Independent physical-necessity and endpoint review

**Reviewer:** `/root/label_lower_algebra`, an AI research agent distinct from the authors of the physical modules reviewed here.

**Reviewed checkpoint:** 2026-12-14, 20:28 UTC. Branch `formalize/2026-12-14-four-lab-label-lower`; public reservation `36c2f11595c1c16cdccaf325591dee343c3a3dd1`. The exact reviewed bytes are pinned below. This report precedes the final source freeze and clean replay; their subsequent commit and execution receipts must supply that additional binding.

**Result:** no substantive mathematical, theorem-statement, basis-convention, or source-closure defect found in the reviewed physical extension. The four-copy and five-copy tests are derived from actual entries of the same quantum sources. Their coefficients, label powers, normalization, and strict contrast are proved rather than supplied as assumptions. The final physical minimization predicates contain actual Haar-averaged matrix conditions, without moment or cardinality premises.

This is an independent source and semantic review, with inspection of the retained development audit evidence. It does **not** certify that the new clean build, fresh kernel replay, or supplemental raw-body audit has finished. No redundant compilation was performed by this reviewer.

## Independence and relationship to the earlier review

I authored `ObservationLabelLowerAlgebra.lean` and `ObservationLabelLowerWitness.lean`. They are imported foundations, not independently reviewed work of mine in this report. Another agent's review covers those modules. I did not author or edit any physical proof source reviewed below, `ObservationChebyshevCutoff.lean`, the endpoint/minimum modules, or the verifier infrastructure.

The earlier `analytic-and-verifier-independent-review.md` remains unchanged at SHA-256 `44506cc8c17e3b9cbc286afd7df0f3b72247242809a4873ae070b52cd86b9ab5`. Its 78-module checkpoint is not retrospectively represented as covering this extension. This separate report covers the physical additions and the resulting 93-module closure.

## 1. Actual sources, registers, and frame convention

I checked the new definitions against the inherited `ObservationCodedOperators`, `ObservationCodedStates`, `ObservationCodedLabels`, `ObservationRealLabelQuantum`, `ObservationFourContraction`, and `ObservationLocalFrames` definitions, and the manuscript's power-criterion argument.

The local helper is a flag/data pair of bits, of dimension four. Both helpers retain their flag and data factors throughout the new calculations. The code acts through the actual binary `codeWord H u`; the core matrix has the inherited normalized entry formula, and the orthogonal label remains part of laboratory C. In `realHighSource`, a true label color selects the type-zero core because the inherited source uses `codedCore H (!(c l))`. Reversing the color selects the complementary core at the same weight. Thus the new `truePower`, `falsePower`, and `signedMoment` identities use the intended signs.

`FourFrameBlindThrough` states equality of the literal matrices `fourTwirl (M := Fin m) (realHighSource H p c)` and `fourTwirl (M := Fin m) (realLowSource H p c)` for every `m <= k`. Each laboratory's unitary frame is held fixed across the copies, and the four laboratory frames are averaged independently. The source pair, weights, color map, code, and laboratory partition are the same throughout the physical endpoint. The statement is not only equality of a selected collection of scalar tests.

The inherited identity `trace_copyObservable_fourTwirl` connects the new explicit permutation contractions to actual observables on these Haar averages. It is the bridge used to extract the two low-moment equations from physical equality.

## 2. Open-cycle and raw-coordinate calculations

`pairTrace` is a literal sum over two C indices, leaving two D indices open. `pairTraceWith` permits different matrices in its two slots. These definitions do not posit a desired scalar value.

The raw coefficients 256 and 64 are correct for the full flag/data matrices. `LocalHelper` has dimension four, so `pairTrace` of the identity is four times the identity on the 16-dimensional D-pair space. Its squared trace is therefore 256. At an active coordinate, two type-zero factors also give 256; the type-one/type-one and mixed combinations give 64. Unequal code bits give zero. In particular, these constants include the flag factors; comparing them directly to a data-only calculation without those factors would be incorrect.

`pairTrace_helperProduct` derives coordinate factorization by explicit finite reindexing. `raw_crossing_trace` then multiplies the actual coordinate values. The code-level calculation uses full row rank precisely to infer injectivity of `codeWord`, so distinct terminal words yield a vanishing product. It does not silently assume distinct codewords.

For `crossingSum H t`, the type-zero self-product has trace

\[
|\mathrm{Bits}(I)|\,256^{|J|},
\]

whereas the other type combinations have the sum over words of products of 256 at zero coordinates and 64 at active coordinates. Every summand is positive and at most the corresponding type-zero value. `Nonempty I` supplies a nonzero terminal word; full row rank makes its codeword nonzero; one coordinate is then strictly smaller. Consequently the actual trace contrast is strictly nonzero. There is no assumed contrast or code-weight estimate in this argument. `Nonempty J` is not silently required: the needed active coordinate is derived from these stated assumptions.

## 3. Literal four-copy and five-copy contractions

Using one-based copy labels, the four-copy test has A, B, and C permutations `(12)(34)` and D permutation `(14)(23)`. The definitions are explicit finite permutations. `crossingFour_eq_pairTrace` reverses the order of the second pair, using `pairTraceWith D' C'`. That reversal is necessary for the displayed D pairing and is present. `fourContraction_crossing_eq` then proves equality with the literal four-party contraction by reindexing all indices.

The five-copy test retains A and B permutations `(12)(34)`, uses C permutation `(125)(34)`, and D permutation `(14)(23)`, fixing copy five at A, B, and D. `cMarginal` traces exactly A, B, and D of the supplied matrix. `insertC` inserts that marginal on the column C index of the second factor in the first two-cycle. `fiveContraction_eq` derives this formula from the five-copy entry product; it does not take a marginal or contraction identity as a premise. The fifth copy is accounted for in full.

For clarity, let

\[
d=|\mathrm{Bits}(I)|,\qquad h=|\mathrm{Helper}(J)|,\qquad
\alpha=(d h^2)^{-1}.
\]

The source calculations give `crossingScalar = alpha^2 * d` and `marginalScalar = alpha * d * h`, the latter equal mathematically to `1/h`. All factors are proved nonzero from the actual finite cardinalities. The C marginal of a labelled source is diagonal, with entries `marginalScalar * p l`. Inserting it into that same source replaces the label weight by `marginalScalar * (p l)^2`, retaining the same core. Hence the first C cycle in the five-copy test carries the cubic label weight, while the other carries the square.

Writing `P_j = truePower p c j`, `Q_j = falsePower p c j`, and `Gamma` for the actual nonzero core contrast, the proved source differences are exactly

\[
\begin{aligned}
\Delta_4&=\text{crossingScalar}^2(P_2^2-Q_2^2)\,\Gamma,\\
\Delta_5&=\text{crossingScalar}^2\text{marginalScalar}
               (P_2P_3-Q_2Q_3)\,\Gamma.
\end{aligned}
\]

The mixed terms cancel by cyclicity of matrix trace. Equality of the actual four-frame averages therefore forces the displayed scalar products to agree. Nonnegative square masses give `P_2 = Q_2`; normalization ensures their common value is strictly positive. Cancelling it gives `P_3 = Q_3`. The final theorem `signedMoment_two_three_of_fourTwirl_eq` has only the stated finite types, nonempty terminal bit set, full rank, positive normalized weights, and actual four-/five-copy Haar equalities as premises.

## 4. Higher moments and the forward physical bridge

`ObservationMomentNecessity` takes the contrapositive of the inherited actual opposing-cycle witness for every order at least four. Its full-rank and `Nonempty I` assumptions remain explicit. Positivity or normalization is not silently used in that higher-moment contrapositive.

`ObservationFourFrameReduction` proves the C-only-to-four-frame implication for arbitrary finite complex matrices. The basis transport keeps every system, placing A, B, and D in the retained register and C in the helper register. Conjugation is transported to the four-frame action with identities at A, B, and D. Continuous linear maps commute with the actual integrals; integrability follows from continuity and compactness. Fubini then averages the remaining independent frames. No density, dimension, or stable-range premise is added by this reduction. Its local `DecidableEq` normalization changes no mathematical assumption.

The inherited C-only sufficiency theorem has a stable-dimension condition. `ObservationMomentSufficiency` actually discharges it in the class under review. If fewer than k positive labels existed, the polynomial

\[
P(X)=\prod_l(1-X/p_l)
\]

would have constant term one, vanish at every label weight, and have degree plus one at most k. The proved polynomial mass identity would then force `1 - 2*falseMass = 0`, contradicting `falseMass <= delta <= 1/4`. Thus `k <= card L` is proved, and the actual C-helper dimension is at least k. It is not a hidden feasibility premise.

This forward argument explicitly uses the small-false-mass class. The new equivalence is **not** a claim that arbitrary moment-cancelling signed weights, with no restriction on their mass split, automatically satisfy this support bound. The necessity bridge itself does not need `delta <= 1/4`; the completed equivalence and optimality package retain it.

## 5. Final theorem scope and genuine minima

`ObservationPhysicalLabelOptimality` accurately assembles the following statements.

- For a fixed finite full-row-rank coded core with `Nonempty I`, positive normalized complementary labels, `falseMass <= delta <= 1/4`, and `k >= 5`, actual persistent four-frame blindness through k is equivalent to vanishing signed moments 2 through k.
- For `0 < delta <= 1/4` and `k >= 5`, actual blindness implies `card L >= k^3/(2048*delta^2)`.
- `PhysicalFeasibleCount` quantifies positive normalized weights and colors on `Fin l`, a false-mass bound, and actual four-frame blindness. `ExactPhysicalFeasibleCount` additionally requires inequality of the actual four-frame averages at k+1. Neither definition assumes moments, a cardinality estimate, or an externally supplied certificate.
- Both physical predicates are proved equivalent to their algebraic predicates. In the exact reverse direction, a putatively zero next moment would extend actual blindness to k+1 by the proved forward theorem and contradict the physical signal. The other direction uses the inherited actual witness. This step is essential; a nonzero moment is not inserted into the physical definition.
- For each such fixed coded core, both physical minima are attained and satisfy

\[
\frac{k^3}{2048\,\delta^2}\le l_{\min}\le
\frac{131072\,k^3}{\delta^2}.
\]

The constructive endpoint `exists_fourLab_exact_threshold_with_matching_bounds` retains `n >= 1` and `k >= 3`. It chooses one H, p, and c internally and supplies their full `OptimizedFourLabCertificate`, actual four-frame blindness through k, actual first signal at k+1, and label/helper lower bounds. The same certificate contains the upper bounds, positive semidefiniteness, trace one, common spectrum, proper-reduction equalities, and the inherited operational conclusions. With `d=2^n`, these same-source bounds have label order `k^3*d^4` and C-helper order `k^3*d^12`. The final instance-normalization proof by `Subsingleton.elim` does not alter the theorem statement.

The physical converse/minimum regime `k >= 5` and the constructive/analytic regime `k >= 3` are correctly distinguished. This is optimality inside the complementary-label coded-source construction. It does not establish optimal quantum dimension over unrestricted states or a representation theorem for every jointly measurable adaptive policy.

## 6. Audit closure and verification-input delta

I independently reconstructed the import graph from source text, without calling or importing `verify.py` for that reconstruction. The new audit reaches **93 project modules: 23 new modules including the audit and 70 inherited modules**. There are **75 direct Mathlib roots**; the only other external direct import is `Lean`. All 15 physical additions are reachable from the audit. The 70 inherited module/path pairs equal the unique `UPSTREAM.json` rows exactly.

For all 70 inherited sources I independently recomputed SHA-256 and the Git blob identifier and compared current bytes directly with `git show` at their recorded source commits. Every comparison passed. The pin set is unchanged from the earlier review. A source scan of the entire 93-module closure found no prohibited placeholder or locally declared axiom.

I reread the final main verifier. It still copies the complete source closure into a fresh output namespace, uses strict Lean compilation, checks the actual environment's imported-module inventory, inspects recursive axioms, requires successful fresh replay, and checks inputs and snapshots again before writing success. Its descriptive scientific scope now accurately distinguishes the analytic, physical, and constructive regimes. `ObservationLabelLowerAudit` imports the physical endpoint and explicitly prints the physical predicates, `FourFrameBlindThrough`, and the final theorem signatures.

`UPSTREAM.json`, the raw scanner, the raw runner, and the workflow remain at the hashes already independently reviewed. In particular, the raw runner still authenticates all proof modules, the main nonmodule inputs, the scanner, the runner itself, and the workflow against the supplied frozen proof-source commit and guards their hashes. The change of main-verifier and audit hashes is recorded below; the earlier review's hash binding is not silently extended.

## 7. Observed checking evidence and outstanding replay boundary

I inspected `build/audit-final-dev-check.json` and the actual `build/ObservationLabelLowerAudit.final-dev.log`. The receipt records exit zero in **7.993 seconds**, with the final audit source hash unchanged before and after. The independently recomputed log hash is `dc5e7cfb7b9bd2870f2165b3ceb33f4877029c6a0a97bd43eaec0318d8d7357b`.

The log contains **92 imported project-module rows**, correctly excluding the currently executing audit module, **2,623 inspected declarations**, and **1,124 public theorem rows**. The union of reported recursive axioms is exactly `propext`, `Classical.choice`, and `Quot.sound`. I inspected the physical endpoint statements in the actual log and the explicit signature showing that the two low-moment equality premises are genuinely `Fin 4` and `Fin 5` Haar averages.

I also inspected the retained FourFrameReduction and Five development receipts and logs: exit zero, unchanged source hashes, and standard axioms only. These observations corroborate the authors' development checks. They use inherited development artifacts and are explicitly not a clean combined replay. A final source-bound main verification receipt and supplemental raw-body receipt remain necessary before claiming successful verification of the full new closure.

The existing trust boundary is unchanged: pinned compiled dependencies are reused rather than rebuilt or authenticated from their sources; fresh replay uses the Lean kernel in a separate process rather than an independently implemented verifier; unsafe/partial implementation constants are outside the safe-proof replay claim. This report is an independent AI source review, not human peer review.

## 8. Exact inspected source hashes

Paths in the first table are relative to `research/four-lab-label-lower/`.

| Source | SHA-256 |
| --- | --- |
| `Extensions/ObservationCrossingMomentOperators.lean` | `584338ce5233d0a9083757740a0ef9b8592a46ad658ed9049764371d292e8ba0` |
| `Extensions/ObservationCrossingMomentProducts.lean` | `5059b1964411b4085f1a8a63810fd42d01df44d03af92790a451323c45f0f395` |
| `Extensions/ObservationCrossingMomentTrace.lean` | `ba2303f800cc3aefe151b0d8a7c4c96468614a6328d8a8e8cdd74779824e50c1` |
| `Extensions/ObservationCrossingMomentBlocks.lean` | `349752520bdae440c773749db8b04ac76499167a4939f59e3c40d6745ac5d23c` |
| `Extensions/ObservationCrossingMomentStates.lean` | `bbc54986ac1a3e72073aec096b89d374a4b08ac794b76c1a3c4cf80e7de29f86` |
| `Extensions/ObservationCrossingMomentAlgebra.lean` | `ce577354062337abb9557b22aa5079de08e150453d2be5249fc74066ee7f33d3` |
| `Extensions/ObservationCrossingMomentMarginal.lean` | `447884a5fc789054bd1102c9a6dcda3c92e6240edb0dcf956ee1f82a112e764d` |
| `Extensions/ObservationCrossingMomentFive.lean` | `e361f7c3f88b56326edc8a4c2d12cabda3c042ac9d4fd55da617296f01977b73` |
| `Extensions/ObservationCrossingMomentCoefficient.lean` | `bdec1f0889749becf115ae5b23defe56dfd0d556aacf57e6b2a3a8a13b72b741` |
| `Extensions/ObservationCrossingMomentTests.lean` | `263474c0d64caeedbe5858fc7fe9b07a673243a6ea4600ecff018c8222ee5f2e` |
| `Extensions/ObservationCrossingMomentNecessity.lean` | `19aa46eb0cf4c7d81f10d54da587c013531290a763d5515c96ef28391372701a` |
| `Extensions/ObservationMomentNecessity.lean` | `4cc710cc2214b9592b475ceb9d1fb27e8d59d7a7c2ae9f73b41992756a813844` |
| `Extensions/ObservationFourFrameReduction.lean` | `d575432a830e685deaceb2cae6d0222f7f8c84d1e8a6c6ff2c3524ce92a1a3de` |
| `Extensions/ObservationMomentSufficiency.lean` | `7d6ab4c433cbeb81da7e57dcc4684ed9cd6f9cda9f6aa4264b47fb03b0aba58f` |
| `Extensions/ObservationPhysicalLabelOptimality.lean` | `28e2c771f70bf15eea38ece53d5a5725106c747c8fa7dd11ba2e2da8e3ea683a` |
| `Extensions/ObservationLabelLowerAudit.lean` | `90d0bcf81a38fe0d8e46fd00ed59cdaabb08ca32402edd146065bfb12c5e5cb9` |
| `verify.py` | `03226836c5a68fa3ff0ce6e8deb53541eb17975273313849856855b5326dfbdf` |
| `UPSTREAM.json` | `a39bcb33bf10dac146f830e5c9f61e79025f0003b5e3325956d5ea99c8606be7` |
| `verification-extra/RawAxiomAudit.lean` | `24dacda535b6d5e4ec2e4dd3f59e482adb580730d18b8f9589997fc953ca25d1` |
| `verification-extra/run_raw_audit.py` | `a45a3a1bc46172d86071b89651fd36edd5185f86625b573dac4cceed81d1d3b2` |

Repository-root `.github/workflows/four-lab-label-lower.yml` remains at SHA-256 `1838d891483c3dd42c6732e9f1efbc01b7195884dc0d37f0dc05b4ad97f6c445`.

Any later change to these proof or verification inputs requires its own inspected delta. Clean replay results should be recorded separately and tied to the same frozen source bytes.
