# PR26: bounded independent source and evidence review

Reviewed on 14 December 2026. This is a separate assessment of the successor packet, not a claim that it is included in the earlier frozen release. No build, source edit, remote mutation or submission was performed.

## Decision

**Approve integration of the exact reviewed source, subject to the normal combined-source and exact-head hosted gates.** The selected construction steps, compiled theorem signatures and source-bound verification receipts reveal no blocking hidden premise or scope defect. This is a bounded mathematical and evidence review, not a complete independent proof audit, human expert review or novelty certification.

| Item | Exact identity |
| --- | --- |
| Pull request | [PR26](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/26) |
| Reviewed evidence head | `e0c9fee2894bab389770d179f208c4fb07064a35` |
| Scientific source | `e215e5e7b592105079254634c57e9bf46d420b02` |
| Scientific tree | `3c2e17985727a9b439cad62596484ad2f5a73d3e` |
| Rational predecessor | `08f9402f9e7ddcdc691978c0353fa164b61276c7` (PR24) |

## Exact mathematical advance

The compiler-produced type of `ObservationFourLabPolynomial.exists_fourLab_polynomial_separation` is universally quantified over natural numbers n and k with **n ≥ 1 and k ≥ 3**. It then existentially chooses a finite label count, a code H, positive real weights p and Boolean labels c, satisfying `OptimizedFourLabCertificate n k H p c`. It does not assume that a good code, suitable moments, an ODE solution or an operational converse exists. The final proof supplies those objects internally.

With d = 2^n, the same chosen objects give two actual positive trace-one matrix states. Their global spectra and every proper-subset reduction agree. Their C-only Haar-twirled m-copy observations agree for m ≤ k; their four-frame Haar observations differ at k+1, with an actual Hermitian invariant witness. The full orthogonal C label remains in the AC side of the BD|AC cut. The helper dimensions satisfy D = d^8 and **C ≤ 131072 k^3 d^12**.

The selected high-state conversion has Bell overlap at least 1−d^−2. The low state admits a reset protocol with overlap 1/d, while every actual completely positive, trace-preserving, completely PPT-preserving complex-linear channel across the cut has overlap at most

`(1 + (81/128)^n)/d + 1/d^2`.

The generic finite-LOCC grammar is bipartite across BD|AC. The selected high decoder nevertheless factors into a C-register measurement, a D-register measurement and a conditional B phase correction, with classical communication; it does not require an unannounced joint quantum BD or AC operation. The low converse deliberately covers the larger PPT-cut class. Global unitary equivalence of the two states is a spectral statement, not a claim that the relevant parties can perform that global unitary locally.

The displayed bounds hold for n ≥ 1. They establish a strict high-versus-low gap for **n ≥ 2**: d ≥ 4 implies high ≥ 15/16 and low ≤ 9/16. At n = 1 the displayed low upper bound is 273/256 and does not establish a strict gap. This elementary range comparison was reviewed mathematically; no new formal declaration was added.

## Construction chain checked

The real-label contract requires strictly positive normalized weights, false-label mass at most δ, exact signed-moment cancellation for orders 2 through k, a nonzero (k+1)-st moment, at least k labels, and at most `131072 k^3/δ^2` labels. First-moment cancellation is deliberately absent.

The proof constructs literal integer multiplicities using ceilings and solves a finite-dimensional node flow. The bounded Picard argument derives existence from smoothness, compact-ball bounds and a time budget. Finite product estimates discharge the interpolation-coefficient bound. Lagrange interpolation makes the required moment derivatives exactly zero. The next residual has a strictly signed derivative and therefore a nonzero endpoint. Positive normalization preserves the exact cancellations and nonzero next moment. This is an exact real construction, not a numerical or approximate moment certificate.

The final quantum proof sets δ = d^−2, derives δ ≤ 1/4 from n ≥ 1, obtains the labels and obtains a good fourfold code internally. Positivity and trace are derived from the concrete labelled matrices. Stable Haar dimension assumptions follow from m ≤ k ≤ number of labels. The actual PPT bound calls the inherited channel-to-test and majorant argument with the channel's CP, trace preservation and partial-transpose CP hypotheses. The code-weight estimate and label count then give the displayed operational and dimension bounds.

Full reads covered `ObservationFourLabPolynomial`, `ObservationRealLabelQuantum`, `ObservationRealLabelConditions`, `ObservationRealLabelExistence`, `ObservationRealLabelAssembly`, `ObservationLabelCounts` and the inherited operational decoder. Selected central sections of the flow, ODE, exact-moment and interpolation files were checked. The all-orders, label-size and moving-label manuscript statements were compared. Every intermediate inequality was not independently reconstructed.

## What this closes, and what it does not

This extends the rational predecessor to an internally constructed real-label family with the polynomial helper-C upper bound. All 56 inherited Lean inputs in the successor manifest have identical Git blobs at PR24 and the reviewed successor.

The manuscript's full label-size statement includes a matching lower bound and a restricted-model optimality qualification. This packet establishes the **upper construction**; it does not close the matching lower bound or unrestricted optimality. A nonzero (k+1)-copy signal does not imply a fixed-error sample bound. No result here certifies the manuscript's general observation laws, a representation theorem for arbitrary adaptive policies, or the whole 184-page manuscript. The converter's knowledge of the source is distinct from the observer's unknown reference frame.

## Evidence independently reconciled

The downloaded hosted artifact is artifact **16799672077**, from [run 49368162224](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49368162224), job **151933430424**. Its ZIP is 153541 bytes with SHA256 `52f2371bccf8b5baad96155d76017f6be0dc7820d6ea8bf37d447795fe6b27ed`, matching live GitHub artifact metadata.

All **79** proof/support input bindings match immutable Git blobs at both scientific and evidence heads. All **79** downloaded artifact files match the committed hosted copies. The local and hosted 75-input main manifests, nine dependency records and compiler-produced 997-theorem JSON agree. Every hosted stage-log digest checked against the downloaded file. The recorded hosted execution has 71 strict stages, successful fresh replay (620.477 seconds), and a successful raw-body audit (126.922 seconds).

The raw audit reaches 61264 declarations from 2297 distinct roots and reports only `propext`, `Classical.choice` and `Quot.sound`, with zero unsafe or partial reachable declarations. Module metadata separately lists 2299 roots because two generated equation names repeat; these are different counting conventions, not an unexplained mismatch. The main and raw receipts agree locally and on the hosted run.

At the bounded live status observation, evidence-head dedicated/general/coordination runs **49375078120 / 49375078125 / 49375078171** all succeeded; dedicated job **151958056010** includes rebuild, fresh replay, raw-body audit and artifact preservation. Scientific-source dedicated/general/coordination runs **49368162224 / 49368162014 / 49368162115** also succeeded.

These are the same Lean kernel, with pinned external compiled dependencies reused. They are not a second-kernel check or a rebuild authenticating every external dependency from source. This review reconciled existing results; it did not run a new replay.

## Integration and future independent statement

Keep the packet's explicit source pins and isolated paths. In particular, preserve `research/four-lab-converse/vendor/Extensions/RepetitionPolar.lean`; do not silently redirect it to the successor repetition layout. The six root repetition foundations require the already documented canonical-path reconciliation independently of PR26. Regenerate shared dashboards after merging, preserve task histories, and bind any new combined evidence to the actual combined source. The reviewed receipt does not automatically certify a later merge.

Palomar preparation is a separate task. The [official submission guide](https://palomar-registry.org/how-to-submit), [binding policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) and [intake requirements](https://submit.palomar-registry.org/llms.txt) require a compact independent Challenge with permitted imports, a matching pinned Solution and comparator/metadata, and a successful pinned full reusable workflow. The current packet uses Lean 4.33.1; all 15 packet Lean files lack a `module` header. No conventional repository-root license filename was found in this bounded inspection; license provenance must be resolved rather than inferred. No repository-wide Palomar preflight was performed.

A compact independent label-existence Challenge could state the positive normalized weights, moment conditions and explicit cardinality bound directly. It would certify that label construction only. A full four-lab Challenge must define ordinary positive normalized states, the intended reductions and twirls, the relevant local protocol and universal PPT channel class without importing the project's certificate definition. It must retain n ≥ 1/k ≥ 3, the n ≥ 2 strict-gap qualification, all dimensions and finite nonemptiness assumptions. The current packet is suitable source material, not a ready Palomar submission.

## Review files

- `source-and-artifact-review.json`: complete source and downloaded-artifact hash reconciliation.
- `predecessor-preservation.json`: 56 inherited-source comparisons.
- `selected-compiled-statements.json`: selected actual compiled endpoint types and axiom sets.
- `check_receipts_readonly.py`: reproducible read-only evidence comparison.
- `pr26-hosted-proof.zip`: the independently downloaded hosted artifact.
- `review.json`: machine-readable decision and scope.

A subsequent read-only canonical-root interaction check found that the proposed PR20/PR26 integration preserves all four-lab source selections and seals without changing their verifiers. See `CANONICALIZATION.md` and `canonicalization-source-resolution.json`.
