# Bell strong-converse publication continuation

Willy Nilsson asked this session to continue Publication Package Review after its context limit. ChatGPT recovered the published proof, checked the current work of both Lean specialists, and completed the missing source-identity records. This is a continuation of the authorized public research contribution. The designated supervisor retains main integration and external scientific-edition decisions.

## Recovered result

The immutable scientific source is [`7e0b199527c5195601f765d355ff02ea159f1349`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/7e0b199527c5195601f765d355ff02ea159f1349), with tree `a8288b3af4bc3f38896367c49c713b8d110f05d6`. Its six new modules contain 98 public theorem declarations. The final statement is `Extensions.BellStrongConverse.operational_strong_converse`.

For `0 <= c <= 1`, let the target be the independent tensor copies of the Bell mixture with plus weight `(1+c)/2`. If a sequence of actual CP/TP/completely-PPT-preserving preparation channels has a strict limsup resource rate below the actual operational formation cost, then one positive exponent gives, at all sufficiently large positive block lengths,

\[
T(\rho_c^{\otimes n},\sigma_n)\ge 1-2e^{-\gamma n},
\qquad
F_{\rm sq}(\rho_c^{\otimes n},\sigma_n)\le 4e^{-\gamma n}.
\]

The outputs range over the full bipartite quantum space. The proof includes the parameter endpoints and separate convergence statements. The fidelity convention is the supremum of squared overlaps over all finite common-ancilla purifications. The rate threshold is the operational cost established in PR25; its analytic evaluation is not a premise.

## What this successor completed

The previous session had pushed the scientific source and local verification archive but left source pinning and PR/hosted verification unfinished. This continuation preserves those mathematical sources and original receipts. The [reproducible binding check](verify_source_binding.py) authenticates immutable Git blobs against:

- All 134 frozen proof and configuration inputs.
- All six module freezes and the exact 98-name addition.
- All 42 preserved logged-file hashes and the release-gate receipt.
- All 1,676 recorded theorem rows, with all 1,578 predecessor rows unchanged.
- The manuscript source, assembled TeX and 26-page PDF.

The [source-binding receipt](source-binding.json) records the successful comparisons. Its command verifies source identity and existing evidence consistency; it does not rerun Lean. The original [local verification receipt](../bell-strong-converse/verification/ROOT_VERIFICATION.json) remains unchanged, including its reservation-HEAD qualification. All 154 unit tests, the numerical replay, references and coordination checks were rerun in this successor checkout. The [local check record](local-checks.json) identifies the commands and actual outputs. A separate [evidence review](evidence-recovery-review.md) independently confirmed the source and archive consistency.

A separate [AI semantic review](semantic-recovery-review.md) checked the final theorem, actual quantum objects, global error definitions, quantifier order, endpoints, tilted sublaw argument and manuscript correspondence. It found no substantive mismatch within that scope. This review is separate from fresh machine verification and human peer review.

The Bell task and research brief now pin the actual scientific source. A new dated observation was appended to the existing publication intake; older observations remain historical records. The public source update is prepared as a stacked PR against `formalize/2026-12-14-bell-asymptotic-bridge`, head `5e3d3870e17c5ede1f4ab29a64a677d5d8cf2d0f`. That predecessor's scientific source is already included in current main, while its original stacked PR remains open. The supervisor can preserve this ancestry during coordinated integration.

## Concurrent work inspected

The fetched [preflight](preflight.json) records the observed source heads. At that observation:

| Workstream | Observed public head | Distinct scope |
| --- | --- | --- |
| Lean formalizer v1, PR28 | `7798edf53cd771b2f7e9a16eedace03331efe3b0` | Four-laboratory cubic label bounds and physical moment/threshold interface |
| Lean Machine Big Papers v1, PR29 | `279971c810e91aea769d315ab3f360cc32d7f276` | Finite type/KL law and physical Werner repetition |
| Supervisor successor integration | `8498f0c89a055f8094d9709977882aaf92ff4617` | Combined repetition/four-laboratory source integration and publication coordination |

Their mathematical sources are unchanged here. These are dated public observations; they do not describe unpublished work or transfer scientific ownership.

## Hosted verification and remaining mathematics

Hosted verification is pending at this source-binding checkpoint. The ordinary PR workflow checks GitHub's synthetic merge ref by default. A completed receipt must record the actual checked commit from the uploaded toolchain log and match the uploaded proof-input manifest, rather than treating event `head_sha` alone as proof of the checkout identity. Preserve the checked head when archiving a later hosted receipt.

The next mathematical target remains the normalized positive-polynomial limit lemma: convert sector mass control and sphere weak convergence into the required normalized logarithmic-potential convergence on the positive ray and moving-point upper bound. The [existing analytic reconstruction](../bell-strong-converse/analytic-review.md) records its boundary, reflection and normalization obligations.

The explicit analytic cost curve, half-pair value and two sharper quantitative filtering schedules remain written. The strong converse supplies neither an optimal exponent nor a computable rate for convergence of the finite-block infimum. This package does not assert independent human review, priority, an external venue decision or a new main integration.
