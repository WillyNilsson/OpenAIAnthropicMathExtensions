# Scoped manuscript claim and PDF review

**No blocker was identified within this review’s stated scope.** The changed repetition and Bell manuscripts retain the accepted PR28/29/31/32 claim limits. The selected final PDF pages are readable and their theorem labels agree with the source. This is an AI review of claim alignment and selected page layout; it is not new formal verification, an independent human review, or a novelty certification.

## Final artifacts and page coverage

| Artifact | Final pages | Visually inspected pages | SHA-256 |
| --- | ---: | --- | --- |
| `papers/repetition.pdf` | 46 | 1, 4, 17, 19, 25–27, 31, 38, 41–42, 44–46 | `cb10bdabc2d9594f4fa0d6af46d168fec543009ce6e82bfc51a875b0e2cdd69d` |
| `papers/bell-formation.pdf` | 26 | 1–2, 12–14, 16–18, 22–26 | `5ed80059120dcc555984a1ce7ee31621edd4dd4a008ab88c9e359df914745e13` |
| Carried `research/observation-thresholds/observation.pdf` | 184 | 145–148 only | `bf228b013d69e13b65a8ae07b9d2a3773ccad763b15ffe1bf3b882988b73b8a1` |

The other 14 central PDF files are byte-identical to the reviewed baseline. A bounded visual check covered 26 of their evidence/final pages; the JSON receipt gives the exact page and file identities. Their mathematics was not newly reviewed. All 16 final central PDF identities are recorded in the receipt. The final published copies of repetition and Bell equal the inspected build PDFs byte for byte.

[Representative contact sheet](review-contact-sheet.png) contains repetition pages 25–26 and Bell pages 13 and 17. It is made from the exact final page renders. The full page lists above remain the review scope.

## Claim boundaries retained

**Repetition.** The constructive supported finite-KL result uses positive effects real in a common product basis and allows sub-POVMs. Positive target mass requires a nonzero effect. The additive constant depends on the fixed data; exact histogram bounds require sufficiently large integral histograms and are not an exact asymptotic equivalent. The physical two-copy minimum is attained. Werner results cover every real tilt, attained even-copy optima and full-sequence root/log limits, including odd lengths, without claiming every finite odd optimum. The formal sharpness witness remains the support-one-half / complete-success endpoint. Memory/CEMI, quantum-entropy interpretation, unsupported-target extended-real rates, arbitrary irrational-threshold tails and second-order testing remain outside the new formal scope. Theorem 5.1 is described through its constructive formalized conclusion, with those exclusions explicit.

**Bell strong converse.** Theorem 6.3 / equation (32) uses actual CP/TP/completely PPT-preserving channels, global trace distance with the factor one-half, rank at least one, and squared fidelity defined through actual finite purifications. The finite form requires a fixed rate strictly below actual operational cost; the sequence form has a strict literal limsup gap and gives eventual bounds. The endpoints and off-support output mass remain explicit. The threshold does not assume the analytic curve, and the analytic evaluation, half-pair point and sharper schedules remain written. No optimal exponent or effective finite-block schedule is claimed.

**Four laboratories.** The inspected pages preserve known-source conversion versus persistent-frame observation, exact unlabelled and labelled fidelity formulas, and first nonzero copy order versus fixed-error sampling. The label construction uses `k ≥ 3`; physical necessity and the matching restricted lower bound use `k ≥ 5`, positive normalized labels, a nontrivial full-rank code and bounded false mass. The `Θ(k³/δ²)` result is explicitly restricted to the complementary-label construction. The formal erasure correspondence remains a scalar-value identity. PR28/PR32 remain separate scoped packets and do not count as full formalization of a central paper.

## Resolved findings

1. The Bell submission summary incorrectly left the new operational strong converse among written obligations. The owner corrected that narrative field and retained the analytic exclusions.
2. Repetition’s verification account still called the canonical hosted gate pending. It now reports the actual authenticated source/run and preserves failed local attempts separately, along with same-kernel and reused-dependency qualifications.
3. The existing PDF gate found a 15.52-point overflow in the repetition module-name paragraph. Discretionary breaks resolved it; final page 26 was visually checked and the owner’s inspection gate passed.
4. Publication validation found three missing Bell bibliography sidecar entries. The owner restored the exact accepted PR31 sidecar; a final key-set comparison finds no missing or extra bibliography keys. The PDF reference text did not change.

The final source checks find no duplicate labels or unresolved local references: repetition has 86 labels and 120 references; Bell has 57 labels and 73 references. The integration owner reported successful PDF inspection and publication checks for all 16 releases. This reviewer did not rerun Lean, the manuscript build, source authentication, or release commands. New PR43 research packages are outside this scientific review and are preserved administratively.
