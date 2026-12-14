# Independent hosted Bell evidence review

**Date:** 14 December 2026. **Reviewer:** a separate ChatGPT review agent. **Scope:** read-only source, artifact and metadata authentication; no Lean rebuild and no repository source edits. This is an internal AI evidence review, not human peer review.

## Finding

No observed artifact-identity mismatch, consequential missing proof evidence, or unsupported hosted-success claim was found. The completed PR31 evidence supports the scope stated in the hosted README and successor handoff. The checked source head remains distinct from the later evidence branch and the unformalized analytic note.

The audit independently compared immutable Git blobs, downloaded ZIP members, preserved files and live GitHub API responses. It did not merely accept the generated receipt or rerun its generator.

## Source and hosted identity

| Identity | Independently verified value |
| --- | --- |
| Scientific source | `7e0b199527c5195601f765d355ff02ea159f1349` |
| PR31 head | `2ccf5198eadbabfc7d170d11504700508098895c` |
| Actual checked merge, from the artifact toolchain log | `cd56aa7810c290d2b4bbb7b982cd096830709b91` |
| Tree shared by checked merge and publication head | `3ee881d3c31578656c84c96796d9ab7ebfe86104` |
| Merge parents, in order | `5e3d3870e17c5ede1f4ab29a64a677d5d8cf2d0f`, `2ccf5198eadbabfc7d170d11504700508098895c` |
| Lean artifact | `16816736379`; 4,275,911 bytes |
| ZIP SHA-256 | `b269d15f77b3b3ba7a0e1bf4f806df8a80090c8f46df0266fd9db43c7d446396` |

Live API reads reconfirmed [PR31](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/31), successful [research run 49403928143](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49403928143), successful [coordination run 49403928155](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49403928155), all three successful jobs and the run's artifact metadata. The ZIP hash and size agree with both API metadata and the preserved upload log. Event-head metadata is correctly supplemented by the actual checked merge and exact tree equality.

## Content checks

- All **134** frozen proof/configuration hashes match at the scientific source, publication head and actual checked merge. Lean version and all recorded dependency revisions match the original receipt.
- The hosted raw audit parses to exactly **1,676** unique public declaration records in **129** modules. Every record equals the original compiled audit, including name, statement, module and axiom list. The only recorded axioms are `Classical.choice`, `Quot.sound` and `propext`. The separately recovered source audit establishes the **98** additions in six modules; the hosted equality preserves that result.
- All **73** ZIP members have the recorded size and SHA-256; there are no duplicate member paths. Preserved compile, ordinary replay, fresh replay, toolchain, input-manifest, numerical and PDF-digest files exactly match the ZIP. The saved compressed audit equals the parsed raw audit, and the compressed evidence JSON decompresses to the original ZIP bytes.
- The numerical ZIP independently matches artifact `16813388600`, 11,676 bytes, SHA-256 `4fed17b7be21fb78247aec367d0fcc14c020a008fcad42d30ba0e6bc042c53ad`. Its sole `numbers.json` equals both the preserved numerical output and frozen expected fixture.
- All 16 rebuilt PDF hashes match their ZIP contents. All 16 assembled TeX/PDF pairs equal the checked Git sources. In particular, the fresh Bell PDF reproduces `37144a240e4526fbbe46722900c8e0bff0e1e8ce0b00c0f58b257c6ed9c23334` byte-for-byte. The updated verifier explicitly checks this and the receipt records it.
- The three full job-log files satisfy both stored and decoded hashes in `job-logs.json`. Logs and terminal job metadata support strict compilation, ordinary replay, fresh imported-environment replay, 154 unit tests, numerical replay, manuscript/evidence gates and coordination checks. The workflow and fail-fast Lean script are unchanged from the scientific source. An empty ordinary-replay output is consistent with the successful command; the fresh-replay log includes its completion marker.

## Archive scope and qualifications

The repository preserves the substantive manifests, audits, evidence, replay outputs, full job logs and member digests. It does not claim that the original downloadable ZIP itself is committed. Complete ZIP reauthentication depends on retaining or downloading that ZIP; GitHub records its expiration as 28 December 2026. The README acknowledges expiration and describes the durable subset accurately. The exact manuscripts/PDFs are already preserved in Git.

The same pinned Lean kernel and dependency cache were used. This is a completed clean project build and fresh imported-environment replay, not an independent kernel implementation. Current documentation correctly keeps the normalized-polynomial limit note at written/AI-reviewed scope and reserves supervisor integration and external scientific-edition decisions.

## Optional verifier hardening

These are robustness improvements, **not observed evidence defects**:

1. Explicitly require each saved job's `run_id`, and the selected artifact's `workflow_run.id` and `workflow_run.head_sha`, to match the fixed runs/head. These fields already match in both saved and independently fetched metadata; direct assertions would reject accidental future metadata mixing.
2. Invoke Git with replacement objects disabled, consistent with the existing source-binding checker. No replacement refs were present in this checkout, and independent source comparisons found no discrepancy.

No new compilation or scientific-source change is needed to address either suggestion.

**Integration follow-up:** after this independent review, the integrating agent reported that it added both metadata bindings and `git --no-replace-objects`, retained the explicit Bell-PDF equality check, and reran the verifier successfully. These small hardening changes do not alter the successful independent comparisons above.
