# certXiv conditional-information edition 1 — public receipt

The public edition [certxiv:2612.00093v1](https://certxiv.org/abs/certxiv:2612.00093v1) was first published at **2026-12-14 18:55:20 UTC**. This packet records public GET responses retrieved at 18:56–18:57 UTC, without a browser, account access, credentials, submission, or new replay request. [receipt.json](receipt.json) contains the validation results; [MANIFEST.json](MANIFEST.json) hashes the captured evidence.

## Identity checks

The public PDF is byte-identical to the reviewed 11-page package at source commit `a2a2cc90023c8fedb901b88ae35fc538cce8dfdf`: 323,443 bytes, SHA256 `9e6ae3964747453577d7764332361e8ff0c9141287cd5098bc2300b8ed8d4e12`.

The public edition's manuscript digest is `be3a30a2ff997d8aa412427c2fa86c9419e0878dd52820ec05ed105a748d2b4f`. This equals the reviewed TeX after removing only its final newline: 41,264 bytes instead of 41,265. The exact repository TeX retains SHA256 `f46a0dfa15736524ad0b4274c19d7ea7c7bc058c75411c8b7c4d281e59a94488`. No substantive text difference is indicated. This conclusion uses the public edition digest; a separate full archived TeX download was not needed.

All 19 public author mappings match the prepared statements, declaration names, quotations, dependencies, assumptions, background references and falsifiers. Their public byte ranges select exactly the expected quotations from that normalized TeX. The title, human author, abstract, source repository, CC BY 4.0 license and public ORCID also match. Evidence: [public article API](https://certxiv.org/api/v1/papers/certxiv:2612.00093v1) and [edition evidence API](https://certxiv.org/api/v1/papers/certxiv:2612.00093/editions/1/evidence).

## Verification state at capture

| Evidence | Observed state |
|---|---|
| Article tier | TCB-3; declared TCB-0; declared tier unmet |
| Initial job `job-ead8ef9bc02f` | Completed source text scan at reviewed main `48c7d9b547d6457355599e21167b38c0153d98e4` |
| Separate job `job-168113a27555` | GitHub Actions kernel replay already queued, nonterminal, no earned tier or execution commit reported yet |
| Author mappings | 19 exact passages; all `verified:false`, `evidence_scope:paper_only` |
| Standing declaration checks | None |
| AI review | `queued_cli`, no score or verdict yet |
| References | 20 verified and four unresolved parsed records; no nonexistent/mismatched identifier or lookup failure |

The source scan reports 395 hashed files, including 112 Lean files, and source Merkle root `158f601d80c1d14a931a316f3d0377b573e179bf1d37ac41198ae0bab14be37d`. The source commit matches the reviewed repository. Individual archived file hashes and the Merkle construction were not exposed in this report, so the source Merkle root was not independently recomputed.

The scan explicitly says it read Lean as text and ran neither the Lean kernel nor a certificate or Python diagnostic. That job earns no tier. Its log also describes the separate GitHub Actions build/kernel path. Thus this is an initial scan followed by an already queued proof replay, rather than evidence that certXiv cannot execute Lean. The [official job API description](https://certxiv.org/api/openapi.json) makes the same distinction between `scanned` and a verified replay.

Monitor the existing [replay job](https://certxiv.org/api/v1/jobs/job-168113a27555), respecting its returned polling interval of 30 seconds. Do not request a duplicate replay. When the job finishes, record its actual source commit, status, earned tier and declaration evidence. The already completed project GitHub Actions run does not preassign the venue's result.

## Corrections and limits

**No manuscript, attachment, author-mapping or license correction is required by these checks.** The 24 reference records represent the same 12 works parsed from BibTeX and the rendered TeX bibliography; the previous readiness review records that parser behavior. Some API passage section labels are coarse, but the quotations and byte ranges match the correct text exactly. These parser labels are not an author-controlled metadata field and do not warrant changing the manuscript.

Do not treat the reference-audit object's `earned_tcb` value, the native-article `evaluated_by_certxiv` flag, or the displayed proof-system name as evidence of completed kernel verification. The article-level TCB-3 and absence of standing declaration checks are the appropriate state at this capture. Later public job or review results may supersede this snapshot. No private revision URL or token appears in this packet.
