# Conditional-information publication readiness — 14 December 2026

## Decision

No policy conflict was identified between publishing the article with certXiv and registering its formalization with Palomar. certXiv grants are nonexclusive and its author agreement expressly permits publication elsewhere. Palomar describes itself as a formalization registry, accepts source-based work, and accepts CC BY 4.0 among its source-license choices. These observations establish compatibility of the intended route, subject to each venue's own checks; they do not promise acceptance or compatibility with every other journal. certXiv describes its own article deposit as journal publication, so it must be disclosed accurately in any later venue application. Sources: [certXiv author agreement, section 4.8](https://certxiv.org/legal#author-agreement), [certXiv policies](https://certxiv.org/terms), [Palomar About](https://palomar-registry.org/about), and the [pinned Palomar contribution policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md).

The reviewed conditional manuscript and its certXiv metadata are ready to use. This review found no scientific-text or bibliography correction necessary for the proposed deposit. It prepared data and ran public reference checks; it did not submit, publish, obtain an account credential, or perform a new local Lean replay. At preparation time there was no confirmed conditional certXiv article identifier, Hexagon submission, or Palomar registration. Publication status must be updated from the actual returned venue record.

## Exact source and attachments

| Item | Pin or result |
|---|---|
| Public source repository | [WillyNilsson/conditional-information-fluctuations](https://github.com/WillyNilsson/conditional-information-fluctuations) |
| Current reviewed main | `48c7d9b547d6457355599e21167b38c0153d98e4` |
| Reviewed attachment commit | `a2a2cc90023c8fedb901b88ae35fc538cce8dfdf` |
| PDF | `publication/venue-prep-2026-12-14/hexagon/paper.pdf`, 11 pages |
| Matching TeX | `publication/venue-prep-2026-12-14/hexagon/paper.tex` |
| PDF SHA256 | `9e6ae3964747453577d7764332361e8ff0c9141287cd5098bc2300b8ed8d4e12` |
| TeX SHA256 | `f46a0dfa15736524ad0b4274c19d7ea7c7bc058c75411c8b7c4d281e59a94488` |
| Bibliography SHA256 | `c5ba08d5cfd4eaa1fa982570998f93e0e1d4e2a25cb970ce728c163d05849bbb` |
| Latest hosted verification | [Run 49326705933](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49326705933), successful at reviewed main |

The reviewed attachment is the human-author edition: Willy Nilsson is the author; Section 9 retains the explicit account of ChatGPT's mathematical development, formalization, implementation, internal checking and writing. It credits upstream Mathlib and QICLean separately. Earlier source editions are preserved. Use this attachment pair for the new deposit, rather than the older PDF with its older byline.

The latest hosted formal job reports rebuilding 110 proof modules and recursively auditing 1,197 declarations, followed by completion of its Lean-kernel replay. The 126 source hashes in the historical formal receipt still match current main. All 61 principal declarations in the 19 registry groups are present in that receipt, with only `propext`, `Classical.choice` and `Quot.sound` in their recorded axiom closures. The numerical job also passed. These are source-bound project checks, not a certXiv grade or an independent human proof audit. See [latest-hosted-evidence.json](latest-hosted-evidence.json), [metadata-validation.json](metadata-validation.json), and [conditional-claim-catalog.json](conditional-claim-catalog.json).

## Deposit metadata and claim scope

[certxiv-preview-payload.json](certxiv-preview-payload.json) validates against the current official `SubmitRequestPreview` schema. It contains the exact TeX and bibliography, matching abstract, human author and public ORCID, category `quant-ph`, requested tier `TCB-0`, truthful AI/proof-tool credit, and CC BY 4.0 as the intended article license. It omits `terms_accepted` and all credential or private identity fields. Its name denotes a schema-ready preparation file; no author preview endpoint was called.

[certxiv-claim-mappings.json](certxiv-claim-mappings.json) contains 19 optional author associations. Every quote occurs uniquely outside TeX comments and is at most 1,024 UTF-8 bytes. The dependency graph is acyclic, and bibliography keys resolve. The mappings distinguish:

- Actual faithful, finite-dimensional density matrices and their partial traces from an arbitrary scalar likelihood model.
- Sharpness over varying finite dimensions at every prescribed positive spectral width from finite-state equality attainment.
- Petz moments against the specified exponential conditional reference from optimized Rényi conditional information.
- The general reconstruction and the `m+1` covariance-tail theorem from the physical helper-count corollary.
- A faithful top marginal from its possibly singular ambient state. The latter uses the separately mapped `ambient_information_covariance` theorem, which is present in the full 1,197-declaration audit but is not counted as an extra principal registry declaration.
- The proved Gaussian comparison from an operational network central-limit or unrestricted network-capacity theorem.

The 19 mappings are not 19 independent discoveries, and the 61 declarations are not 61 independent article results. Mapping an author-selected declaration does not assign that passage a venue verification status. Section 7's illustrative asymptotics and fixed-dimension continuity remain written and diagnostic material outside the Lean claim registry. No novelty, acceptance, independent checker result, or independent human review is inferred.

The existing root `certxiv.json` remains `{"lean":["formal"]}`. The new API's `claim_mappings` field belongs to author metadata; it is not a custom `claims` field in the replay manifest. The new-article schema has no proof-source commit field. `pdf_commit` pins the fetched attachment only, so the venue's actual replay source commit must be inspected after submission. See [CERTXIV_WORKFLOW.md](CERTXIV_WORKFLOW.md).

## Bibliography checks

The official public reference endpoint accepted the exact TeX and bibliography. It parsed 24 records because the typeset TeX bibliography and the 12 BibTeX entries have different citation keys: 20 records were verified and four were unresolved, with no nonexistent/mismatched identifier, unparsed entry, or lookup failure. A second check of the bibliography alone resolved 10 of the actual 12 entries; the same two repository manuscripts remained outside the bibliographic registries. Both cited repository paths were separately retrieved successfully. Receipts: [reference-audit-receipt.json](reference-audit-receipt.json), [bibliography-audit-receipt.json](bibliography-audit-receipt.json), and [bibliography-consistency.json](bibliography-consistency.json).

The duplicate rendered van Erven entry received a loose title-search match to a different work. Its original BibTeX entry, carrying arXiv `1507.02592`, resolved correctly; the [JMLR primary record](https://jmlr.org/papers/v16/vanerven15a.html) and [arXiv record](https://arxiv.org/abs/1507.02592) confirm the manuscript's actual citation. The TeX's numbered citations also cause the checker to warn that its parsed keys are uncited. These are parser limitations, not evidence that the actual references are fabricated or absent. The audit's `earned_tcb` field is not treated as an earned publication grade: this endpoint did not perform the venue's publication replay.

## Licensing and remaining Palomar work

certXiv's article license and the linked repository's license are separate. Selecting CC BY 4.0 for the manuscript does not automatically license the proof repository. The conditional repository currently has no conventional root license file; vendored QICLean retains its own Apache-2.0 material. Before Palomar intake, add a correct full-text license for the original project and preserve all upstream licenses and notices. A URL or an SPDX label alone does not satisfy Palomar's root-file check. Sources: [certXiv agreement, section 4.3](https://certxiv.org/legal#author-agreement) and [pinned Palomar policy, license requirements](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md).

The current Palomar policy and pipeline heads are unchanged from the earlier review:

- Policy: `948d98a183daabdf3936c9524d3900ebe896d790`.
- Pipeline: `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.

Conditional is not yet ready for Palomar. Its 112 committed Lean files use the older module layout, and its toolchain is Lean 4.33.1. The current pipeline minimum is 4.35.0-rc2. Porting must make the declarations and imports that clients need public, match the exact canonical Mathlib toolchain, and rebuild the substantive source. Merely wrapping the old source does not avoid the source scan. The remaining package must include an independently readable Challenge whose entire imports stay within the permitted core/canonical-library closure, a matching Solution and Comparator configuration, accurate `formalization.yaml`, and the root license. A full workflow at the pinned pipeline, with `mode: full`, matching `pipeline_commit`, and `execution_profile: palomar-standard-v1`, must pass for the submitted commit before intake. Local build success and the existing project kernel replay are useful evidence but do not complete that gate. Exact requirements and observed checks are in [policy-readiness.json](policy-readiness.json).

## Files and reproducibility

[MANIFEST.json](MANIFEST.json) hashes this public-only review packet. Source-policy snapshots were used locally for checking and are identified by their hashes in [policy-readiness.json](policy-readiness.json); they are not redistributed here. The preparation scripts expect the review workspace's `conditional-current` checkout and `policy-source-cache` sibling directory. They perform no publication. The reference-check script makes an explicit unauthenticated public audit request only when run.
