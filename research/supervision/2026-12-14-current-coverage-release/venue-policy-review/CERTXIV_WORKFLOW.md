# certXiv workflow and authentication boundaries

Checked 14 December 2026 against the [official OpenAPI document](https://certxiv.org/api/openapi.json), [developer guide](https://certxiv.org/developers), [server card](https://certxiv.org/mcp/server-card), and the public MCP tool inventory. The exact OpenAPI SHA256 is `a4502d44b24821089605ba254f466962cd271a17e450f6e92ff204ccee478014`.

## What is available without an author connection

| Operation | Documented authentication | Effect |
|---|---|---|
| `POST /api/v1/audit` | None | Reference/metadata check; no article publication |
| `POST /api/v1/submit/preview` | OAuth `authorConnection`, scope `author` | Check prepared article data and optionally resolve a repository PDF |
| `POST /api/v1/submit` | Author-session cookie or OAuth `authorConnection` | Publish an article after required checks and agreement fields |
| `POST /api/v1/papers/{paper_id}/revise/preview` | OAuth `authorConnection`, scope `author` | Prepare an author's revision |
| Public MCP read/check tools | None | Search, article retrieval, reference checks and related public operations |
| Author MCP `preview_submission` / `submit_paper` | Authenticated author connection | Private draft followed by the human approval mechanism |

The public MCP inventory contained 15 tools and no author preview or submission tool. The current documented REST preview does not accept a session cookie as an alternative to OAuth. It returns `resolved_pdf_base64`, not a private `submission_id` or browser `approval_url`. Consequently there is no documented unauthenticated public-preview-to-browser-approval route for the repository PDF. The private-draft ID and human approval workflow belongs to authenticated author MCP. This review neither retrieved nor created credentials and did not invoke an author endpoint.

## Prepared request

`certxiv-preview-payload.json` is valid for `SubmitRequestPreview` and identifies:

- `source_repo_url`: the public dedicated conditional repository.
- `pdf_path`: `publication/venue-prep-2026-12-14/hexagon/paper.pdf`.
- `pdf_commit`: `a2a2cc90023c8fedb901b88ae35fc538cce8dfdf`.
- `manuscript_text`: the exact matching reviewed TeX.
- `bibtex_text`: the exact repository bibliography.
- `claim_mappings`: 19 optional, passage-linked author mappings.
- Human author Willy Nilsson, public ORCID `0009-0001-8081-528X`, category `quant-ph`, intended CC BY 4.0 article license, requested `TCB-0`, and truthful provenance.

`pdf_path` and `pdf_commit` are a pair and cannot be supplied together with `pdf_base64`. They are preview fields: an authenticated API workflow can resolve them at preview and then use the returned PDF bytes for the final submission request. The final submission schema requires `terms_accepted`; no agreement assertion is fabricated in this preparation file. The signed-in web form can instead receive the exact reviewed TeX and PDF as attachments, using its ordinary documented flow.

An article's author supplies the scientific claims and quotations. The venue separately checks manuscript linkage, reference identifiers, the PDF/text match, and its own replay. A quote must be present in the submitted text outside TeX comments, fit the 1,024-byte limit, and identify an occurrence when it is repeated. Mapping dependencies must exist and be acyclic. The current schema permits at most 64 author mappings. A declaration string is a pointer for checking, not proof that the manuscript statement has been verified.

## What to retain after submission

Record the returned permanent identifier/version URL, publication status, article license, exact served manuscript/PDF hashes, actual replay commit, replay outcome and returned individual-claim evidence. A public reference audit, project GitHub workflow, or requested TCB value cannot substitute for those venue results. If a form or upload fails, preserve the pending state and report that failure rather than recording a completed edition.

`pdf_commit` pins only an attachment fetched during preview. The current new-article schema does not expose a proof-replay commit pin; the public dedicated repository's default branch remains the relevant source selection. Maintain the intended reviewed source during intake and inspect the source commit actually recorded by certXiv. Historical verification receipts and older public manuscript editions should remain intact.

certXiv's reader license becomes permanent for the article and later versions keep it. The linked proof repository retains its own license. A future Palomar entry should identify the exact article edition and source commit and satisfy Palomar's separate license, statement and verification requirements.
