# Independent review of PR33 hosted evidence

**Result: no material mismatch or unsupported success inference found.** The
completed artifact authentication is corroborated by independent, read-only
Git-object, JSON, ZIP, gzip and SHA-256 checks. This review used the preserved
terminal GitHub metadata, three decoded job logs and original artifact; it did
not rebuild Lean, rerun the verifier or modify its outputs. Mathematical and
technical review is by ChatGPT, under Willy Nilsson's direction.

## Exact reviewed identities

| Object | Identity |
| --- | --- |
| Scientific source | `be15a623302aa4eb348a74965cbf5e762896d5dc` |
| PR33 publication head | `9a2156a4db7e33416eca7f56d7f8d3e8cd8b7d4a` |
| PR33 base | `2ccf5198eadbabfc7d170d11504700508098895c` |
| Actual checked synthetic merge | `5da85d07d67e0f776a5c2fc04a866c2569a593e1` |
| Checked merge and publication tree | `9a7c79c638e36def73d0810071578854ece97125` |
| Reviewed verifier SHA-256 | `82fdf9b74dfdad78c75420a513db977192c549faddbbaae2517719dede8ef181` |
| Reviewed `HOSTED_VERIFICATION.json` SHA-256 | `ffa6ee71e89574dbcc3556bbdb670f0fa99f9bddb81c8a343d66ff3b7c63ba77` |
| Original ZIP SHA-256 | `3c93b6d34d990bce97c20496161fe6d5e0325faac2419af27c8abeb19cb57929` |

The receipt records authentication at `2026-12-15T00:00:57Z`. Artifact
`16825084941` has 4,309,388 bytes and 73 file members. Its size and digest agree
with the preserved artifacts API response and receipt; every member agrees with
`artifact-members.json`, and the ZIP passes CRC verification.

## Checks and observed coverage

- **Terminal status and source identity.** Runs `49421970106` and
  `49421970240`, their three distinct jobs, and every required step are completed
  successfully. Both events identify PR33 and the exact publication head. The
  formal job is `152124452640`; controls and coordination are `152124452997`
  and `152124453086`. All four terminal metadata hashes match the receipt.
  The verifier requires terminal success before any successful receipt can be
  written; green controls or the existence of an uploaded artifact cannot
  substitute for the formal job.
- **Git binding.** Git reads disable replacement objects. The checked merge has
  exactly the base and publication head above as its ordered parents, and its
  tree equals the publication-head tree. The scientific source is an ancestor
  of that head. All 139 frozen proof-input hashes match the source, publication
  head and actual checked merge. The source-to-publication changes concern
  evidence and coordination records, not these proof inputs or manuscript/PDF
  bytes.
- **Audit and replay.** The hosted raw audit is byte-identical to the decoded
  frozen source audit. It contains 1,727 declarations in 134 modules, preserves
  all 1,676 baseline rows exactly, and adds 51 declarations: Kernel 22, Tail 7,
  Weak 10, Envelope 5 and Integral 7. Types, module names and transitive axiom
  lists agree; only `Classical.choice`, `Quot.sound` and `propext` occur. The
  evidence JSON, Lean input manifest, toolchain and pinned package revisions
  agree with the source receipts. Compilation completion and fresh replay
  completion are present. The ordinary-checker log is legitimately empty;
  success is established by the completed formal step and its fail-fast script,
  not by treating an empty file as proof of success.
- **Manuscripts and numbers.** All 16 manuscript-source digests agree with the
  scientific source and checked merge. All 16 assembled TeX files and rebuilt
  PDFs are byte-identical to the preserved publication head, and rebuilt PDF
  checksums agree. The Bell source, TeX and PDF also match its frozen receipt.
  The original ZIP retains all 16 claim maps and typesetting logs. Numerical
  output equals `research/expected.json` byte-for-byte and its evidence digest.
  The separately listed `numerical-evidence` ZIP was not authenticated in this
  review; the numerical payload itself is retained in the authenticated
  `lean-evidence` ZIP.
- **Raw job evidence.** The stored and decoded hashes and lengths of all three
  compressed job logs match `job-logs.json`, and each identifies the checked
  merge. Controls report 154 tests; coordination reports 61 tests. These are
  separate recorded suites, not a claim of 215 distinct tests.

## Verifier adaptation and archival interpretation

The historical PR31 verifier remains byte-identical to its archived version at
`f58a1092ea73ea26cd52dec13f4262abf61ef4fc`. The PR33 adaptation strengthens
terminal step checks, unique record selection, source-receipt linkage, unchanged
baseline comparison, all-manuscript byte comparison and preservation of the
original ZIP and raw audit. Its checkout identity comes from the authenticated
toolchain log and is checked against exact Git parents/tree; it does not confuse
an attribution field with checkout provenance. No corrective change is required
by the observed artifact or source comparison.

The planned archival commit may retain the actual checked merge as an additional
Git parent, making that object reachable with the evidence. This review does not
claim that archival commit has already been created or that it was the checked
publication head. The receipt must continue identifying the source, head and
actual merge above.

This establishes the recorded hosted build, replay, audit and manuscript scope.
It uses the same Lean kernel implementation and pinned dependency cache. It is
an AI evidence review, not completed human peer review, external submission
approval or a formal proof of the remaining analytic Bell application. The
earlier pending-execution status has been resolved by the preserved successful
execution and the independent comparisons above.
