# Independent final artifact review — conditional-information port

**Result: both the broad source-verification evidence and the official six-target preflight evidence pass this bounded, independent artifact review. No blocker was found.**

This review binds the actual GitHub Actions artifacts to `77de002b12685bdc5807003299fce5c0034dc42c`, tree `40fece8007c150a74a6b945aa06b4df69bb929c1`, in `WillyNilsson/conditional-information-fluctuations`. It does not infer a venue submission, registration, acceptance, or new independent human review. No Lean build, source edit, or remote write was performed by this reviewer.

## Actual hosted outcomes

| Gate | Exact run / job | Actual completion | Result |
|---|---|---|---|
| Broad source compilation, audits and fresh replay | [49460900472](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49460900472), job `152257408036` | 2026-12-15 04:26:54 UTC | Success |
| Official full Palomar preflight | [49460904455](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49460904455), job `152257510299` | 2026-12-15 04:20:29 UTC | Success |

Both run records name the exact source head and tree. The source console independently shows checkout of that commit and the final successful 113-module / 2,005-name / 2,017-occurrence report. The official report names the same commit and the pinned pipeline `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.

## Broad source evidence

All **142 input hashes** agree among the published r5 freeze, the clean exact-head checkout and the actual source verification report. The 117 Lean files comprise a 113-module proof closure and four separately handled modules: Challenge, historical audit, exported-declaration audit and raw-body audit.

The archive records exactly **118 commands**, all with exit code zero. Every recorded command is the expected command in the expected order, and every log's SHA-256 matches its original archived bytes: 113 module builds, the independent Challenge build, the historical audit, the exported audit, the raw-body audit and the final fresh replay. The historical audit contains 950 records and covers all 61 distinct declarations in the 19 historical claim groups. Recorded Git dependency revisions match the frozen lockfile and are marked clean by the executed verifier.

| Inventory | Theorems | Other declarations | Total |
|---|---:|---:|---:|
| Exported module occurrences | 1,706 | 311 | 2,017 |
| Unique exported names | 1,694 | 311 | 2,005 |

Nine repeated theorem names account for the 12 additional occurrences. Their module provenance is preserved. Each occurrence belongs to its module's raw-root inventory; repeated names have matching kind, type and axiom fields. No repeated non-theorem name or duplicate `(module, name)` pair is accepted. The JSON inventories are reproduced exactly from the original exported-audit log by the independent reader.

The raw-body log records **113 modules, 2,503 unique project roots and 70,007 reachable declarations** in the imported private proof environment. Its only reachable axiom names are `Classical.choice`, `Quot.sound` and `propext`. It records zero unsafe and zero partial declarations and explicitly reports `RAW_AXIOM_AUDIT_PASSED`. Its quotient primitives are `Quot`, `Quot.ind`, `Quot.lift` and `Quot.mk`.

### Fresh replay actually executed

The final command was:

```text
lake env leanchecker --fresh -v ConditionalFluctuationsPort
```

It returned **exit code 0 after 438.071 seconds**. Its original 51-byte log says `replaying ConditionalFluctuationsPort with --fresh` and has SHA-256 `d1bb4356fdb9dccbea57642150d153e9b6596c236dc2f33bb141ef7d56932fde`. The executed verifier retained **684 pre/post compiled-file fingerprints** and checked their equality: 114 module stems, each with six suffixes (`.olean`, `.olean.hash`, `.olean.private`, `.olean.private.hash`, `.olean.server`, `.olean.server.hash`). This counts compiled files and their hash companions. The 114 stems cover the 113-module proof closure plus the separately built Challenge. This artifact review does not rebuild or independently rehash compiled bytes that are absent from the archive.

The verification used Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. It ran from 04:11:46.307528 to 04:26:49.056912 UTC, taking 902.749 seconds. The report and successful GitHub step agree at the API's whole-second timestamp precision. The job subsequently completed and uploaded the artifact successfully. The replay is a fresh invocation of the source edition's Lean kernel; it is separate from the external checker results below. The pinned upstream cache and dependency records remain part of its trust boundary.

## Official selected input

The authenticated official report passes the default Lean comparator and both configured external checkers. `con-ron --verified` accepted 60,952 declarations; NanoDa returned acceptance. Both attempts completed with exit code zero. The report has no errors or warnings, no untrusted Challenge sources, and an empty `definition_names` list, preserving the fixed statement definitions. Challenge, Solution, comparator configuration and lockfile hashes agree with the frozen source. The protected comparator configuration has a matching content hash and the same six selected targets:

1. `ConditionalFluctuations.second_moment_bound`
2. `ConditionalFluctuations.variance_bound`
3. `ConditionalFluctuations.variance_identity`
4. `ConditionalFluctuations.zero_width`
5. `ConditionalFluctuations.second_moment_sharp`
6. `ConditionalFluctuations.variance_sharp`

This official result applies to those six fixed targets and their authenticated Challenge/dependency closure. The broader migrated source inventory, historical claims and raw audit are supported by the separate source workflow. The two coverage claims are not interchangeable.

## Original archive and report bindings

| Evidence | Bytes | SHA-256 |
|---|---:|---|
| Source ZIP, artifact `16843616814` | 440,304 | `ff3dad6855fe7989284f52d42b501cb4d5c114e9778f2fdb3d4d50888f2af077` |
| Official ZIP, artifact `16842791832` | 9,141 | `bc85e57bd9d79e016a8948065978a5a3002c941486bef9a84617c12fc555fdec` |
| Source `verification.json` | See source member manifest | `0fee4319717e7551986f05990127d3ac21e1fea329bdda226927a1296034e277` |
| Official `mechanical-report.json` | See official member manifest | `0f66a00758de86e86a10dac2f2419d8658e37a612c717ea2f2d68fe51cef0ff0` |

Both ZIP digests match GitHub's artifact metadata, including the exact head/run bindings. Archive members were checked for unsafe paths, duplicates and symlinks before inspection. The packet retains both original ZIPs, member-level hashes, complete hashed console logs, the API records, the executed independent reader, all 118 command/log bindings and the repeated-name provenance list.

## Review limits and disposition

This is a bounded independent inspection of actual source-bound evidence and its internal correspondence. It does not certify the raw-audit program as a formally verified algorithm or add a scientific review of every theorem. Earlier failed attempts and the pre-run r5 freeze remain dated history. The new successful evidence belongs to this exact candidate.

**Disposition:** the reviewed source and selected-preflight evidence can support the parent's exact-edition intake decision. This reviewer performed no venue action and makes no claim that intake or acceptance has occurred.
