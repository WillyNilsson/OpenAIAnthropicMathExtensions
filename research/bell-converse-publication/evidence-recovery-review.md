# Bell strong-converse evidence recovery review

**Reviewed on 14 December 2026.** Read-only review by a separate ChatGPT agent under Willy Nilsson's direction. The review reads immutable Git blobs and the recorded evidence; it does not rerun Lean or independently authenticate historical process exits. No repository files were changed.

## Result

The recorded proof, manuscript and verification archive is internally consistent and matches the published scientific source **`7e0b199527c5195601f765d355ff02ea159f1349`**, tree **`a8288b3af4bc3f38896367c49c713b8d110f05d6`**. I found no input-hash, audit-inventory, dependency-pin or manuscript-byte mismatch. The interrupted work is principally the source binding, publication-intake update, pull request and subsequent hosted verification. The existing receipt should remain unchanged.

## Checks against immutable Git objects

| Check | Result |
| --- | --- |
| Proof-input manifest | All **134** path/SHA-256 pairs match the scientific commit. The manifest covers every one of the 129 `Extensions/` modules, root `Extensions.lean`, toolchain, Lake configuration and lockfile, and `tools/Audit.lean`. |
| Root imports and audit module coverage | The 129 modules exactly match both the root imports and the set of modules represented by the compiled public theorem audit. |
| Six frozen source files | Every SHA-256 in `proof-freeze.json` matches. Their 98 public theorem names exactly match the audit additions and `compiled-statements.json`. |
| Baseline preservation | All **1,578** compiled name/type/module/axiom records from PR25 source `5e3d3870e17c5ede1f4ab29a64a677d5d8cf2d0f` are identical. The new combined inventory has **1,676** rows. |
| Source declaration count | The six new files contain 98 public declarations and two private helper lemmas in `BellFidelity`. A raw total of 100 source declarations therefore does not contradict the 98-public-result count. |
| Registry correspondence | The 293 claim groups map all 1,676 compiled records exactly once, without an unregistered or duplicate name. The registry contains 16 manuscripts. |
| Axiom inventories | Every recorded theorem row uses only `Classical.choice`, `Quot.sound` and `propext`. The unchanged audit script checks all research-owned constants, including definitions and private/generated constants, before selecting public theorem rows for display. |
| Dependency pins | The recorded Lean 4.33.1 pin and all nine dependency revisions match the source lockfile. `tools/Audit.lean`, `tools/lean-ci.sh` and the pin files are unchanged from the verified PR25 baseline. |
| Archived verification files | All **42** `file_sha256` entries in `ROOT_VERIFICATION.json` match the committed files. The release-gate manifest hash also matches. |
| Manuscript and PDF | The source manuscript, assembled TeX and published PDF match the three receipt hashes exactly. |
| Gate history | Two earlier PDF attempts and one publication attempt failed and were retained. Every final attempt per gate type passed. The test log ends with `Ran 154 tests` and `OK`. |

The new public records divide as follows: BellMeanRegularity 19, BellExponentialTilt 20, BellBinomialTail 7, BellConverseEndpoints 19, BellFidelity 13, and BellStrongConverse 20.

## Source identity and evidence limits

The original checkout HEAD in `ROOT_VERIFICATION.json`, `root_toolchain.txt` and the claim map is **`00d46c528ad2d6e9f7ef441a19d1f791540be220`**, the reservation commit. The receipt explicitly says the checked proof sources were then uncommitted and identifies their exact bytes through the input manifest. That qualification is accurate; rewriting those historical HEAD fields to the later scientific commit would misdescribe the original run.

The appropriate completion is a new binding that states that every recorded proof input, the three manuscript artifacts and the archived evidence match the later scientific commit. The full source-object check now supplies that connection. A later metadata-only commit can be described as preserving those checked bytes, with its own verification status stated separately.

The ordinary replay log is empty. The fresh replay log contains the invocation message and `Fresh replay passed`. The historical receipt says `bash tools/lean-ci.sh` returned zero under its unchanged `set -euo pipefail` execution. These are coherent historical observations, but hash matching does not independently prove that the earlier processes ran. The proposed hosted run will provide a separately observable execution record.

The focused semantic reviewer did not preserve its separate 98-declaration stdout; the archive discloses this. The durable full root audit contains all 98 records and is sufficient for checking the recorded types and axiom lists. Do not describe the missing focused stdout as an available artifact.

## Reproducible digests

| Item | SHA-256 |
| --- | --- |
| Original root receipt | `16c1ac6ee700a44012603e7e860f0ac6f536a4373cef56b74a8dd521889ad685` |
| Input-manifest file | `016d2d9b9dbd0386972b106de43c50e78c9c211cb855a937cf75a19e491b10d1` |
| Aggregate proof inputs | `dee8c7428f056cbe3629cdb891ef73a2e97e5e92ba7fe0ba26fa7ae120efc1f1` |
| Full compiled audit | `c139139c31e5a7e0170bfcf91b686d4cb33952506089b41bf25f509dbaac5c1b` |
| Manuscript source | `86e67a664d577da22824c31e972fbfa38759945b0d8d9d75375c81d04e29134f` |
| Assembled TeX | `db1af6601a35db2b845708f151f9e9a1d3a78764e6bc2507ffacc276c3a90dea` |
| PDF | `37144a240e4526fbbe46722900c8e0bff0e1e8ce0b00c0f58b257c6ed9c23334` |

The aggregate encoding, which is not stated in the original receipt, is now recovered: UTF-8 bytes of sorted `path=sha256` pairs joined by newline characters, **without a final newline**. This reproduces the recorded aggregate exactly.

The independent checker is `check_bell_recovered_evidence.py`, with machine-readable output in `bell-evidence-recovery-check.json`. Run it against a clone containing both exact commits:

```bash
python3 check_bell_recovered_evidence.py --repo /path/to/OpenAIAnthropicMathExtensions
```

Its successful execution is an evidence-consistency check, not another proof-kernel execution.

## Minimal remaining publication work

1. Add a dated source-binding record identifying the scientific commit and tree, the immutable original receipt and input-manifest hashes, all checked input identities, manuscript identities, and the digest encoding above. Preserve the original records.
2. Update the current Bell task/brief handoff. Its existing `source_commit` still names PR25's mean-cost source, and its text explicitly says source pinning will follow publication.
3. Append a new strong-converse observation to the existing publication-intake candidate. At the frozen source, the intake only contains the earlier finite-completion and mean-cost observations. Their statements that the strong converse remains written are historical and should not be rewritten.
4. Open the source-update PR under the repository's existing authorization and obtain the genuine hosted gates. Keep the two other specialists' proof ownership and counters separate.
5. Record the actual hosted checkout identity and artifact hashes. `.github/workflows/verify.yml` uses the checkout action's default `pull_request` behavior, so the checked source may be GitHub's synthetic merge commit. The Actions event's `head_sha` is insufficient to establish the checkout. Read the actual SHA from `build/toolchain.txt` and compare `build/lean-input.json`; use an explicit branch workflow dispatch if verification of the precise branch head is required.

## Scientific boundary retained

This evidence supports the recorded actual-channel strong-converse statements at the operational cost, subject to the separate semantic review. It does not evaluate the potential-theory cost curve, formally establish the half-pair value, prove the remaining quantitative filtering schedules, or confer independent human review, novelty priority, venue acceptance or whole-paper formal coverage.
