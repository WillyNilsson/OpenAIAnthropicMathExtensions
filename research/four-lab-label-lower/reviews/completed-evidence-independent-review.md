# Independent review of completed verification evidence

**Reviewer:** `/root/label_lower_algebra`, an AI research agent distinct from the verification-program authors and the coordinator who executed and retained the runs.

**Review date:** 2026-12-14 UTC.

**Result: passed.** The completed local and hosted evidence supports the claimed strict source rebuild, standard-axiom audit, fresh Lean-kernel replay, and supplemental direct-body audit for the same frozen 93-module proof closure. I found no discrepancy in the reviewed source binding, commands, exit codes, logs, theorem inventories, raw audit results, artifact provenance, or claim registration.

This conclusion follows inspection and independent reparsing of the actual completed records. It does not merely repeat a workflow badge or an earlier development-check result. I did not edit proof/checker inputs, rerun the verification jobs, or treat a running main replay as passed.

## 1. Exact source and hosted execution identity

The published proof source is [commit c832b4ba6f676325a2af6d11d8016a1d9c134c1b](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/c832b4ba6f676325a2af6d11d8016a1d9c134c1b), with tree `65355845fde9aea23d91846f62c6bc4ed420f3b8`.

The hosted pull-request execution checked synthetic merge commit `184df755c0efd0c24c3d1812df8ed5972f3ad2a1`. I independently queried GitHub commit metadata and inspected both native Git objects. Their **entire trees are identical**, not just the selected Lean files. The merge has the frozen proof source as its second parent and the preserved label-size branch base `e0c9fee2894bab389770d179f208c4fb07064a35` as its first parent.

The completed hosted execution is [run 49386536518](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49386536518), attempt 1, job `151999001892`. Independent GitHub API queries confirmed its source head, workflow path, completed/success status, and successful strict-build/replay and direct-body-audit steps. The other two workflows attached to that source head also report success: `Research coordination` run `49386536321` and `Check research` run `49386536231`.

Artifact `16809615398`, `four-lab-label-lower-verification`, belongs to that run and source head. GitHub reports 185,473 bytes and SHA-256 `3e265405e2dd20ff94b48e0e6d944313062114564e6df08998a0ec9c16a31c07`. I recomputed the downloaded ZIP's size and digest, checked its member paths and uniqueness, and compared every member with the retained extraction. All **101 hosted files** are byte-identical to the ZIP, with no missing or extra retained file.

The hosted raw runner authenticates the synthetic merge SHA, while the local raw runner authenticates the original proof-source SHA. This difference is preserved in the receipts and explicitly resolved by the independently confirmed full-tree identity. Neither original receipt was rewritten to hide the distinction.

## 2. Reviewed bytes and complete source closure

I independently reconstructed the project import graph from the frozen Git source, rather than accepting the verifier's own graph as the sole inventory. It contains **93 project modules**, comprising **23 new modules including the audit and exactly 70 inherited modules**, plus **75 direct Mathlib roots** and the `Lean` import.

The inherited module/path mapping equals the unique rows of `UPSTREAM.json` exactly. For every inherited source, I recomputed its SHA-256 and Git blob identifier and compared its bytes with its recorded upstream source commit. All comparisons passed. No inherited module is replaced by a divergent alias in the new packet.

Both main receipts contain the same **98 input records**: 93 project modules and five main configuration inputs. Their paths, SHA-256 values, and Git blob identifiers agree with the frozen source. Both raw receipts identify the same additional **three supplemental inputs**: the raw scanner, its runner, and the workflow. These hashes also match the frozen source and the earlier independent reviews. All 93 actual local source snapshots were rechecked against the same bytes after replay.

I reconciled the three source-review records, preserving the explicitly reviewed later audit/verifier changes rather than silently extending the earlier checkpoint. The effective review tables cover all 23 new Lean sources and five verification files; all **28 effective reviewed hashes** still match the published source. The review documents themselves match their committed bytes:

| Source-review record | SHA-256 |
| --- | --- |
| `lower-algebra-independent-review.md` | `94f3fa603bbff9ccab7d2d1f7f81222fbc9d7e73e00ce0544db71f58f87345a3` |
| `analytic-and-verifier-independent-review.md` | `44506cc8c17e3b9cbc286afd7df0f3b72247242809a4873ae070b52cd86b9ab5` |
| `physical-necessity-independent-review.md` | `17fe71a9240a83f4db7aec38bc35a9992ecc2bdfcacded5821a868fcad3ea437` |

I authored the Algebra and Witness proof modules. Their independent source review is the first record above, written by another agent. This evidence review does not relabel my own proof authorship as independent source review.

## 3. Completed strict rebuild and fresh replay

Each completed main receipt contains **94 distinct successful stages**: the 93 source modules in dependency order, followed by the fresh replay. I independently checked the full module list, command arguments, every stage exit code, and every recorded stage-log hash against the actual retained logs.

Every project-source compile uses `lean -DautoImplicit=false -DwarningAsError=true` and the isolated copied-source/output namespaces. The replay command in both runs is exactly:

```text
leanchecker --fresh -v Extensions.ObservationLabelLowerAudit
```

Both replay processes exited zero, and both final main receipts report `passed` after their source/snapshot guards. The replay log contains the invocation marker for that exact module and `--fresh`; the completion evidence is the successful process exit and final receipt, not a purported detailed per-declaration transcript.

| Completed execution | 93 strict source stages | Fresh kernel replay | Supplemental raw audit |
| --- | ---: | ---: | ---: |
| Local | 365.405 s | 1,052.660 s | 143.111 s |
| Hosted | 299.915 s | 622.331 s | 136.653 s |

Both environments report Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with one Lean thread. All nine dependency records agree between runs, including their locked revisions and tracked-source cleanliness. I also rechecked the actual nine local dependency revisions and tracked working trees after replay.

The local `lean` and `leanchecker` entry points and toolchain executable hashes still match the frozen pre-run record. The raw receipts report the same Lean executable digest across environments. I rehashed all **93 actual local compiled project `.olean` files**; they match their guarded raw-run inputs, and their digests match the corresponding hosted raw-receipt digests. The compiled raw-scanner digest also agrees between runs. Hosted compiled binaries are not included in the downloaded evidence ZIP, so this last cross-environment comparison is between locally rehashed files and the hosted runner's recorded digests, not a second local reading of hosted binaries.

## 4. Actual theorem and standard-axiom inventories

I independently parsed the actual audit logs and `theorems.json` files. Both runs contain:

- **92 imported project-module rows**, correctly excluding the currently executing audit module;
- **2,623 inspected declaration-name occurrences**;
- **1,124 unique public theorem records**, including **127 in new modules and 997 in inherited modules**;
- recursive axiom union exactly `propext`, `Classical.choice`, and `Quot.sound`.

All imported modules match the independently reconstructed closure. Every theorem row's module, name, statement, and axiom list agrees with the actual audit output. The theorem JSON files are **byte-identical between local and hosted runs**. The complete audit logs are also byte-identical to each other and to the retained final development audit. This confirms that the completed isolated builds checked the same displayed statements that received source review.

The theorem counts describe registered declarations and reuse. They do not measure scientific importance or establish completeness of every claim in the manuscript.

## 5. Supplemental raw-body audit and count reconciliation

I independently parsed both actual `RawAxiomAudit.log` files, including every `RAW_ROOTS` record, the sole completed summary, and the success marker. The raw logs and per-module root records are byte-identical between environments. Their common result is:

| Raw-body result | Value |
| --- | ---: |
| Project root modules, including the audit | 93 |
| Distinct root declarations | 2,619 |
| Reachable declarations traversed | 61,845 |
| Unsafe declarations in the traversed closure | 0 |
| Partial declarations in the traversed closure | 0 |

The reachable axiom set is exactly the same three standard axioms. The quotient primitives are separately reported as `Quot`, `Quot.ind`, `Quot.lift`, and `Quot.mk`. All root modules match the source closure, and the raw proof/configuration/supplemental input lists match the corresponding main inputs and frozen source.

The difference between 2,623 metadata occurrences and 2,619 distinct roots is fully accounted for by repeated names in module metadata:

- `Extensions.ObservationRealLabelConditions.signedMoment.eq_1` occurs in four module rows: LowerAlgebra, RealLabelAssembly, RealLabelQuantum, and CrossingMomentAlgebra.
- `Extensions.ObservationLabelGrid.coefficient.eq_1` occurs in two module rows: LabelLagrange and LabelInterpolation.

These contribute exactly four extra occurrences. The raw traversal deduplicates global declaration names; no missing root is being excused by the count difference.

The local raw audit ran while the main fresh replay was still running, and its original receipt correctly records `running` both before and after. I independently reconstructed the corresponding earlier main-receipt serialization from the final receipt by removing the later replay/finalization fields and matched its SHA-256 to both raw-run checkpoint hashes. The subsequent final main receipt separately supplies replay success. On the hosted runner, the raw audit followed main success; both recorded main-receipt hashes equal the retained final main receipt. Thus the overlap bookkeeping is consistent and no raw-audit success is substituted for replay success.

## 6. Retention and separate binding records

I checked `verification/source-binding.json` and `verification/hosted-check.json` against the original data, including their receipt hashes, source identities, input lists, stage timings, theorem counts, and raw summaries. Their successful conclusions are supported by the underlying records.

All **101 retained local files** match their original build files byte-for-byte, with hashes matching the retention map. Together with the ZIP comparison, all **202 retained local/hosted files** are accounted for. The original receipts retain their original execution paths and main/raw checkpoint status; the separate binding documents supply the public-source and retention mapping. No receipt was edited to replace its original checkout or execution status.

## 7. Claim register and actual theorem types

`claims.json` names the correct frozen source and tree. Its 127 new theorem records exactly match the new-module subset of the actual 1,124-row inventory, with the remaining 997 counted as inherited. Every central claim group's endpoint exists in that inventory.

The Lean block in `verification/EXPLICIT_STATEMENTS.md` is an exact copy of the complete definition/signature section after the actual audit's theorem inventory. Its cited audit-log digest is correct. The explicit output retains the `Fin 4` and `Fin 5` observation premises, the real source matrices, the physical feasibility definitions, and the exact theorem hypotheses.

The register accurately preserves the reviewed scope: algebraic lower bounds and attained minima for `k >= 3` and `0 < delta <= 1/4`; actual physical equivalence and minima for the nontrivial full-rank complementary coded sources when `k >= 5`, with the stated false-mass restriction; and the constructed same-source exact quantum threshold from `n >= 1`, `k >= 3`. The physical predicates assume actual averaged-state conditions, not moment identities or cardinality estimates. The equivalence's support/stable-dimension bound is proved internally. The construction includes its inherited operational certificate and matching label/helper bounds.

The register does not assert equality of the two minima, unrestricted quantum dimension optimality, fixed-error discrimination from first-signal inequality, unrestricted jointly measurable adaptive-policy representation, or completion of exact type-one erasure attainment. The scientific scope has not been broadened merely because the verification runs finished.

## 8. Trust boundary and interpretation of this pass

The evidence establishes successful execution of the frozen proof/checking programs in two environments, with exact source binding and reproducible theorem/raw-audit outputs. Fresh replay uses the Lean kernel in a separate process. The raw audit reads reachable `ConstantInfo` bodies directly rather than accepting cached recursive-axiom metadata as its sole evidence.

This is not an independently implemented proof kernel. Pinned compiled dependency caches are reused; their full correspondence to dependency source is not authenticated by rebuilding them. Tracked dependency-source cleanliness and executable entry-point hashes do not authenticate the complete toolchain distribution or external cache supply chain. The Lean runtime, kernel implementation, compiler, host execution, and recorded hosted artifact provenance remain within the stated trust boundary. The fresh-replay claim is for safe proof declarations; the inspected raw reachable closure in these runs has zero unsafe and partial declarations.

The independent review is an internal AI evidence review, not human peer review or a publication-readiness decision. Within that boundary, the completed records support replacing the earlier pending-verification status with a successful, source-bound verification claim for this exact closure. Supervisor integration and external publication remain separate.

## 9. Exact evidence hashes

Paths below are relative to `research/four-lab-label-lower/`. Shared log/JSON hashes also apply to their byte-identical hosted counterparts where stated above.

| Reviewed evidence | SHA-256 |
| --- | --- |
| `verification/source-binding.json` | `139d329252294093b7bc4df12636958f8628792917495d692ebb42bd6a1c1217` |
| `verification/hosted-check.json` | `41d84ba7d21cb8d43ee6141235df9adce99ade0bb1c0870223399043a59fff0c` |
| `verification/hosted-observation.json` | `72ed0b618be488391918e55477337def9b23f0691e416b10971a0ff3c075f3b6` |
| `verification/local/main/verification.json` | `bc2c34a80e48108981fa7def0a3f10b4513ea3640da3f65d033e72b439114b36` |
| `verification/local/raw/verification.json` | `449fac9bb77ebc4f48a3aa705eab8aca2fef8b524313226790f288d10e1028fb` |
| `verification/hosted/four-lab-label-lower-verified/verification.json` | `09dea4f4eca51803f3f633d26cd63fb5960ae26d3763b0edeed03959d1586c04` |
| `verification/hosted/four-lab-label-lower-raw-audit/verification.json` | `358ea3032b3dffffdc9b8b471e12d7d85ae6a3cd5933b140200fef5195ecff28` |
| `verification/local/main/theorems.json` | `e397028c3e7648bfb45e81050842a4cd3fc542c04927fe814bc11de0571065f2` |
| `verification/local/main/ObservationLabelLowerAudit.log` | `dc5e7cfb7b9bd2870f2165b3ceb33f4877029c6a0a97bd43eaec0318d8d7357b` |
| `verification/local/main/fresh-kernel.log` | `e26cb64c1d4a22f20a19b16f645222a91c1262f394a72be7e96aebbc5fe76319` |
| `verification/local/raw/RawAxiomAudit.log` | `1f6f3b59e6e099065a376d51c97dd9c221b715e8920063558e5b48784bd161cd` |
| `claims.json` | `90512b8ba989889ffdb5c94696ca363569bc3d187e84d8d08ca6cf472210443b` |
| `verification/EXPLICIT_STATEMENTS.md` | `22dbf91d68238f91ff8150cbecdb733e44839d2e0d76fecf7c5b0891fadca1da` |

The source reviews and this evidence review bind specific bytes. Any later change to proof inputs, checking programs, registered theorem statements, or retained verification records requires a corresponding reviewed update rather than carrying this pass forward without qualification.
