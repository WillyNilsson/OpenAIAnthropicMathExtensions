# Conditional-information v1: post-review evidence addendum

## Decision

Preserve the published v1. The later certXiv kernel replay answers the earlier AI review's missing-replay concern. A small next-edition source patch removes one tangential citation, makes the covariance-tail theorem correspondence explicit, and adds precise verification links. No mathematical theorem, formal proof, claim mapping or published PDF changes in this proposal. No new submission or replay is warranted solely by the older review.

This is a bounded source/evidence triage, not a new complete mathematical review, a new Lean replay or an independent human review.

## Sources and chronology

- Exact repository source: [`48c7d9b547d6457355599e21167b38c0153d98e4`](https://github.com/WillyNilsson/conditional-information-fluctuations/tree/48c7d9b547d6457355599e21167b38c0153d98e4).
- Preserved paper: [certXiv:2612.00093v1](https://certxiv.org/abs/certxiv:2612.00093v1).
- AI review: `rev-129065bd2658`, 14 December 2026, 18:58:22 UTC; score 72, sound/minor revisions. Its public text reports no substantive principal mathematical error on the evidence it received. This is an AI assessment.
- Later [verification job `job-168113a27555`](https://certxiv.org/api/v1/jobs/job-168113a27555): completed 19:13:39 UTC, status verified, earned TCB-0, exact source above, Lean 4.33.1.
- [Public replay report](https://certxiv.org/objects/verifications/job-168113a27555/TKYTJKNBQD6YS7VAV4KAEZRDTA/report.json), captured by the supervisor at 19:16:58 UTC. Merkle root: `158f601d80c1d14a931a316f3d0377b573e179bf1d37ac41198ae0bab14be37d`.

The earlier review therefore preceded successful replay by 15 minutes 17 seconds. Its evidence limitations should be retained as a historical assessment of its dossier, not presented as the current verification status.

## What the records establish

| Evidence | Confirmed scope | Boundary |
| --- | --- | --- |
| certXiv job/report | Successful build and ordinary Lean kernel replay at exact `48c7d9b…`; 61 compiled files; no reported custom axioms or sorry hits | The log invokes ordinary `leanchecker`, not `--fresh`; it did not run the Python diagnostics |
| Venue declaration listing | 50 detected theorem names and 15 generic verified declaration records | This is a limited scanner/listing, not the complete repository claim map |
| Venue author claims | Nineteen author mappings exist | They remain unlinked to standing declaration checks; do not call all nineteen venue-verified claims |
| Historical source-bound release | 110 rebuilt source modules; 1,197 recursively audited declarations; 61 named declarations in nineteen registered groups; fresh replay exit 0, 506.034 seconds | This is the separate earlier repository receipt, not a description of the later venue's command |
| This bounded audit | All 126 historical proof/configuration hashes, all 110 rebuilt-source hashes and all 112 stored command-log hashes match the exact standalone source; all 61 registered names occur in the 1,197-declaration record, with only the three permitted axioms | Hash/record consistency was checked now; no new compilation or replay was performed |

The historical source and workflow are recorded in [`ci-provenance.json`](https://github.com/WillyNilsson/conditional-information-fluctuations/blob/48c7d9b547d6457355599e21167b38c0153d98e4/results/formal/ci-provenance.json): upstream commit `92d861ef2b17c14af122e570b3e23000b6196cfe`, [Actions 49184969795](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49184969795), artifact digest `4691e92b809fe05c83f37994cceaf3cb97b90ceed855d03b5e7dbe644c83df1c`.

The short historical `kernel-replay.log` contains only its start message. The matching [`verification.json`](https://github.com/WillyNilsson/conditional-information-fluctuations/blob/48c7d9b547d6457355599e21167b38c0153d98e4/results/formal/verification.json) records the command, zero exit status, duration and exact log digest. The log by itself does not demonstrate termination; the complete structured receipt supplies that information. The newer venue replay provides additional evidence at the standalone commit.

The imported quantum proofs are available in the [vendored QICLean source](https://github.com/WillyNilsson/conditional-information-fluctuations/tree/48c7d9b547d6457355599e21167b38c0153d98e4/formal/vendor/QICLean), with [the verifier](https://github.com/WillyNilsson/conditional-information-fluctuations/blob/48c7d9b547d6457355599e21167b38c0153d98e4/formal/verify_evidence.py) and [recursive audit](https://github.com/WillyNilsson/conditional-information-fluctuations/blob/48c7d9b547d6457355599e21167b38c0153d98e4/formal/AuditAll.lean). The venue's scanner did not credit 48 vendored files, citing noncompilation or ambiguous module attribution; that scanner message does not by itself establish a failed import closure. Keep the venue's narrower listing separate from the earlier source-rebuild receipt.

## Remaining review points and disposition

| Review point | Finding and proposed action |
| --- | --- |
| Generic Christandl et al. citation | Confirmed: the manuscript uses it only for a broad joint-processing observation in §8. Remove that sentence and bibliography entry in the next edition. The remaining reference numbers and `build_paper.py` map must change together. No result from that paper is needed by the proof. |
| Duplicated/corrupted bibliography aliases | The canonical BibTeX and submitted TeX give Lieb–Ruskai's 1973 paper and van Erven et al.'s 2015 JMLR article correctly. Canonical and prepared BibTeX files are byte-identical. The `ref-` aliases and wrong lookup metadata are venue-processing issues, not evidence of incorrect manuscript citations. Preserve both factual source entries. |
| Sharper `m+1` versus physical `h+1` covariance tail | Add the concrete composition described below. The review itself regards the combination as mathematically justified; no new proof or weakened theorem is needed. |
| Compressed singular-derivative and positive-moment exposition | An editorial expansion remains possible. This triage did not establish a proof defect or undertake a new audit of those proofs. The complete formal sources remain linked. |
| Primary-literature theorem comparisons | Keep the limited novelty claim and existing `PRIOR_ART.md` record. This triage did not newly retrieve or verify Sason–Verdú Theorems 9/38, the OpenAI phase lemma, or the companion lattice text. A later dossier can include precise primary-source extracts and hypotheses; absence of those extracts in the AI dossier does not establish that the attribution is false. |
| Nineteen unlinked venue claim mappings | Keep unresolved in status reporting. The supervisor found no supported public declaration-link repair endpoint. Do not alter the underlying mathematical claim map merely to fit the scanner's fifteen generic rows. |

The prior-art record is historical and is not silently rewritten by this proposal. Its broad tensor-network contextual note can remain part of that earlier audit even though the tangential manuscript citation is removed.

## Covariance-tail correspondence checked in the source

All names below are under `EntropyFluctuation`.

| Manuscript object or step | Exact declaration/source |
| --- | --- |
| Actual physical vector family `v_X` | `CanonicalCuts.latticeVector`, `CanonicalCutLattice.lean` |
| Uniform physical modular norm defect | `CanonicalCuts.lattice_norm_defect`, `CanonicalCutField.lean` |
| Replace the actual spectral width by its upper bound `b` | `Scalar.coefficient_monotone`, `ScalarMonotonicity.lean` |
| Omitted covariance after `m+1` coordinates | `CovarianceTail.finite_distributive_covariance_tail`, `CovarianceTail.lean`; retained rank is `Fintype.card (Irreducibles L) + 1` |
| `m ≤ h` from the injective helper-coordinate lattice map | `LatticeStability.irreducible_card_le`, `LatticeStability.lean` |
| Named physical consequence retaining `h+1` coordinates | `CanonicalCuts.physical_covariance_tail`, `CanonicalNetwork.lean` |

The matrix is the faithful top marginal. The manuscript's ambient state may be singular, using its separately proved covariance isometry. The helper map records the combinatorics of the closed cut family; it is not an added quantum consistency axiom. No operational central-limit theorem or unrestricted network-capacity result follows from these statements.

## Proposed source patch and validation

`proposed-next-edition.patch` applies to exact `48c7d9b…` and changes only `MANUSCRIPT.md`, `REFERENCES.bib`, `VERIFICATION.md` and `build_paper.py`. The isolated sparse checkout is `proposed-source`; the original checkout remains clean. The patch removes the single tangential citation, adds the explicit theorem correspondence, and records the new venue evidence with its limitations.

`triage-evidence.json` records exact artifact hashes, source blobs, static citation-map validation and evidence checks. `REVIEW_RESPONSE_DRAFT.md` is an unsent response for later use. No generated TeX/PDF was rebuilt or changed, no proof source was changed, and no remote branch, manuscript version or venue mapping was modified. The patch is a proposal for a future edition, not a ready-built replacement of v1.
