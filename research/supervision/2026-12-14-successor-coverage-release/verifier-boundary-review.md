# Successor verifier-boundary review

**Decision:** no blocker was found to launching the single direct combined-root verification at source `4af72a472e94e70afb9d5973203793f61e4a8997`. This bounded read-only review began at 20:38:54 UTC on 14 December 2026 and was communicated before the build launch. No build, test or source edit was performed by this reviewer.

## Boundaries checked

The tracked checkout was clean, with 166 root Lean files plus the umbrella and no nested root source files. The fresh temporary project-object target was absent. The canonical v3 verifier copies root sources and `tools/RepetitionAudit.lean`, rejects old scoped repetition Lean files, and checks complete imported inventory. The seal checks both source inventories, exact canonical mappings, input hashes, dependency pins, hashed logs and actual statement/axiom equality against the 753-row register across 38 repetition modules. The workflow's cache extraction covers all 164 actual Mathlib import roots in this source snapshot.

The direct runner replaces `LEAN_PATH` with its new owned object directory and pinned external package objects. Its expected inventory is 171 proof/configuration inputs, 167 imported root modules and 2,402 registered theorem rows. It also compares the actual 753-row repetition register and checks project-object hashes before and after fresh replay. External cache preservation is a metadata check, not source authentication.

These are boundary-review findings, not successful proof-execution results. Direct-root success must remain distinct from actual hosted v3 Lake/seal execution and from PR26's isolated four-lab workflow. Reused compiled external objects and the same Lean kernel remain explicit trust limits.

## Direct-runner version distinction

The initially reviewed runner SHA256 was `a6e5fad74cc88f5df686570357b0534b63119a7e93074252cbdef1aed085d0ea`.

After that review, the owner added an explicit `if not __debug__` rejection before assertions. The later observed SHA256 is `41d2460e35bc7c5636508790b6c0faec7872de33a6e9a45a1b2d3325abe3d7ab`. At 2026-12-14T20:49:11+00:00, the reviewer separately inspected this guard and verified that removing only those two lines reconstructs the initial hash exactly. This is a dated post-review change, not a claim that both runner versions are identical. The initial environment already had optimization disabled.

## Exact source fingerprints

All repository files below are pinned to the reviewed commit. The claims register was inspected for shape and counts; the review did not independently re-prove its 753 statements. `tools/evidence.py` was read for input preparation, pin and audit boundaries rather than unrelated report generation.

| File | SHA256 |
| --- | --- |
| `research/repetition-formalization/verify.py` | `becf3bdd2b053beffba5730ec804afdcbfd0a66f48ec1e1b6b6c1929ef9939f4` |
| `research/repetition-formalization/seal.py` | `a885bd079b3950b39b46171ce0adbf9cfdb4cb4d398e3aef119e4c89320b4ea4` |
| `.github/workflows/repetition-foundations.yml` | `6f6412cf737b47a7c9a070bbbaff86a996a54647d8c1fb92bf25bc77529c9083` |
| `tools/RepetitionAudit.lean` | `b2697ae45e8a5dd0dbf757cd0fd2174e95d76cb92f21f00241be797d570c1b7d` |
| `tools/evidence.py` | `55589c9488f0792f6b599960f12c1f6e184a6302eaeae3945b4b6610653536cd` |
| `lakefile.toml` | `993c75f4178127c335000ba008e27841e3a5a1ea0a01a7d8db64266fc3f764c6` |
| `research/repetition-formalization/integration/claims.json` | `916e452bcc83b6d5dbda8bdd6acad819a74d88b310f11835d554dc6912134183` |

`verifier-boundary-review.json` includes Git blob identities, read scope and structured observations. No compilation progress or resulting proof receipt was inspected to produce this note.
