# Scientific release checklist

Use one exact source commit for a reviewable release. Keep the current research branch distinct from the version previously submitted to a venue.

Follow the [publication policy](PUBLICATION_POLICY.md). The designated supervisor records the external publication decision for the edition and venue. Ordinary source contributions continue under the contribution rules and are recorded separately from external submission or acceptance.

| Check | Evidence to record |
|---|---|
| Publication decision | Dated supervisor decision for the exact source/manuscript edition, chosen venue, rationale, evidence scope and any conditions. |
| Identity | Stable paper ID, title, version, paper key, source repository and full commit. |
| Manuscript | Hashes of the submitted PDF and source, and the regenerated scope appendix. |
| Claim correspondence | Main claims, exact Lean types, remaining written steps and conditional assumptions. |
| Kernel verification | Completed build, axiom audit and fresh replay for that source, or explicit incomplete status. |
| Imported dependencies | Exact upstream source/build, application theorem and matching inputs. |
| Reproduction | Commands, dependency pins, finite diagnostic results and what those results do not prove. |
| Scientific scrutiny | Closest primary sources, actual novelty, objections, counterexamples and corrections. |
| Reviews | AI model/version/source reviewed; separately, any completed independent human review. |
| Presentation | Abstract and conclusions match the strongest established theorem, including endpoints and operation class. |
| Preservation | Original submitted editions remain accessible. A recent backup exists before structural changes. |
| Credit | AI mathematical/technical contribution and Willy Nilsson's direction/orchestration. |

Do not silently edit a published edition's record. Add a new version or a dated observation. A successful replay of a library and the venue's displayed TCB tier describe different things; record both without turning either into a whole-paper proof claim.

Before a new venue submission, run the source project's actual release gates and read the generated manuscript. `tools/coordination.py` checks the organization and append-only history; it does not replace those gates or authorize a venue submission on its own. Existing user authorization continues to apply.

The fresh evidence build produces `build/claim-maps/<paper-key>.json` for every manuscript. Each map contains that paper's direct and dependent claims, fully qualified compiled declarations, exact types and axioms, source hashes and unresolved written/conditional scope. The `lean-evidence` workflow artifact includes these maps. Use the map for the particular paper, not a shared list of short theorem names. Archive the selected map and its completed workflow evidence with the scientific release before the temporary Actions artifact expires. The map does not replace semantic comparison of the manuscript and theorem types.

After confirmation, append the exact edition to `research/publications.json`. If a venue changes its public metadata without creating a new edition, preserve the old observation and append a dated observation with its evidence. Never fabricate a PDF digest or claim a build was independently rerun when only a saved receipt was inspected.

## Protection limits

The supervisor observed no repository rulesets from the public ruleset endpoint on 14 December 2026. Reading classic main-branch protection returned an integration-permission error, so its status is unknown. These are observations, not proof that all server protection is absent. Repository instructions, CI and advisory reservations cannot themselves prevent an administrator's force push. The backup workflow remains a separate recovery layer and must be preserved.
