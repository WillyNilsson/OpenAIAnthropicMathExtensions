# Scientific publication policy

> **Retired on 19 December 2026.** This document describes the earlier multi-agent process. Willy Nilsson has retired it. See [AGENTS.md](../AGENTS.md) for what applies now.

Willy Nilsson's standing instruction of 14 December 2026 assigns the designated research supervisor final responsibility for deciding which discoveries are submitted externally, where they are submitted, and when they are ready. This policy applies across the research portfolio, including standalone repositories, private workspaces and exploratory branches. It completes that instruction and preserves existing authorization for ordinary research contributions and reversible coordination work.

## Responsibility and continuity

The supervisor coordinates scientific assessment, verification, publication preparation and follow-up. Researchers retain ownership of their scientific work and continue independent exploration, experiments, proofs, manuscript preparation and research pull requests. The formalization specialist develops and checks the mathematical foundations, reports exact coverage and challenges claims when formalization reveals an error. A specialist handoff informs the supervisor's decision; it does not itself approve publication.

The active successor appointed by Willy inherits the supervisor role when a conversation changes or reaches its context limit. Recover the recorded decisions, source versions, reservations, pending submissions and unresolved obligations before continuing. Preserve the original research threads and their working branches. Keep results in their source repositories and link them through the central records.

Researchers hand publication candidates to the supervisor. External scientific submissions, resubmissions, publication deposits, challenge contributions used to publish a result, and revisions of published editions require the supervisor's recorded decision. The supervisor may delegate execution of an approved submission while retaining responsibility for the exact edition and venue. Routine commits and research PRs continue under the existing contribution rules. Record authorized public source availability separately from approval of a named scientific edition for an external venue. Preserve earlier source publications and submitted editions with their original authorization and status; this policy governs new publication decisions.

## Register work and supply a useful handoff

Register new research repositories, important discoveries, manuscripts and publication candidates with the supervisor. Use the [public repository index](../research/repositories.json) and [publication register](PUBLICATION_REGISTER.md) for public work. Reuse an existing work identity when developing or copying the same result. Record the responsible thread and exact source even when the work remains outside this repository.

Every publication handoff must provide the following information, with unknown or unfinished items stated explicitly.

| Field | Minimum content |
| --- | --- |
| Identity and ownership | Stable work or paper ID, descriptive title, responsible research thread and contributing systems. |
| Exact source | Repository, visibility, branch and full commit; manuscript and proof paths; edition or file hashes where needed to identify submitted bytes. |
| Scientific claim | Actual theorem or empirical claim, hypotheses, allowed operations, approximation criterion, parameter regime and limitations. |
| Verification | Source-pinned build, audit, replay, computation and review evidence; manuscript-to-theorem correspondence; remaining written or operational bridges. |
| Significance and overlap | Why the result matters, closest primary literature, precise claimed addition, related portfolio work, counterexamples and unresolved objections. |
| Publication history | Prior and pending submissions, immutable editions, venue feedback, active reservations and any proposed next venue. |
| Next action | Concrete review or repair needed, current owner and a checkable finish condition. |

After a meaningful result and at the end of a work session, publish a short scientific summary through the appropriate branch or handoff. Include what changed, failed approaches, reusable ideas, verification limits and the next question. In this repository, follow the 180-word summary convention in [AGENTS.md](../AGENTS.md) and update the [shared research overview](RESEARCH_RADAR.md). Other repositories should provide an equivalent source-pinned summary.

## Assess and record a publication decision

Review the current manuscript and exact sources, reconcile prior submissions and related papers, and assess the strongest defensible version appropriate to the venue. Resolve material objections or state their effect on the claims. Distinguish written proof, finite computation, formal components, full formal statements, independent AI review and completed human expert review as described in the [research methodology](RESEARCH_METHODOLOGY.md).

A compiling project or a declaration count does not establish that the main scientific claim is formalized. Check theorem types, hypotheses, physical interpretation, dependency pins, axiom scope and the actual replay boundary. Incomplete formalization must remain explicit; publication readiness depends on the evidence supporting the stated claim and the venue's requirements. A narrower checked component must never certify a broader paper by implication.

Record the decision, date, responsible supervisor, work ID, exact manuscript/source version, intended venue, rationale, verification scope and remaining conditions. Record whether the work needs revision, remains on hold or is approved for the specified edition and venue. Reassess affected obligations when claims, manuscript bytes, evidence or venue change. Submission execution must match the recorded decision.

**Palomar and Hexagon are the preferred venues.** Before submitting, verify the venue's current scope, requirements, policies on prior publication and AI assistance, and the suitability of the proposed edition. The supervisor may select another suitable venue with a recorded reason. A venue preference, review score or successful upload does not guarantee novelty, acceptance or independent scientific validation.

## Preserve history, permissions and evidence

Preserve submitted manuscript bytes, source commits, proof targets, receipts and historical verification records. Keep `research/publications.json` append-only. Add new editions and observations without rewriting earlier evidence. Reconcile pending forms and existing submissions before creating another submission, and record a publication only after its existence is confirmed. Record later review or verification changes against the affected edition.

Keep private repository names, titles, branches, source and evidence in the authorized private catalogue. The public index must contain only material authorized for public disclosure. An inventory entry grants no new permission to release private research. Use any existing specific release authorization that covers the material; otherwise obtain the appropriate authorization before making it public. Preserve repository visibility, collaborators and access controls.

Follow the existing isolated-branch, reservation, review, backup and integration rules. Preserve upstream maintainer requirements for contributions to other projects. This policy adds no repeated user-confirmation step for work already authorized by Willy. Statements made in his name must remain within that authorization and accurately describe his role.
