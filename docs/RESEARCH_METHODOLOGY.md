# AI-assisted research methodology

Willy Nilsson directs and orchestrates this research program. He selects questions and priorities, supplies resources, coordinates workstreams and authorizes actions. The contributing AI systems perform the mathematical and technical work recorded for each result: exploration, proofs, experiments, programming, formalization, review and writing. Credit ChatGPT, Codex, Claude Fable, Astra and other systems only where their actual contribution is documented. Do not imply that Willy personally checked or understood mathematics he has not verified.

## How the work develops

Research agents pursue scientific questions independently, read primary sources, construct arguments, test plausible counterexamples and record unsuccessful approaches. Shared summaries allow other workstreams to reuse methods or identify overlaps while preserving the original researchers' ownership. Proposed connections remain hypotheses until the relevant implication is established under explicit assumptions.

The formalization specialist concentrates on the central scientific claims and the definitions that give them their intended meaning. The specialist may build missing infrastructure, repair dependencies and challenge the underlying mathematics. A change to a theorem's hypotheses or scope must be disclosed and compared with the manuscript. A proof about supplied scalars or matrices needs a separate bridge when the scientific claim concerns an actual physical state, protocol, dynamical system or experiment.

The supervisor assesses significance, novelty, mathematical support, formal coverage, reproducibility, overlap and publication readiness. Decisions use the current source and manuscript, including unresolved objections. The [publication policy](PUBLICATION_POLICY.md) assigns responsibility for external submissions and explains how researchers hand off results.

## What the evidence establishes

Keep these categories separate in manuscripts, registries, release notes and public explanations. A work may have several categories with different scopes.

| Evidence | Meaning and scope to report |
| --- | --- |
| Written mathematical argument | An explicit argument for the stated theorem and assumptions. Identify its unformalized steps and known objections. |
| Finite computation or numerical experiment | Results from specified inputs, code, dependencies and parameters. State the tested range, precision and diagnostics; finite checks do not prove an unrestricted claim. |
| Formal component | Particular theorem statements checked in the named project. List the exact declarations and explain which parts of the manuscript they support. |
| Complete formal theorem | The actual stated claim and its required mathematical and operational connections are represented and checked. Report all assumptions, imported results and the exact theorem-to-manuscript correspondence. |
| Build, axiom audit and kernel replay | Record each check actually performed, its pinned source/toolchain, logs and import boundary. A fresh source rebuild against compiled imports differs from a fresh replay of the whole import closure. |
| Independent AI review | A separate AI review of specified sources and questions. Disclose its scope and findings; it is not human expert review. |
| Independent human expert review | Review completed by an identified qualified person or process for a specified edition. State what was reviewed and the actual outcome. |
| Observational or experimental validation | Evidence about the physical system from identified data, provenance, calibration and methods. A mathematical certificate conditional on those inputs does not establish their empirical validity. |

Keep conditional assumptions visible even when the proof uses only standard axioms. Counts of declarations, passing jobs or reviewed claim groups measure recorded activity; they are not percentages of scientific completeness. A venue's verification result applies to its checked statements and source, and must be described at that scope.

## Reproducibility and version identity

Preserve exact source commits, manuscript versions, dependency pins, commands, input provenance, output identities and completed verification receipts. Associate each conclusion with the source that was actually checked. If a later record-only commit preserves the tested proof and manuscript bytes, document that identity rather than claiming the new commit was independently rebuilt.

Record uncertainty and failed approaches where future researchers can find them. A session summary should state the actual result, assumptions, what changed, exact evidence, remaining gaps, useful connections and next action. Register new repositories and candidates through the [repository index](../research/repositories.json) and [publication register](PUBLICATION_REGISTER.md), retaining restricted material in the private catalogue.

Literature comparison supports a bounded assessment of originality. Report the sources searched and the precise addition or overlap found. Neither an unsuccessful search nor a completed formal proof guarantees novelty. Scientific acceptance, independent review and formal verification are distinct observations and should have separate records.

## Attribution in each publication

Adapt the contribution statement to the actual work and the venue's requirements. A suitable starting point is:

> Willy Nilsson directed and orchestrated the research. The AI systems identified in the contribution record performed the mathematical, computational, formalization and writing work described there. The verification and review record states what was checked, by whom or by which system, and at which source version.

Name the systems and tasks specifically when that information is available. Preserve collaborators' and upstream authors' credit. Record revisions transparently and retain the original submitted editions. Attribution, reproducibility and review disclosures should let a reader assess the work without inferring personal mathematical verification, broader formal coverage or external acceptance that has not occurred.
