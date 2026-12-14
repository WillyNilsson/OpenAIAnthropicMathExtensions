# Exact attained Bell optima for the four-laboratory sources

**The complete packet passed strict source compilation, fresh kernel replay,
declaration/type auditing and direct stored-proof-body auditing both locally
and in a separate GitHub runner.** The frozen mathematical/checker source is
`4e405bbbfcf61368220246660906c034b6d247d0`, tree `a09b30cc3571520034329ccefea27bc2a16aa5ee`.
The [completed-run comparison](verification/completed-run-comparison.json)
authenticates all 108 protected inputs and byte-identical theorem inventories.
The [independent completed-evidence review](reviews/completed-evidence-independent-review.md)
checks the original records and their scope. This is a completed formalization
of the bounded claims below; supervisor integration and publication decisions
remain separate.

## Scientific result

The actual complete local decoder is evaluated entry by entry on the coded
quantum sources. For an arbitrary finite binary matrix \(H\), set

\[
d=2^{|I|},\qquad
f_H=\frac1d\sum_{u\in\mathbb F_2^I}2^{-\operatorname{wt}(H^{\mathsf T}u)}.
\]

The unlabelled cores have exact attained full-Bell fidelities \(1\) and
\(f_H\). With nonnegative normalized complementary labels and false-label
mass \(b\), the exact values of the actual labelled sources are

\[
F_+=1-b(1-f_H),\qquad F_-=f_H+b(1-f_H).
\]

The concrete four-laboratory decoder attains these values. Every actual
CP/TP/completely-PPT-preserving channel on the stated grouped cut obeys the
matching bound. The Lean statements give attained maxima for the defined
finite local grammar, finite-depth recursive integral class and PPT class.
They include all finite \(H\), without full-rank or nonempty-index premises.
The general unnormalized weighted result is a homogeneous operator statement;
the normalized wrappers describe density matrices and physical fidelities.

`Extensions.ObservationExactFourLab.exists_fourLab_exact_fidelity` internally
chooses one code and label family for every \(n\ge1\), \(k\ge3\). The same
actual source pair retains positivity, unit trace, equal spectra, all proper
marginal equalities, the persistent-frame observation threshold and matching
construction dimensions. Its exact operational values satisfy

\[
F_+-F_-\ge
\left(1-\frac2{d^2}\right)
\left(1-\frac{1+(81/128)^n}{d}\right)>0,
\qquad d=2^n.
\]

At \(n=1\), this general bound specializes arithmetically to \(47/512\).
The exact common dependence on \(b\) and \(f_H\) yields a stronger conclusion
than the earlier separate coarse bounds, which did not certify strict
separation at that size. This is not a claim of scientific novelty.

The packet also defines the finite uniform half-erasure experiment directly
and proves its rank-average value equals \(f_H\) and the quantum decoder
overlap. It establishes equality of these scalar operational values; a full
joint measurement-record equivalence is outside this result.

## Verification evidence

| Completed check | Local run | Separate hosted run |
| --- | --- | --- |
| Strict rebuild of all 100 project modules | Passed, 457.372 s | Passed, 235.013 s |
| Fresh imported-proof kernel replay | Passed, 816.474 s | Passed, 443.552 s |
| Direct stored-type/body audit | Passed, 131.109 s | Passed, 71.506 s |

Both runs report 1,176 exact public theorem records: 52 new and 1,124 inherited.
The declaration audit inspects 2,760 imported project declarations. The raw
audit traverses 2,756 project roots and 62,141 reachable declarations, finding
only `propext`, `Classical.choice` and `Quot.sound`, with no reachable unsafe or
partial declaration. Counts identify the checked inventory; they do not measure
whole-manuscript completeness.

The 92 inherited modules are authenticated against their original source
commits in [UPSTREAM.json](UPSTREAM.json). Lean 4.33.1, the pinned Mathlib commit
and all nine dependency revisions remain unchanged. The fresh replay uses a
separate process with the same Lean kernel implementation. Compiled dependency
caches are used and are not authenticated by rebuilding every dependency from
source. This record does not claim an independently implemented verifier or
human expert review.

- [Claims and exact compiled theorem types](claims.json)
- [Explicit printed definitions and signatures](verification/EXPLICIT_STATEMENTS.md)
- [Original local evidence and source binding](verification/local-evidence/source-binding.json)
- [Original hosted evidence and source binding](verification/hosted-source-binding.json)
- [Hosted verification run 49414464028](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49414464028)
- [All three completed source-workflow results](verification/source-workflow-results.json)
- [Independent semantic, infrastructure and evidence reviews](reviews/)

Original receipts are preserved verbatim, including the main runner's null
`proof_source_commit` field. Separate binding reports connect their recorded
input hashes to the frozen source. The hosted checkout is synthetic merge
`91994bf81d43aaf387647d5444a2ce447e9baa42`, whose complete tree equals the
frozen proof tree. Evidence and documentation children do not change the
108 protected mathematical/checker inputs.

Three earlier failed hosted attempts and the timed-out local import diagnostics
remain under `verification/failed-hosted-*` and
`verification/local-import-diagnostics/`. They are retained as failures;
only the completed source above supplies the successful verification claim.

## Manuscript mapping, reproduction and coordination

[CLAIM_MAP.md](CLAIM_MAP.md) gives exact assumptions and declaration mappings.
[HANDOFF.md](HANDOFF.md) explains the physical interpretation, integration
history and standalone reproduction commands. [MANUSCRIPT_REFERENCE.json](MANUSCRIPT_REFERENCE.json)
records the exact manuscript at research source
`ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3` and its byte hash.

PR32 is stacked on completed PR28 head
`7798edf53cd771b2f7e9a16eedace03331efe3b0`. The supervisor has integrated the
predecessor work through PR26 into main via preserved ancestry; PR28 and PR32
remain separate integration decisions. The final coordination observation
found no overlapping exact-fidelity work. The other specialists retain
repetition/entropy and Bell-converse/logarithmic-potential work.

The task and brief carry this bounded result. The registered-claims-only main
proof queue, prior proof/evidence packets and manuscript bytes are preserved.
Unrestricted measurable-policy representation, fixed-error discrimination,
later estimation results and unrestricted quantum dimension optimality remain
separate questions. The inherited universal physical label lower bound retains
its complementary-construction and `k >= 5` scope, including nonempty terminal
bits, full row rank, positive normalized labels, bounded false-label mass and
the stated observation-blindness hypothesis. In that generic lower bound the
false-label mass is at most \(\delta\), with \(0<\delta\le1/4\).
The constructed-family theorem
selects and proves its own required properties internally.

Willy Nilsson directs and orchestrates. ChatGPT performed the mathematical and
technical work. The supervisor retains integration, scientific assessment,
publication readiness and external submission decisions.
