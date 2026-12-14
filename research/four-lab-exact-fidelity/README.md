# Exact Bell fidelity for the coded four-laboratory sources

## Draft proof checkpoint; full verification pending

This isolated continuation of PR28 targets manuscript `codefidelity` and
`weightedf` in `research/observation-thresholds/observation.tex`. The candidate
proofs establish exact type-one decoder attainment and exact complementary-label
optima on the same actual source matrices, then compose them with the
verified four-laboratory observation threshold and matching dimensions.

The actual complete local computational-basis measurement and flag-controlled
phase correction are evaluated entry by entry. Their exact type-one Bell
overlap is `f_H = totalWeight H / card(Bits I)`. Existing partial-transpose
covers provide matching upper bounds over actual CP/TP/completely-PPT-preserving
channels on the same input spaces. With normalized nonnegative labels and
`b = falseMass p c`, the proposed exact values are

\[
F_+ = 1-b(1-f_H),\qquad F_- = f_H+b(1-f_H).
\]

The internally selected family has a proposed strict quantitative gap for
every `n >= 1`, including the case `n = 1` where earlier separate coarse bounds
were inconclusive. The finite erasure model is defined independently from a
literal uniform count; its value is identified with this actual decoder's
fidelity. This scalar identity does not assert an unproved equivalence of all
physical measurement records and conditional distributions.

## Current checking status

All seven current mathematical modules and the combined declaration audit
passed strict targeted development compilation. The audit reports 1,176 public
theorems, including 52 new statements and 1,124 inherited statements, and
inspects 2,760 imported project declarations. Only `propext`, `Classical.choice`
and `Quot.sound` occur in the reported theorem axiom lists. These development
checks reuse previously verified inherited objects; the complete clean source
rebuild, fresh kernel replay and raw-body audit remain pending. Independent
source reviews are retained under `reviews/`.

The shared local environment developed severe mapped-import paging pressure;
even import-only files timed out. Interrupted and timed-out runs are not
successful verification. The dedicated workflow checks this exact source in a
fresh hosted environment. No full verification receipt or completed result is
claimed by this checkpoint. The full strict rebuild, fresh kernel replay, raw
body audit and source-bound evidence are acceptance requirements below.

The first hosted attempt, run `49408220122` at source `cc9e633b5fc0b30f85490e019c7415caa6a5b348`,
passed its first 50 strict module builds and then rejected a redundant simp
argument in `ObservationExactCoreOptimum`. The redundant argument was removed;
the theorem and checking settings are unchanged. The original failed receipt,
specific error log, and artifact identity are retained under
`verification/failed-hosted-cc9e633/`. Later modules and replay were not reached
by that attempt. The repaired complete source requires another full check.

The second hosted attempt, run `49409545941` at source `b328bc1fcddda4a0af1f345a7981463701c19e74`,
passed 96 strict module builds, including the direct core optimum. The final
composition exposed two elaboration issues: a local real-cardinality
abbreviation and equivalent function-space cardinalities using different
enumeration instances. The next revision repairs those conversions while
preserving all statements. Its original failure evidence is retained under
`verification/failed-hosted-b328bc1/`. The audit imports are reordered to check
the remaining erasure calculation earlier; the full 100-module closure,
92 inherited source pins, and all strict gates are unchanged.

The third hosted attempt, run `49411678017` at source `35f02769bd67423d52fbed89f8e620245b431b33`,
strictly compiled the full conditional erasure algebra. Its averaging module
then exposed two tactic sequencing lints and an indicator rewrite affected by
two equivalent decision procedures for finite universal quantification. The
repaired proof evaluates both decisions by their true/false cases and states
the finite sum interchange explicitly. All statements and definitions are
preserved. The repaired profile passed local strict compilation after the
shared environment recovered. Original failure evidence is retained under
`verification/failed-hosted-35f0276/`.

## Acceptance

- Derive the actual decoder output and exact type-one Bell overlap.
- Prove exact labelled attainment and a universal matching upper bound, with
  zero-weight, normalization and finite type assumptions explicit.
- Connect the profile to the independent half-erasure calculation where
  implemented, preserving the actual-state bridge.
- Select code and labels internally for the final same-source threshold,
  geometry, exact operational values and dimension certificate.
- Strictly compile the full inherited/new closure, audit actual statements and
  proof bodies, freshly replay, independently review, and retain source-bound
  local and separate hosted evidence.

## Scope and coordination

Base: `7798edf53cd771b2f7e9a16eedace03331efe3b0`, completed PR28.
Branch: `formalize/2026-12-14-four-lab-exact-fidelity`.
The proof files, earlier evidence, manuscript, dependency pins, main, and the
registered-claims-only main proof queue remain unchanged. The new task/brief
and P1 issue12 carry this bounded continuation. The other specialists retain
repetition-types and Bell strong-converse work, as checked against their latest
chat handoffs and fetched public reservations.

The finite adaptive grammar and recursive local-integral converse class have
their existing precise meanings. This packet does not silently promote them
to a representation of every jointly measurable adaptive policy. Fixed-error
discrimination and later estimation claims remain separate.

Willy Nilsson directs and orchestrates. ChatGPT performs the mathematical and
technical work. The supervisor retains integration, scientific assessment,
publication readiness and external submission decisions.
