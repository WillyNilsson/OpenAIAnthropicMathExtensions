# Fixed-query proof log

Work in progress · 2026-12-15T16:53:41Z

5 new Lean modules compiled with warnings treated as errors. The axiom audit found 36 public theorems and lemmas. Fresh kernel replay has passed through module 1.

Lean attempts with diagnostics sent back for repair or retained locally: 2. The 162 source modules and umbrella build unit are outside these new theorem counts.

The titles below describe the intended use of each increment. Read the [exported types](theorems.json) for what Lean actually establishes. The full article, algorithmic bounds and priority remain separate questions.

## Checked increments

- [Astra0001](Extensions/Astra0001.lean) · From uniform Π₂ tables and recurrent states to coded TTInf
- [Astra0002](Extensions/Astra0002.lean) · OrderedRuns  oldest-first merging and persistent ranks
- [Astra0003](Extensions/Astra0003.lean) · Ordered histories  single-mark tracking and bounded persistent ranks
- [Astra0004](Extensions/Astra0004.lean) · Ordered Muller acceptance by finite recurrent event vectors
- [Astra0005](Extensions/Astra0005.lean) · Joint computability of ordered Muller projection and its TTInf reduction

## Research leads

These are unreviewed API outputs. Check the original references, versions and assumptions before using them.

- [Earlier results on ordered words and sparse predicates](notes/literature-0.txt)
- [One varying coefficient and uniqueness](notes/literature-1.txt)
- [Mathematical challenge 0003   Ordered histories with bounded eventual width  a direct route to TTInf](notes/challenge-0003.txt)

## Handoff

Start with the most recent checked source. The first module relates the encoded nonadaptive questions to a uniform table of arithmetical predicates. It leaves the construction of such a table for all sentences as a further obligation.

The latest proposed step is reproduced as a working suggestion.

    OrderedHistoryComp.lean: derive history computability from transitions and births using computable duplicate-free folds. OrderedWidth.lean: prove closure of eventual width under projection via chronological lists of child merger classes.
