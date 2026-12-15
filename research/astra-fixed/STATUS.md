# Fixed-query proof log

Work in progress · 2026-12-15T17:20:54Z

15 new Lean modules compiled with warnings treated as errors. The axiom audit found 128 public theorems and lemmas. Fresh kernel replay has passed through module 1.

Lean attempts with diagnostics sent back for repair or retained locally: 8. The 162 source modules and umbrella build unit are outside these new theorem counts.

The titles below describe the intended use of each increment. Read the [exported types](theorems.json) for what Lean actually establishes. The full article, algorithmic bounds and priority remain separate questions.

## Checked increments

- [Astra0001](Extensions/Astra0001.lean) · From uniform Π₂ tables and recurrent states to coded TTInf
- [Astra0002](Extensions/Astra0002.lean) · OrderedRuns  oldest-first merging and persistent ranks
- [Astra0003](Extensions/Astra0003.lean) · Ordered histories  single-mark tracking and bounded persistent ranks
- [Astra0004](Extensions/Astra0004.lean) · Ordered Muller acceptance by finite recurrent event vectors
- [Astra0005](Extensions/Astra0005.lean) · Joint computability of ordered Muller projection and its TTInf reduction
- [Astra0006](Extensions/Astra0006.lean) · Computable ordered histories from transitions and births
- [Astra0007](Extensions/Astra0007.lean) · Effective capacity closure for ordered existential projection
- [Astra0008](Extensions/Astra0008.lean) · Ordered marked readers and existential projection
- [Astra0009](Extensions/Astra0009.lean) · Product capacity and Boolean operations on ordered readers
- [Astra0010](Extensions/Astra0010.lean) · Total state recoding and uniform ordered-reader acceptance
- [Astra0011](Extensions/Astra0011.lean) · Joint effectiveness of ordered conjunction and existential projection
- [Astra0012](Extensions/Astra0012.lean) · Uniform program representation and bounded simulation of ordered readers
- [Astra0013](Extensions/Astra0013.lean) · Finite computable child demands for ordered existential projection
- [Astra0014](Extensions/Astra0014.lean) · Total program specialization for ordered existential projection
- [Astra0015](Extensions/Astra0015.lean) · Total program specialization for ordered Boolean operations

## Research leads

These are unreviewed API outputs. Check the original references, versions and assumptions before using them.

- [Earlier results on ordered words and sparse predicates](notes/literature-0.txt)
- [One varying coefficient and uniqueness](notes/literature-1.txt)
- [Mathematical challenge 0003   Ordered histories with bounded eventual width  a direct route to TTInf](notes/challenge-0003.txt)
- [Compilers under finite fibre promises](notes/literature-2.txt)
- [Complexity of sparse matrix solvers](notes/literature-3.txt)
- [Mathematical challenge 0017   First-witness growth at almost every solvable coefficient](notes/challenge-0017.txt)
- [Recurrences and effective separation](notes/literature-4.txt)

## Handoff

Start with the most recent checked source. The first module relates the encoded nonadaptive questions to a uniform table of arithmetical predicates. It leaves the construction of such a table for all sentences as a further obligation.

The latest proposed step is reproduced as a working suggestion.

    OrderedSyntax.lean: iterate all three transformers by computable course-of-values recursion on codes. For arithmetic atoms consider bypassing block projection: at index t store the floor of the partial signed sum divided by B^t; update by floor((q + coefficient*t)/B). After marks stop every finite set of states collapses into {-1,0}, giving capacity two.
