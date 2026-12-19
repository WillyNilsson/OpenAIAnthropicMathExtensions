# Research queue and handoff

Checkpoint: 15 December 2026. This queue records unfinished work after the first investigation of the Alpöge–Anonymous–Claude collection. It is a continuation plan, not a list of results already obtained. The accompanying [claims ledger](data/claims_ledger.json) separates externally verified upstream theorems, locally checked conditional lemmas, written proofs, finite computations, and unproved bridges.

## Where the evidence currently stops

Andrew Sutherland reports independent kernel verification of all 41 published statements. This investigation checked archive provenance, indexed the corpus, inspected selected proof paths, and examined statement correspondence in the abc, ERH/Artin, and Skolem branches. It did **not** recompile the full original corpus or complete independent semantic audits of all 41 statements. A static import graph records imports; only inspected theorem applications justify the stronger claim of a used proof dependency.

The new Lean files check elementary downstream deductions with their upstream assumptions explicit. They have not yet been linked to the original proofs in one compiled environment. Written tensor-transfer and determinant arguments are not represented as fully Lean-checked results. Finite exact computations check implementations and examples; they do not prove asymptotic statements.

Attribution belongs with each mathematical component. Do not equate an original work product of this investigation with a historically new theorem. Compare the existing *Arithmetic tensor geometry* manuscript and the cited classical literature before making priority claims. Preserve links and hashes rather than redistributing original source without an applicable license.

## Priority 1 — Compress the complete finite tensor compiler into a human proof

**Question.** How does a hypothetical efficient crossing-tensor representation produce the bounded-magnitude, low-rank matrix that is impossible modulo integers?

**Starting point.** The source-level chain is located in [erh_audit.md](notes/erh_audit.md), with the abc usage in [abc_audit.md](notes/abc_audit.md). The universal finite self-specialization is in project-zeros `P/M46599.lean`, namespace `w357961.v810778.w545467`, lemma `w814154`. The rank obstruction is in `P/M48715.lean`; `P/M76981.lean` assembles the contradiction; `P/M91195.lean` proves the crossing statement from `P/M32970.lean`.

**Work.** Replace machine names with a mathematical dictionary of representation formats, routing maps, code bits, correction terms, rank budgets, magnitudes, and error parameters. Reconstruct every layer replacement and amplification estimate. Explain why the finite universal evaluator plus the diagonal identity term cannot be accommodated by the assumed simulation budget. Compare each component with the readable authors' framework.

**Completion gate.** A self-contained proof with exact quantifiers and a declaration-by-declaration map, including all parameter inequalities. The elementary determinant endpoint alone is insufficient. Finite self-specialization is a bounded construction, not an appeal to undecidability.

**Why first.** This is the best located common bottleneck behind apparently unrelated arithmetic and analytic conclusions. Understanding it could reveal a reusable method; that possibility is a research hypothesis, not a discovery claim.

## Priority 2 — Determine whether the bounded-real obstruction survives physically meaningful accuracy

**Question.** Can one obtain a useful obstruction with constant relative error or constant operational error, rather than an exponentially vanishing signal and still smaller entrywise error modulo integers?

**Starting point.** [bounded_real_cycle_transfer.md](notes/bounded_real_cycle_transfer.md) proves a written transfer from bounded real tables to signed dyadic tables. Its error budget is `4 L 2^(2N) B^3 2^(-r)`; its number of signed terms grows by at most `(r + ceil(log2 B) + 1)^4`. It retains the upstream infinitely-many-sizes quantifier and exponentially small accuracy.

**Work.** First formulate a precise candidate statement, including norm, normalization, allowed table magnitudes, external coefficients, and size quantifier. Trace exactly what is lost upon rescaling the target. Compare with the existing two-error results in *Arithmetic tensor geometry*. For any proposed physical application, compile the actual positive normalized states or protocols into the scalar cycle model while accounting for conjugation, success probabilities, and persistent unknown frames.

**Completion gate.** Either a proved quantitative bridge with every normalization and error conversion exposed, or a counterexample identifying a genuine obstruction. Retain the bounded-real theorem even if the stronger question fails.

**Current exclusion.** There is no established transfer to the user's four-laboratory programme, Bell-conversion fidelity, equality of Haar averages, or general quantum channels. A matching four-vertex graph is not such a transfer. Constant accuracy and an all-large-sizes conclusion are both unfinished.

## Priority 3 — Connect the original proofs to downstream Lean statements in one build

**Question.** Can the separately verified pieces be made into reproducible end-to-end typed implications?

**Starting point.** [EffectiveFermatCatalan.lean](lean/EffectiveFermatCatalan.lean) assumes `ExplicitABC`. [EffectiveCancellation.lean](extensions/EffectiveCancellation.lean) assumes a real cancellation inequality. Their receipts record successful compilation under Lean 4.35.0; the original archive uses Lean 4.34.1 with a different Mathlib revision.

**Work.** Prioritize the smallest adapter: instantiate `ExplicitABC` with the exact upstream abc theorem and perform a combined axiom audit. Next instantiate the moving-coefficient cancellation bound from the inspected number-field theorem, constructing effective constants and height-gap witnesses. Preserve strict inequalities and nonzero-coefficient conditions. Port only what is required; do not silently substitute definitions because their names resemble one another.

**Completion gate.** Pinned toolchains and source versions, a clean build of each combined dependency closure, exact theorem types, and axiom reports for the final conclusions. A successful current receipt for a conditional lemma is not a receipt for its upstream premise.

**Later step.** Formalize the explicit interfaces needed by the external ERH consequences. The published random-matrix and mixing theorems are currently composed mathematically, not in this package's Lean environment.

## Priority 4 — Complete independent semantic audits of all 41 statements

**Question.** Which published targets exactly match their usual mathematical names, and where do effectiveness, ambient field, finiteness, simplicity, or exceptional-set conditions change the conclusion?

**Starting point.** [statement_catalog.json](data/statement_catalog.json), [corpus_summary.json](data/corpus_summary.json), the compressed source index, and the existing branch notes. The catalog is an entry point; it is not itself a semantic certification.

**Work.** For each target, record the fully expanded mathematical statement, source definitions, terminal proof, external conjecture formulation, quantifier order, parameter dependence, and every excluded case. Check potential vacuity and totalized-function issues. Inspect actual theorem invocations where a common engine is claimed. Preserve distinctions such as simple-recurrence Positivity versus unrestricted zero decision.

**Completion gate.** A claim-by-claim audit matrix with reproducible source locations, independently stated comparison targets, and an explicit unresolved column. Do not infer completion from Sutherland's proof-term acceptance: formal correctness and intended meaning are distinct questions.

## Priority 5 — Find structural improvements to the effective constants

**Question.** Which losses are intrinsic and which arise from a general-purpose compiler or deliberately loose estimates?

**Starting point.** The abc notes derive `z^r <= T3(582)^1764` through the published inequality and the sharper written auxiliary-theorem consequence `z^r <= T3(582)`. The symbolic bound tool compares parameter choices without constructing towers. The Skolem notes identify the successive height, torsion, and cutoff estimates.

**Work.** Track losses before optimizing a terminal arithmetic expression. Isolate restricted signatures, fields, recurrence orders, or spectral configurations for which the general machinery can be bypassed. Separate an improved asymptotic theorem from an implementable bound. For Skolem, retain singular-root removal and polynomial coefficients rather than optimizing only the simple case.

**Completion gate.** A rigorously smaller bound with a dependency map showing why each improvement is permitted; practical claims require an actual resource estimate.

**Current exclusion.** An explicit finite Fermat–Catalan value bound is not a completed search, a list of all solutions, or a proof of Beal. Base-one exponent repetitions also prevent careless replacement of finitely many power-value triples by finitely many exponent sextuples.

## Priority 6 — Separate exact Anderson sampling from stable recovery

**Question.** Under what extra sampling or disorder assumptions can the exact nonvanishing-minor result give a usable lower singular-value bound?

**Starting point.** [erh_downstream_consequences.md](notes/erh_downstream_consequences.md) records the existing ERH-conditional Anderson theorem and its exact-support uncertainty consequence. All square minors nonzero implies unique recovery of a state supported on at most k eigenmodes from amplitudes at any 2k sites. This full-spark deduction is standard and already appears in graph-signal literature.

**Work.** Study quantitative smallest singular values of selected eigenvector submatrices. Specify which site selections and which spectral supports are covered. Incorporate localization rather than assuming it harmless: nonzero tails can be exponentially small. If experiments are later run, use certified enclosures or exact algebraic tests when deciding zero versus nonzero.

**Completion gate.** A theorem with explicit noise amplification or a sharp impossibility statement for unrestricted sampling. Identify the observation model: complex amplitudes, intensities, and noisy measurements are different problems.

**Current exclusion.** Exact uniqueness supplies neither stable recovery nor an efficient reconstruction algorithm. No claim about laboratory feasibility is established.

## Priority 7 — Turn the affine-orbit reduction into useful problem-specific interfaces

**Question.** Which concrete verification, stochastic-process, or finite-dimensional dynamics questions benefit from the now available zero-set computation?

**Starting point.** [orbit_to_recurrence.py](extensions/orbit_to_recurrence.py) compiles rational affine dynamics with polynomial equality observations into integer recurrences. Exact certificates handle rational denominators, singular systems, and nontrivial Jordan behavior. Its five examples are implementation checks, not a practical implementation of the enormous general Skolem bound.

**Work.** Choose explicit applications whose data and target predicates really fit the reduction. Expose dimension growth `binomial(m+d,d)`, denominator growth, and recurrence order. Prefer invariant subspaces and exact Krylov reductions when they reduce the instance. Integrate a zero-set oracle or specialized solver with explicit provenance and termination guarantees. Retain the automatic-selector corollary as a separate finite-control extension.

**Completion gate.** A fully specified input class, a correct reduction, and honest resource bounds or a useful solved instance. Distinguish exact equality from sign or threshold questions.

**Current exclusion.** This does not decide unrestricted Positivity, arbitrary switched matrix products, arbitrary nonlinear dynamics, continuous time, general real-input systems, or mixed-state separability. Direct unitary cases may already be decidable by spectral simplicity; establish what the new theorem actually adds.

## Failed approaches and limits to retain

| Attempt or tempting inference | What blocks it | What survives |
|---|---|---|
| Replace an effectively supplied sublinearity modulus by the qualitative promise H(n)=o(n) | A coefficient program can create one cancellation precisely at its unique halting step. Each individual finite-spike sequence has a computable modulus, but no modulus can be uniformly extracted from all such programs. | The criterion with an explicitly supplied computable modulus, and the explicit square-root/logarithm envelope. |
| Remove magnitude control from the modular rank bound | The rank-one matrix with rows (1/q,M) and (1/(q^2 M),1/q) approaches I/q modulo integers as M grows. | Magnitude-sensitive determinant bounds. This counterexample does not by itself refute every possible unbounded tensor statement. |
| Present Green93 as first made unconditional by the December collection | Kogler's September/October 2026 paper already proves the binary irreducibility asymptotic; the pinned conjecture catalog records it. | An alternate implication through ERH, broader coefficient/Galois conclusions, and the precise bridge audit. |
| Treat effective Fermat–Catalan finiteness as a resolution of Beal | A huge finite upper bound does not establish that the relevant finite set is empty; no such exhaustive search was carried out. | Explicit checked bounds on power-value triples and a route for future structural improvements. |

## Handoff conventions

Use the original MIT archive and recorded hashes as the upstream authority; a mirror is a locator. The temporary extracted source tree is not a durable deliverable. Reacquire from the recorded URLs if necessary, subject to licensing. New notes, independently written code, certificates, and declaration locators are the reusable artifacts.

When updating a claim, keep both its mathematical status and its verification scope. A result can be mathematically conditional, locally kernel-checked, and historically classical at the same time. Record unsuccessful approaches and counterexamples rather than deleting them. Promote a conjectural bridge only after its complete statement and proof are available.

