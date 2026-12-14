# Omega editorial review — 2026-12-14

## Result and provenance

This pass corrects a remainder claim in `notes/coherent.tex` and a proof
reference in `notes/dispersion.tex`, and makes their local hypotheses explicit.
It also checks which earlier assistance results moved into the new graph
manuscript and reads the new formal theorem statements against their claimed
scope. The mathematical estimates and constants are unchanged.

The inspected integration base is
`0ebc61d774cc6a33b6d4f05f2b6eda59a9ea2218`, incorporating current main
`7749116fb2681a678a2aa9b94f3b15c6093e0049`. Work was isolated on
`supervisor/omega-editorial-2026-12-14`. Only the two note bodies and this
report are changed by this pass. Generated papers, submission metadata,
the registry and other threads' working files belong to the coordinating
integration step.

This is an AI editorial and mathematical inspection by ChatGPT/Codex under
Willy Nilsson's research direction and orchestration. It is not independent
human expert review. Reading a Lean theorem and its definitions establishes
what that statement says; the integration build and axiom audit must establish
that the exact resulting revision checks.

## Corrections made

| Location | Finding | Correction and mathematical basis |
| --- | --- | --- |
| `coherent.tex`, abstract | The abstract promised a bounded remainder without the parameter restriction needed by Theorem `cost`. | State the proved remainder `O(1 + log K_N)` and identify `K_N = 1` for the complex model and integral approximants. Rational approximants use the arithmetic factor defined in the paper. |
| `coherent.tex`, Theorem `cost` | The error term can hide the logarithmic coefficient if `log K_N` is of logarithmic order. | State that bounded `K_N` gives a bounded remainder, and that `log K_N = o(log N)` suffices to identify the displayed logarithmic coefficient. These are direct consequences of the existing estimate. |
| `coherent.tex`, Corollary `coherent` (Flat costs) | The proof invokes `K = 1`, which requires the integral approximation regime. A reader should not have to infer this from the phrase integer approximation. | State integral `Z`, equivalently the choice `a = 1`, and score in `(0,1]`. An arbitrary common modulus `M >= 2` remains permitted. |
| `coherent.tex`, Corollary `geometry` | The Gaussian minimum and the local continuity argument are for an interior target score. | State a fixed `0 < eta < 1` locally. The separately proved flat-spectrum result still includes score one. |
| `dispersion.tex`, final paragraph of “Solving the information constraint” | The proof of the four-row fixed-information theorem cited `thm:curve`. Its error is not small enough to certify the displayed inverse-logarithmic coefficient. | Cite `refined`, the Fixed-capacity correction theorem. It already gives the required coefficient and `O(L^-2)` error, uniformly over a range containing every fixed positive capacity for large dimension. |
| `dispersion.tex`, abstract | The abbreviated quantum statement could be read as a claim about a different notion of channel capacity. | Specify classical inputs, quantum outputs and Holevo capacity, matching the definitions in Section 1. |
| `dispersion.tex`, abstract | The largest variance-gap statement is asymptotic in dimension, as Corollary `cor:gap` specifies. | Say “the asymptotic size of the largest variance gap.” |

The first and fifth entries are substantive errors in how an established
result was stated or invoked. The remaining entries make already intended
scope explicit. None supplies a new proof of an unproved extension.

## External review evidence

Both public reviews below concern version 1 at the frozen source commit
`5d2521771bb4a36ae4b5aceb680910d4787dc94b` in
[`math-extensions-certxiv-2026-12-13`](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-13/tree/5d2521771bb4a36ae4b5aceb680910d4787dc94b).
The relevant source statements were independently confirmed to remain in
the integration base before editing.

| Public record | Review timestamp (UTC) | Review system | Relevant criticism |
| --- | --- | --- | --- |
| [certXiv:2612.00078 v1](https://certxiv.org/abs/certxiv:2612.00078v1), [public API](https://certxiv.org/api/v1/papers/certxiv:2612.00078) | 2026-12-13 22:19:44 | gpt-6.2-astra, repository reading | The general arithmetic error is `O(1 + log K_N)`, so bounded error needs a regime. Integral `Z` and the spatial score's interior restriction should be explicit. |
| [certXiv:2612.00076 v1](https://certxiv.org/abs/certxiv:2612.00076v1), [public API](https://certxiv.org/api/v1/papers/certxiv:2612.00076) | 2026-12-13 22:21:40 | gpt-6.2-astra, codex-cli repository reading | The closing proof needs the earlier Fixed-capacity correction theorem, not the coarser Uniform classical law. |

The public composite scores were 69 and 73 respectively. They are AI
editorial evaluations, not theorem certificates or human acceptance.
Their source-mapping criticisms and the separate venue kernel replay must
also remain distinct: a successful Lean replay does not repair an unrelated
declaration attached to a paper's structured claim. The coordinator's
claim-map work addresses that separate issue.

The public JSON snapshots used for the survey had SHA-256 digests:

- 00078: `b4f81f02dfeb264c27839e4eb3e4e6a59b034ccd9f3e7a9c94cbab1462988f7e`.
- 00076: `ea4097c7450f434e1fd2a6bccb55ddb75d5ed93911ea1405b76000ed0b6443f4`.

These are receipts for the surveyed public records; later live API values
may differ. Private author correspondence was not used in this report.

## Graph and assistance: formal scope at the integration base

The new graph manuscript's formal claim is substantially stronger than
the old finite-flow diagnostics, but its boundary is still specific.

| Result | What the source formally states | What remains a written dependency |
| --- | --- | --- |
| `StarFactor.diagonal_assistance` | For every nonnegative probability table on a finite nonempty square, one real number is both the greatest finite ensemble score and the least row/column price cost. Both use natural logarithms. | Identification with the full physical entanglement-of-assistance definition uses finite-dimensional Schmidt representation, padding of unequal alphabets and the measurement interpretation. |
| `StarMeasure.scores` and `certificate` | Every ensemble branch has normalized complex Schmidt coefficients and orthonormal local families. The weighted density matrix must agree at **every** entry, including off-diagonal entries. The signed-permutation construction attains the upper bound. | Completeness of an explicitly represented physical helper instrument is not the definition of `scores`; that operational construction is written in the manuscript. |
| `StarEntropy.ensemble_upper` | The upper bound applies to finite Schmidt-coordinate ensembles using only their mean diagonal, so it also supports the nondiagonal-state upper-bound argument. | A general density matrix and its physical decompositions are not a separate formal quantum-state API in these modules. |
| `StarExamples.all_qubits`, `two_copies`, `product_law` | The two-qubit probability-table expression, the radical two-copy value and the table identity are formal statements. | Comparison with the notation and claims of the 1998 publication is a source comparison. Historical priority is a literature question. |
| `EdgeLaw.contrast` | For every positive integer tensor power, the first table has feasible fraction at least `1/2`; the other two largest feasible fractions are exactly `2^-n` and zero. These are classical flow predicates. | The full `z_n` expression, the finite Hellinger optimum, the fidelity limits and the conversion from flows to adaptive-LOCC optima are written. |
| `CutStep.one_helper` in the assistance manuscript | A bound for families of complex rectangular slices with total squared norm at most one per cut. | Showing that these slices arise from the same physical state, building the physical measurement and composing separate local helpers are operational dependencies. |

This assessment comes from the actual definitions of `StarMeasure.scores`,
`StarFactor.prices`, `EdgeLaw.Supply` and `EdgeLaw.feasible`, not declaration
names alone. In particular, the density condition in `scores` is not merely
a condition on diagonal probabilities. Its conjugate index convention is
equivalent for the target diagonal density matrix.

The corresponding paragraphs in `notes/graph.tex` (“Formal statement and
scope” and “Checks”) and `notes/assistance.tex` (“Checks and limitations”)
state these limitations. The inspected registry entries classify the
operational graph rate, fidelity, exponent and fusion results as written.
No additional semantic overclaim was found in these statements during this
bounded inspection. That is not a full audit of all new graph results.

The most useful next formal work is to close these interfaces: Schmidt
representation and padding, a complete helper instrument with its branch
states, and the identification and composition of physical cut slices.
Extra scalar lemmas alone would leave the operational conclusion dependent
on the same written steps. The coordinator is integrating separately owned
formal work; this report describes the base before that integration.

## The earlier finite assessment transfers to the moved source

The previous [focused assessment](../assistance/ASSESSMENT.md),
[independent checker](../assistance/check.py) and
[exact results](../assistance/results.json) inspect old main
`eb1facf817a080494f8f3664497a9b78714f9cf0`.
An automated text comparison from each theorem label through the end of
its proof gives:

| Result | Old assistance location | Current graph location | Change |
| --- | --- | --- | --- |
| `pairlaw` | label at line 477 | label at line 750 | Theorem and proof are byte-identical. |
| `fullproduct` | label at line 559 | label at line 832 | Corollary and proof are byte-identical. |
| `samegraph` | label at line 610 | label at line 1127 | One explanatory phrase was added: the row-by-row Cauchy–Schwarz step uses exactly `K` rows. The formulas and argument are otherwise identical. |

The antecedent `common` now has its own proof in the graph manuscript.
Its adjoint-vector construction gives norm at most one, root-fidelity
overlap with the input, and overlap at most `1/sqrt(K)` with any unit
product vector across a terminal-separating cut. The reason is the
separability of the terminal output on such a product input. This is the
property used by `pairlaw` and was checked again in the new location.

Thus the earlier finite verification continues to support these moved
claims: exact successes `(2/3, 1/2, 0)` at one copy, `(4/7, 1/4, 0)` at
two copies and `(32/51, 1/8, 0)` at three copies, together with certified
one-copy squared-fidelity intervals. It does not by itself verify the new
graph entropy identity, the separate-helper reliable-rate theorem, the
unbounded rate gap or growing-block asymptotics.

The error criteria remain distinct. The finite success probability `P_K`
is publicly heralded exact success; `F_K` is unconditional **squared**
fidelity. For the three graphs at the full-row demand `K = 8^n` with one
helper, the limiting squared fidelities are `1/2`, `4/9` and `1/4`.
Those critical-demand limits are not the new reliable-rate comparison
for a growing collection of separate helpers. The earlier assessment's
statement that its checked example is not a first-order-rate separation
describes that earlier scope; the new graph manuscript proves a separate
rate result under a different helper arrangement.

## Literature and open review issues

The [1998 primary source](https://arxiv.org/html/quant-ph/9803033v1)
was inspected directly. Its Eq. (20) gives the diagonal two-qubit lower
bound and reports numerical evidence for equality. It already proves
the one-copy value `2/3` for the uniform three-cell state. Appendix A
constructs the two-copy ensemble giving approximately `1.5506` and reports
numerical evidence for optimality. Current `graph.tex` correctly
distinguishes these facts. This source comparison does **not** establish
that a later proof is absent from the literature. Preserve the current
reading record's refusal to claim historical first solution until that
search is completed.

Several review requests remain substantive but are not automatic grounds
for changing a theorem:

1. **Coherent-tensor literature and definitions.** Give the one-cut
   fixed-length source-coding baseline a precise citation and state the
   lifted-operator commutation condition explicitly. These improve the
   comparison and originality argument; the present inspection did not
   find a counterexample to the structured rectangle theorem. The general
   pure-state logarithmic correction remains outside its scope.
2. **Dispersion literature.** Compare the symmetric construction with
   Sakai–Iwata's uniformly focusing channel results, and connect the
   zero-variance support equations with fractional packing/covering and
   zero-dispersion channel theory. These need primary-source comparison
   before a novelty claim is strengthened. The quantum result concerns
   fixed Holevo capacity, and mixed/joint analogues at growing capacity
   remain open in the manuscript.
3. **Formal coverage.** The coherent common-loss and scalar/minor results
   do not formalize the sampling reduction, tree truncation or Gaussian
   expansion. Dispersion's finite bounds and critical-point results do
   not formalize its sharp asymptotic, projection or optimization proofs.
   Keep those distinctions in any regenerated metadata and venue update.
4. **Review coverage.** The graph reading record distinguishes proof-sketch
   readings from later Lean additions. The earlier assistance assessment
   and this mapping check must not be relabeled as a full review of the
   new graph manuscript. Independent expert reading of the operational
   interfaces and the later literature remains a priority.

## Validation and integration

Validation for this patch is limited to the changed claims: the two
remainder regimes were checked against the existing theorem and proof,
the corrected dispersion label resolves to the theorem with the required
error order, and local TeX references and patch whitespace were checked.
No proof constants, optimizers, diagnostics or formal declarations were
modified. The earlier independent finite computations were not rerun merely
because identical proofs moved files.

The coordinator must regenerate the papers and paper metadata once after
integrating this commit and the formal work, then record the build and
axiom-audit results for that exact integrated commit. This patch makes no
venue submission, score-improvement or human-acceptance claim.
