# Verification record and exact limits

## Current formal verification status

The current library, including `ClassicalInteraction`, has passed the full
build, a strict recursive axiom audit of **13 public endpoints**, and a new
fresh kernel replay. It pins Lean **4.33.1**, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

| Check | Completed result | Evidence |
|---|---|---|
| Full library compilation | Exit code 0; the build includes the actual-table and normalized-Gibbs module | [Build output](results/lean-build.txt), [execution record](results/lean-build-execution.json) |
| New compiled axiom audit | Exit code 0; all 13 declared endpoints present; only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` occur | [Actual audit](results/lean-audit.txt), [validated endpoints](results/lean-audit-validation.json), [execution record](results/lean-audit-execution.json) |
| New fresh kernel replay | Exit code 0 in **1,451.908 seconds**; current root module and all imports reconstructed from an empty environment | [Execution record](results/lean-kernel-execution.json), [source-hashed replay receipt](results/lean-kernel-receipt.json) |
| Source and dependency identity | All eight shared proof/configuration files match the successful build and staged replay; installed Mathlib matches the locked manifest | [Integrated formal receipt](results/formal-receipt.json), [original staging comparison](results/staged-source-match.json) |

The compiler checked the local proof terms. No `sorry`, `admit`, or new
axioms occur in the local Lean sources. The actual version output is
[recorded separately](results/lean-version.txt). The empty
[kernel output file](results/lean-kernel.txt) is the checker's actual output;
its execution receipt records successful completion. The replay uses the
**same Lean kernel**, not an independently implemented verifier.

### Audited finite scalar and tail results

The following five declarations have namespace `FluctuationExtensions`.

| Declaration | What it proves |
|---|---|
| `finite_tail_bound` | Squared-tail transfer retaining the actual exponential remainder mean |
| `finite_tail_mean_bound` | The same bound in terms of the mean when normalized weights have Laplace mass at most one |
| `scalar_linear_remainder` | The global pointwise inequality \(u^2\le(2+u_+)(e^{-u}-1+u)\) |
| `third_moment_remainder_bound` | \(Q\le2d+\sqrt{dM_3}\) for arbitrary finite nonnegative weights |
| `third_moment_mean_bound` | \(Q\le2I+\sqrt{IM_3}\) for normalized finite laws with Laplace mass at most one |

The third-moment theorem does not assume a spectral endpoint, strictly
positive weights, positive information mean, or a bounded dimension. It does
assume finite support. Its variance consequence follows by subtracting the
squared mean using the included formal variance identity. The scalar
coefficient proof in
[Scalar.lean](formal/FluctuationExtensions/Scalar.lean) records the earlier
research source it adapts.

### Audited actual-table and classical Gibbs results

The following eight declarations have namespace
`FluctuationExtensions.ClassicalInteraction` and are proved in
[ClassicalInteraction.lean](formal/FluctuationExtensions/ClassicalInteraction.lean).

| Declaration | What it proves |
|---|---|
| `reciprocal_likelihood_average` | The reciprocal of the actual marginal likelihood ratio equals a weighted average of inverse rectangular odds ratios |
| `information_abs_le_of_log_rectangles` | Bounds on rectangular log odds imply both endpoints of the actual conditional-information variable |
| `laplace_mass` | Exact exponential normalization from the actual table and its marginals |
| `conditional_second_moment_bound` | \(Q\le\kappa(\Gamma)I\) for a normalized, strictly positive finite joint table with bounded conditional rectangular log odds |
| `conditional_variance_bound` | The corresponding centered bound \(V\le\kappa(\Gamma)I-I^2\) |
| `gibbsDistribution_normalized` | Normalization of the defined finite Gibbs distribution |
| `gibbs_log_rectangle` | Exact cancellation of the partition function and the local background fields in rectangular log odds |
| `gibbs_bounds_of_interaction_width` | For the actual normalized Gibbs distribution, an interaction interval with \(\lvert\beta\rvert\) times its width at most \(\delta\) yields \(Q\le\kappa(2\delta)I\) and \(V\le\kappa(2\delta)I-I^2\) |

These proofs construct the marginals, likelihood ratios, normalization and
moments from the finite probability table. The Gibbs theorem allows arbitrary
local background fields. The information-variable endpoints follow from the
table and rectangular-odds hypotheses. The uniform optimality construction
and its limit remain written proofs.

[tools/check_audit.py](tools/check_audit.py) compares the actual audit with
every declaration marked `lean_verified` in [claims.json](claims.json); it
fails on a missing or additional name or an unapproved axiom. Both that claim
list and `Audit.lean` specify the same 13 endpoints.

### Exact limits of the formal scope

The stronger tail-subtracted inequality, general real \(p>2\), sharpness
limits, the quantum Nussbaum–Szkoła transfer, quantum energy-tail conditions,
thermodynamic limits and infinite-system extensions, and the operational
theorems remain **written proofs or deductions**.

The added thermal work has three distinct written results:

- [The canonical interaction theorem](CANONICAL_INTERACTION_BOUND.md)
  treats faithful bipartite quantum states with arbitrary interactions. Its
  proof uses operator Jensen and the established BMV representation.
- [The exact-conservation theorem](ENERGY_CONSERVATION_AND_OBSTRUCTION.md)
  controls ordinary conditional-information fluctuations when the state
  commutes with a faithful product reference, including quantum conditioning
  systems.
- The same note gives the stronger separable two-qubit obstruction: ordinary
  variance divided by mutual information can diverge while the interaction,
  each fixed commutator order and each fixed imaginary-time-window norm tend
  to zero. The absolute moments still vanish. Marginals are held fixed only
  within each fixed-background perturbation family.

None of these quantum theorems, the BMV transfer, or the asymptotic
counterexample is a new Lean theorem in this package. The successful replay
does not enlarge its formal scope beyond the finite results listed above.

## Evidence provenance and the earlier snapshot

The full build completed in this source project. Its eight proof and
configuration files were then staged byte for byte in the focused thermal
repository. A **new** strict audit and **new** fresh kernel replay ran there
using the same compiled modules. The current project-local
[formal receipt](results/formal-receipt.json) maps those completed checks back
to the matching `formal/` sources here; no additional build or replay is
claimed for the act of copying these records.

The [unaltered focused receipt](results/focused-formal-receipt.json) is also
preserved. Its source-hash keys are relative to that repository's `formal/`
directory. Its helper-script and `FORMAL_SCOPE.md` hashes describe the
focused repository, while the eight shared proof/configuration hashes are
explicitly mapped into this package by the integrated receipt. Filenames
inside the copied execution records are relative to `results/`; source keys
in the staging comparison are relative to `formal/`.

The earlier replay covered the root module before `ClassicalInteraction` was
added and its five audited scalar/tail endpoints. Its original receipt and
summary log are preserved under
[historical-five-endpoint/](results/historical-five-endpoint/README.md).
Their old source hashes are not evidence for the current root module. The
current `lean-kernel-receipt.json` instead identifies the new 13-endpoint
snapshot, including the new classical module.

## Numerical and exact finite checks

The four original diagnostic commands completed successfully. Their exact
inputs, dependency versions and historical input hashes are recorded in
[numerical-verification.json](results/numerical-verification.json).
[A current source comparison](results/numerical-source-check.json) confirms
that all four diagnostic programs still match that execution receipt. Its
hashes of surrounding documentation, claims and formal sources describe the
earlier snapshot; they are not current formal-verification hashes. Those four
commands were not rerun merely to update this documentation.

- [Spectral-free results](results/spectral_free.json): 2,500 finite laws;
  10,000 moment-bound, 15,000 cutoff-bound, 10,000 exponential-tail and
  10,001 pointwise evaluations. High-precision three-class examples include
  huge alphabets without allocating them, plus the fixed-energy binary
  counterexample.
- [Large-system results](results/large_systems.json): five actual quantum
  tensor-product comparisons, 80 classical Gibbs cases, nine high-precision
  sharpness examples, four noncommuting mediation examples and nine
  fixed-interaction quantum Gibbs examples. Maximum tensorization identity
  error was below \(8\times10^{-15}\).
- [Seven-site results](results/seven_site.json): all 63 cuts up to complement,
  explicit edge-disjoint paths, exact polynomial coefficients through degree
  40, and exact rational inequalities certifying the first nontrivial integer
  deficit at 138 copies across all degrees. The physical reductions and
  established SLOCC theorem are written inputs to these calculations.
- [Operational results](results/operational.json): actual quantum marginal
  logarithms reproduce the two-W covariance to below \(3\times10^{-16}\),
  with rank three. Independent quadrature reproduces
  \(\arcsin(1/4)/\pi\). Exact binomial probabilities check the conservative
  finite-sample classical error bounds.

The [thermal diagnostics](results/thermal-diagnostics.json) add 144 arbitrary
quantum Gibbs cases for the canonical bound and 120 exactly conserving
quantum cases for ordinary conditional information, plus an entangled
exchange example, nine sharpness examples, six small-commutator examples,
15 checks of the explicit separable decomposition, and five high-precision
fixed-background-family examples. The largest canonical quadrature
discrepancy is below \(1.5\times10^{-15}\); the largest Nussbaum–Szkoła
identity discrepancy in the conserving tests is below
\(9\times10^{-16}\).

A local replay of [tools/verify_thermal.py](tools/verify_thermal.py) exited
successfully and reproduced every stored thermal-report value except the
measured elapsed time. Its executable hash, report hash, dependencies and
actual execution result are recorded in
[thermal-execution.json](results/thermal-execution.json). Assertions were
enabled. Finite high-precision examples illustrate the written asymptotic
argument; they do not prove a uniform limit.

These computations detect errors in explicit identities and examples. They
are not substitutes for the written proofs, a global optimization certificate
where none is stated, or experimental validation of hardware.

## Internal review

Separate AI analyses cross-reviewed the sharp moment construction, energy
counterexamples, classical interaction theorem, recovery locality, logarithm
units, heralded partition probability, exact filter coefficient sum, and its
terminal truncation optimizer. The thermal review additionally checked the
operator-Jensen marginal inequality, BMV support containment, the
conservation theorem's common spectral sectors, the fixed-background
expansions and diagonal smallness choice, and the explicit separable
decomposition. No substantive mathematical error remained after review.

Corrections included clarifying the quantum third-moment definition,
preserving conditional-error inequalities, making the bit/nat conversion in
the Gaussian error budget explicit, and limiting the fixed-marginal statement
to each fixed-background family. This is internal AI review, not independent
human review. Novelty is unestablished. The notes identify close prior work on
likelihood-tail bounds and Hölder interpolation and the known SLOCC theorem
that resolves the nonzero-success version of the seven-site rate problem.

## Reproducibility and publication

From this package directory, the proof checks can be reproduced with:

```bash
cd formal
lake build
lake env lean -DwarningAsError=true Audit.lean > /tmp/fluctuation-extensions-audit.txt
python3 ../tools/check_audit.py /tmp/fluctuation-extensions-audit.txt
lake env leanchecker --fresh FluctuationExtensions
```

From the package directory, `python3 tools/verify.py` reruns the original four
diagnostic programs and refreshes their numerical receipt.
`python3 tools/verify_thermal.py` runs the separate thermal diagnostics and
prints their JSON report. The focused thermal repository also supplies a
[portable formal-check runner](https://github.com/WillyNilsson/thermal-information-fluctuations/blob/d87e2802d492987e25fbf075729c1585f92928ad/formal/run_formal_checks.sh)
that captures build, audit and replay execution receipts.

The package is isolated from the existing repository's default proof target.
Its source-manuscript inputs are pinned to commit
`ee2166da5ea0b7751098ba5e56123912395640e5`, with the additional working
baseline snapshotted and hashed under `references/`. It does not silently
replace a companion manuscript's claims.

The dedicated GitHub workflow builds the library, validates its axiom audit,
replays the proofs, and runs its configured numerical diagnostics. A
configured workflow is not evidence that a particular hosted snapshot passed;
the actual run must match the source commit and its recorded scope. The local
results above are identified by their source hashes and execution receipts.

The overview figure was generated from the exact formulas and inspected
visually. Rebuilding it additionally requires matplotlib 3.10.8 and the
command `python3 tools/plot_results.py` from this package directory. Its right
panel labels the logarithmic curve as a scale illustration and does not depict
an established unrestricted rate gap.
