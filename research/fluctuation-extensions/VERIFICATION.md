# Verification record and exact limits

## Formal theorem scope

The standalone library pins Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. `lake build` completed
successfully. The compiler checked the new proof terms; no `sorry`, `admit`,
or new axioms occur in the local Lean sources.

Five public entry points were audited with `#print axioms`:

| Declaration | What it proves |
|---|---|
| `finite_tail_bound` | Squared-tail transfer retaining the actual exponential remainder mean |
| `finite_tail_mean_bound` | The same bound in terms of the mean when normalized weights have Laplace mass at most one |
| `scalar_linear_remainder` | The global pointwise inequality u²≤(2+u_+)(exp(-u)-1+u) |
| `third_moment_remainder_bound` | Q≤2d+sqrt(d M3) for arbitrary finite nonnegative weights |
| `third_moment_mean_bound` | Q≤2I+sqrt(I M3) for normalized finite laws with Laplace mass at most one |

Every name has namespace `FluctuationExtensions`. The recursive dependency
audit reports only `propext`, `Classical.choice`, and `Quot.sound` for each
entry point. See [the actual audit](results/lean-audit.txt) and
[its machine-readable validation](results/lean-audit-validation.json).
`tools/check_audit.py` fails if an expected name is missing or any other
axiom occurs. The imported scalar coefficient proof is included in
`formal/FluctuationExtensions/Scalar.lean`; its header records the earlier
research source it adapts.

The finite-law third-moment theorem does not assume a spectral endpoint,
strictly positive weights, positive I, or a bounded dimension. It does assume
finite support. The corresponding variance inequality follows from the
included formal variance identity by subtraction of the squared mean.

The stronger tail-subtracted first inequality in the written note, general
real p>2, sharpness limits, the quantum Nussbaum–Szkoła transfer, Gibbs
applications, countably infinite extensions, lattice applications, and
operational theorems are **written proofs, not new Lean theorems in this
package**. The project does not claim that its entire physics argument is
formally verified.

Fresh kernel replay completed successfully, with exit code zero. This
separate check reconstructs the imported and local declarations from an
empty Lean environment. Its result is recorded in
[the replay record](results/lean-kernel.txt) and
[source-hashed receipt](results/lean-kernel-receipt.json). It uses the same Lean kernel,
not an independently implemented verifier.

## Numerical and exact finite checks

The four independent diagnostic commands completed successfully. Their exact
inputs, dependency versions and SHA-256 hashes are recorded in
[the numerical verification receipt](results/numerical-verification.json).

- [Spectral-free results](results/spectral_free.json): 2,500 finite laws;
  10,000 moment-bound, 15,000 cutoff-bound, 10,000 exponential-tail and
  10,001 pointwise evaluations. High-precision three-class examples include
  huge alphabets without allocating them, plus the fixed-energy binary
  counterexample.
- [Large-system results](results/large_systems.json): five actual quantum
  tensor-product comparisons, 80 classical Gibbs cases, nine high-precision
  sharpness examples, four noncommuting mediation examples and nine
  fixed-interaction quantum Gibbs examples. Maximum tensorization identity
  error was below 8e-15.
- [Seven-site results](results/seven_site.json): all 63 cuts up to complement,
  explicit edge-disjoint paths, exact polynomial coefficients through degree
  40, and exact rational inequalities certifying the first nontrivial
  integer deficit 138 across all degrees. The physical reductions and
  established SLOCC theorem are written inputs to these calculations.
- [Operational results](results/operational.json): actual quantum marginal
  logarithms reproduce the two-W covariance to below 3e-16, with rank three.
  Independent quadrature reproduces arcsin(1/4)/pi. Exact binomial probabilities
  check the conservative finite-sample classical error bounds.

These computations detect errors in explicit identities and examples. They
are not substitutes for the written proofs, a global optimization certificate
where none is stated, or experimental validation of hardware.

## Internal review

Separate AI analyses cross-reviewed the sharp moment construction, energy
counterexamples, interaction theorem, recovery locality, logarithm units,
heralded partition probability, exact filter coefficient sum, and its
terminal truncation optimizer. The review found no substantive mathematical
error. Corrections made during review included clarifying the quantum
third-moment definition, preserving conditional-error inequalities, and
making the bit/nat conversion in the Gaussian error budget explicit.

No independent human review has occurred. Novelty is unestablished. In
particular, the notes identify close prior work on likelihood-tail bounds
and Hölder interpolation, and the known SLOCC theorem that resolves the
nonzero-success version of the seven-site rate problem.

## Reproducibility and publication

The package is isolated from the existing repository's default proof target.
Its source-manuscript inputs are pinned to commit
`ee2166da5ea0b7751098ba5e56123912395640e5`, with the additional working
baseline snapshotted and hashed under `references/`. It does not silently
replace a companion manuscript's claims.

The dedicated GitHub workflow builds the library, validates its axiom audit,
replays the proofs, and runs all numerical diagnostics. A configured workflow
is not itself evidence that a hosted run succeeded; use the actual run status
and uploaded evidence. The verified local results stated above do not depend
on a hosted-run verdict.

The figure was generated from the exact formulas and inspected visually.
Rebuilding it additionally requires matplotlib 3.10.8 and the command
`python3 research/fluctuation-extensions/tools/plot_results.py`. Its right
panel explicitly labels the logarithmic curve as a scale illustration and
does not depict an established unrestricted rate gap.
