# Lean specialist II handoff: OAME-014

## Checkpoint and ownership

The central target remains the positive-operator Hilbert–Schmidt tensor
multiplicativity theorem in *Two Tests at a Time* and its resulting
parallel-repetition law. **Neither full theorem is formalized at this
checkpoint.** This packet establishes substantive finite-matrix
components and their composition under explicit remaining hypotheses.

- Repository: `WillyNilsson/OpenAIAnthropicMathExtensions`.
- Starting main commit: `aa8d588612f2f24338605ac7244ff4e3065bc9f3`.
- Published proof-source snapshot: [`74e818eebaff252e0b3a43f116f5782aa0da1e73`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/74e818eebaff252e0b3a43f116f5782aa0da1e73).
- Branch: `formalize/2026-12-14-repetition-tensor`.
- Integration vehicle: [PR #20](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/20).
- Manuscript: `notes/repetition.tex`, Section 2; principally `tn:polar`,
  `tn:gram`, `tn:cross`, `tn:offdiagbound` and `tn:diagbound`.

Specialist I retains the four-laboratory theorem and observation theory
work in PR14/PR19. Preserve that ownership and its proof files. Specialist
II owns this separate repetition portfolio. Follow `AGENTS.md`, perform
the current coordination preflight, and reserve the next bounded task
before resuming. The supervisor controls integration and external
scientific publication; a source PR does not approve a submission.

## Verification state at handoff

The exact frozen proof sources passed the clean snapshot source build,
recursive axiom audit and fresh kernel replay. The run completed on
14 December 2026 at 16:51:02 UTC. Its three stages took 222.870, 11.139
and 845.793 seconds respectively. The subsequent seal also passed:
108 proof/configuration inputs, nine dependency revisions and all
106 new theorem statements match their recorded evidence. The combined
audit inspected 4,125 declarations and reported 1,070 public theorems.

Both dedicated hosted runs at the proof-source commit passed as well:
[PR run](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49336617593)
and [branch run](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49336603354).
The added workflow sealing step postdates those runs; the seal reported
here was run locally after the completed replay. The existing repository
suite passed 153 tests. The full scientific theorem remains incomplete.

Documentation, sealing tooling and diagnostics added after the published
proof-source commit do not alter any checked proof/configuration input.
The evidence below binds the exact input hashes to that public source:

| Record | Purpose |
| --- | --- |
| [verification.json](verification/verification.json) and [seal.json](verification/seal.json) | Actual stage outcomes, input hashes, dependency checks and the post-run seal. |
| [source-binding.json](verification/source-binding.json) | Binds the verified source hashes to the published proof-source commit. |
| [theorems.json](verification/theorems.json) | Exact compiled theorem statements, modules and recursive axioms. |
| [fresh-kernel.txt](verification/fresh-kernel.txt) | Raw fresh-kernel replay log. |
| [compile.txt.gz](verification/compile.txt.gz), [axioms.txt.gz](verification/axioms.txt.gz) and [log-archive.json](verification/log-archive.json) | Archived compilation/audit logs and their archive metadata. |
| [repository-tests.txt](verification/repository-tests.txt) | Repository validation output, separate from mathematical proof coverage. |

## Completed mathematical components

The detailed theorem register is [claims.json](claims.json); the source
map and trust boundary are in [README.md](README.md). Every listed result
concerns actual finite complex matrices, with dimensions, positivity,
normalization and approximation hypotheses visible in its type.

| Component | Established interface |
| --- | --- |
| Positive and complex local norms | `RepetitionPolar` proves the polar trace inequality, including singular matrices, identifies the genuine positive and complex local suprema for arbitrary laboratories, and bounds unnormalized complex product contractions. |
| Weighted Gram averaging | `RepetitionGram` proves the actual inverse-weight Hilbert–Schmidt estimate and the finite-family average with the exact diagonal and off-diagonal coefficients. |
| Purification insertions | `RepetitionContraction` constructs the two actual insertion maps, proves their common image, and derives both the disjoint-block trace and the same-block trace with its auxiliary-dimension factor. Both contractions factor over arbitrary finite dependent families of laboratories. |
| Covariance algebra | `RepetitionCovariance` proves product and finite-mixture domination, actual inverse-square-root whitening, and the normalization for a supplied real symmetric positive-definite trace-one covariance. |
| Marginal and error estimates | `RepetitionMarginal` proves the actual selected-coordinate partial traces, squared contraction norm identity, trace-norm perturbation bound, covariance specialization, finite-mixture endpoint and diagonal Hilbert–Schmidt bound. |
| Finite composition | `RepetitionFinite.offDiagonal_residual_bound` and `diagonal_residual_bound` compose the actual local estimates with the actual variational norm for arbitrarily many, possibly unequal laboratories. |

In particular, the off-diagonal approximation error is proved to enter
the squared local contraction norms before multiplication by the
remaining-score norm. It is not treated as an additive error compared
directly with an exponentially small acceptance value.

## Next target: construct the universal covariance

Resume from [NEXT_TARGET.md](NEXT_TARGET.md). The next complete target is
the actual covariance in `tn:covariance`, including its square-root
mixture comparison and polynomial cost. Existing whitening and
domination lemmas accept a supplied covariance; they do not prove that
the required universal covariance exists.

For `d,k >= 1`, construct `D` on `W = Fin k → Fin d` and prove positive
definiteness, real symmetry, trace one, universal domination of every
one-site density's literal tensor power, and commutation with those
powers. Produce an actual probability ensemble whose tensor-power
barycenter is `D`, then prove the square-root comparison for that same
ensemble. The proposed finite-ensemble interface remains a written
alternative to the paper's Haar integral. The exact barycenter identity
must be proved, not introduced as an axiom or left as an undischarged
premise in a claim of completed covariance construction.

The manuscript cost is `choose(k+d²-1,d²-1)`. A proved larger polynomial
is sufficient for the central rigidity argument, as explained in
`NEXT_TARGET.md`; keep any change of the finite constant explicit.

## Full-theorem gaps that remain

The uniform common-subset selection lemma is still required. Its order
of quantifiers is fixed dimensions, block size and positive error;
then one uniform threshold; then all sufficiently large input lengths
and all input states; then a single increasing selection shared by
every laboratory. The selected marginals must approximate actual
mixtures of identical one-site density powers. There is no permutation
symmetry premise. Informationally complete measurements, genuine
conditional states, finite Ramsey selection, tomography and trace-norm
control under the relevant partial trace must all be connected.

After the covariance and selection constructions, the proof still needs
their application to arbitrary selected blocks of actual tensor
powers, assembly of the full insertion family and prefactor, the finite
bound, ordered limits, identical finite-power rigidity, and the
mixed-input deduction. Norm attainment can be avoided by proving a
uniform estimate for every normalized test and taking the supremum;
strict positivity of the norm of a nonzero positive operator still
needs its actual proof.

The physical purification/separable-support bridge and operational
repetition law are separate remaining claims. The memory inequality,
type/entropy limit, Werner relative entropy and other papers in the
portfolio are unchanged by this packet.

## Reusable alternatives and failed routes

Two written simplifications received separate AI algebra checks. They
are recorded in [DEPENDENCY_AUDIT.md](DEPENDENCY_AUDIT.md) and
`NEXT_TARGET.md`; neither is represented as a new completed Lean theorem.
Supermultiplicativity turns the eventual ratio estimate directly into
the finite polynomial-overhead bound, avoiding residue-class iteration
and logarithmic limsup calculus. A positive direct-sum construction
followed by a local-sector compression can reduce mixed-input
multiplicativity to the identical-square result for at least two
laboratories, avoiding Schmidt expansions and real Hermitian coefficient
bases. One laboratory, empty laboratory families and zero inputs need
separate cases.

Preserve these implementation lessons:

- The pinned `PiTensorProduct.injectiveSeminorm` is deprecated because
  its former definition was extensionally the projective seminorm.
  Continue with the explicitly defined local variational norm used by
  `RepetitionPolar`.
- Expanding all three insertion-matrix products in one simplification
  caused tactic-step exhaustion. The completed proof first evaluates
  the physical action, then the insertion kernel, and finally the trace.
- Deep tuple-pattern reindexing caused a definitional-equality timeout.
  The completed trace proofs use explicit projection-based equivalences.
- Numerical comparisons do not provide global norm certificates. The
  preserved searches found no reported increase beyond their numerical
  tolerance, but they cannot prove the theorem or exclude another
  example. See [diagnostics/README.md](diagnostics/README.md).

## Reproduction: verify, then seal

Use the reviewed PR branch containing this packet and its verification
tooling, an isolated checkout, and the pinned dependency cache. Lean is
`4.33.1`; mathlib is
`0df444a360eaa60ab8c11dca51a86af692955474`; all other package revisions
come from `lake-manifest.json`. From the repository root, with a new or
empty output directory:

```sh
python3 research/repetition-formalization/verify.py --output build/repetition-verified
```

Only after that command succeeds and records `result: passed`, run:

```sh
python3 research/repetition-formalization/seal.py --verification build/repetition-verified
```

If the locked cache is elsewhere, pass the same `--deps-root` to both
commands. The verifier recompiles the combined inherited root and the
new packet from copied local sources, audits every local declaration
and recursive axiom dependency, and freshly replays the safe proof
declarations in the combined imported closure in a separate Lean-kernel
process. Unsafe and partial implementation constants are outside that
replay claim. The seal then checks
both source copies, dependency revisions, log hashes and the exact
compiled theorem register without changing the verification receipt.
It does not rerun Lean and is not an independent mathematical verifier.

Compiled external dependencies are reused, rather than all rebuilt from
their sources. Their pinned source revisions and tracked-source
cleanliness do not authenticate the precompiled cache; this packet does
not claim source-to-cache authentication. The fresh checker uses the
Lean kernel, not an independently implemented kernel. Preserve these
limits in any later
submission or status report. Consult the finalized receipt and seal for
the exact edition and outcome; a theorem count is not a measure of
scientific completeness.

## Attribution

Willy Nilsson directed and orchestrated the work. ChatGPT performed the
mathematical analysis, Lean development, numerical exploration and
internal AI reviews in this packet. No independent human expert review,
novelty determination or external publication approval is claimed.
