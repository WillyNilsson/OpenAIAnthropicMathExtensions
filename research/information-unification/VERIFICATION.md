# Verification and limits of the certificate

## The formal result

The independent `InformationUnification` library contains **151 public
theorem statements** across nine modules. The strict build and compiled
declaration audit pass with the repository's locked **Lean 4.33.1** and
Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
Only `propext`, `Classical.choice` and `Quot.sound` occur in the recursively
collected axiom dependencies. No project theorem is admitted as an axiom.
Private helpers and definitions are included in the axiom audit; the public
theorem count excludes them.

**Hosted verification passed.** GitHub Actions
[run 49147846934](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49147846934)
passed both the formal and numerical jobs at commit
`abaffc3accc1019a91843bdac272a7f70c8d54bd`. The
[hosted receipt](evidence/hosted-ci-receipt.json) preserves that result.
The original [proof artifact](evidence/hosted-proof-evidence.zip) and
[numerical artifact](evidence/hosted-numerical-evidence.zip) are included
with their GitHub-matching SHA-256 digests, so their evidence does not depend
on the hosted artifact retention period. Every recorded verification-input
hash matches the publication's current proof and verification sources.

The complete verification command also performs a fresh proof-object replay,
checks that all formal claim references name currently compiled declarations,
and checks that its source inputs stayed unchanged during verification.
The [local receipt](evidence/lean-local-receipt.json) and
[kernel replay log](evidence/kernel.log) record the completed run. The
[hosted workflow](../../.github/workflows/information-unification.yml)
independently repeats these steps on published commits, retaining its logs
and hashes as artifacts. The local receipt identifies a checked working
tree by content hashes; its recorded parent checkout is not misrepresented
as the commit containing the new work.
The local record predates a CI portability fix for runners without `rg`;
the hosted input manifest records the current verification script. The
formal theorem sources and compiled statements agree between the two runs.

| Module | Public theorems | Main coverage |
|---|---:|---|
| `Core` | 26 | Exact three-atom law, raw moments, Gibbs normalization and quantitative parameter separation |
| `SharpScalar` | 23 | Exact remainder kernel, sharp scalar variance bounds, probability-measure versions and all positive exponential orders |
| `Quantum` | 19 | Actual spectral trace identities, Nussbaum–Szkoła law, matrix logarithms and real powers, state variance and Petz bounds |
| `Qubit` | 17 | Actual two-level Gibbs states, normalization, positivity, logarithms, spectra and trace moments |
| `QubitNoGo` | 17 | Real-to-complex transfers and unbounded variance-to-information ratio at fixed actual contrast spectrum |
| `Channel` | 9 | Actual average state, operator-log Jensen, Holevo identity, joint information variance and Petz extension |
| `Oscillation` | 9 | Entropy nonnegativity, contrast interval containing zero, state and ensemble width formulations |
| `Capacity` | 29 | Strict classical order-two envelope, global optimality certificate, equality case and exact binary witness |
| `CapacityOptimality` | 2 | Balance and strict envelope derived from actual global Shannon optimality of an interior prior |

The count measures exported statements, including supporting lemmas. It is
not a count of independent scientific discoveries.

- [Lean entry point](lean/InformationUnification.lean)
- [Exact compiled statements and recursive axiom lists](evidence/theorems.json)
- [Current hosted input hashes](evidence/hosted-inputs.sha256)
- [Claim-by-claim scope registry](claims.json)
- [Claim-reference check](evidence/claims-validation.json)

## What the central statements actually say

### Sharp scalar and measure bounds

For a real likelihood law with $U\le M$ and $\mathbb E e^{-U}=1$,
the library proves

$$
\mathbb E U^2\le\kappa(M)\mathbb E U,\qquad
\operatorname{Var}(U)\le\kappa(M)\mathbb E U-(\mathbb E U)^2.
$$

Here $\kappa(M)=M^2/(e^{-M}-1+M)$ away from zero and $\kappa(0)=2$.
The defining integral kernel avoids a division-by-zero convention. Finite
laws and general probability measures are included; the latter state their
integrability hypotheses explicitly. The exact pointwise coefficient
optimality theorem is distinct from a finite-law supremum theorem.
For every $t\ge0$, the same kernel proves

$$
\mathbb E e^{tU}\le1+A_t(M)\mathbb E U,
\qquad A_t(M)=t+\frac{e^{tM}-1-tM}{e^{-M}-1+M},
$$

with continuous value $A_t(0)=t+t^2$.

### Quantum states and actual matrices

For arbitrary finite-dimensional positive-definite complex matrices
$\rho,\sigma$ with trace one, a scalar Loewner interval of width $B$
containing $\log\rho$ and a width-$\Delta$ interval containing
$\log\rho-\log\sigma$ imply

$$
V(\rho\Vert\sigma)\le\kappa(B+\Delta)D(\rho\Vert\sigma)
-D(\rho\Vert\sigma)^2.
$$

The declarations are
`InformationUnification.Oscillation.faithful_state_variance_bound`
and `faithful_state_petz_moment_bound`. The latter proves

$$
\operatorname{Tr}\rho^{1+t}\sigma^{-t}
\le1+A_t(B+\Delta)D(\rho\Vert\sigma),\qquad t\ge0.
$$

The logarithms and real powers are the actual continuous-functional-calculus
matrix operations. Positivity, trace normalization, spectral weights, both
likelihood normalizations and the first and second trace moments are proved.
There is no assumed bridge identifying an abstract scalar law with the
quantum matrices. Normalization is proved to force any contrast interval
to contain zero. The `Quantum` module also gives the one-sided formulation
with $\log\rho-\log\sigma\le M I$ and coefficient $\kappa(B+M)$.

The auxiliary law's mean and variance are $D$ and $V$; its raw second moment
is $V+D^2$. Higher raw moments are modular/Petz information moments,
generally different from $\operatorname{Tr}\rho L^k$ for
$L=\log\rho-\log\sigma$. The proofs preserve this distinction.

### Actual quantum ensembles

For any normalized nonnegative prior, faithful output states, common
background width $B$ and pairwise log-contrast width at most $\Delta$,
the library proves

$$
V_{\rm cq}\le\kappa(B+\Delta)I-I^2,\qquad
\sum_xp_x\operatorname{Tr}\rho_x^{1+t}\bar\rho^{-t}
\le1+A_t(B+\Delta)I.
$$

The actual average matrix is $\bar\rho=\sum_xp_x\rho_x$, and $I$ is
formally identified with the Holevo entropy difference. The variance includes
between-row mean fluctuations. Zero prior weights are allowed. The
operator-logarithm Jensen and pairwise-to-mixture steps are proved.

### The fixed-contrast obstruction

`InformationUnification.QubitNoGo.complex_state_variance_ratio_unbounded`
proves that, for every $a>0$ and every real threshold $R$, there exist
actual faithful complex $2\times2$ states with trace one,

$$
\operatorname{spec}(\log\rho-\log\sigma)=\{-a,a\},\qquad
D(\rho\Vert\sigma)>0,\qquad V/D>R.
$$

The qubit formulas and the real-to-complex logarithm, positivity, spectrum,
entropy and variance transfers are proved. This is a quantified statement
about actual quantum states, not only a scalar analogy.

### Classical order-two capacity envelope

`InformationUnification.Capacity.finite_classical_capacity_envelope`
proves the strict inequality

$$
M_1<1+C\frac{(d-1)^2}{d\log d-d+1},\qquad C>0,
\quad d=\min(|X|,|Y|),
$$

under the explicit balanced-channel certificate. The scalar majorant is
proved by an integral of a nonnegative square. Lean derives $d>1$, proves
both alphabet bounds, allows zero prior weights in the balanced certificate,
and proves the zero-capacity equality case.

Balance is formally sufficient for global Shannon optimality against every
competing prior, including those with zeros. The companion
`CapacityOptimality.capacity_envelope_of_interior_optimizer` derives the
same bound from actual global optimality of a strictly positive prior and
positive induced output law, without supplied row-balance equations.
Its proof uses a locally feasible two-sided simplex path and Fermat's theorem.
Generic deletion and reindexing of inactive inputs and unused outputs remain
a written interface, rather than a hidden formal claim.

The exact binary witness has capacity $\log(5/4)$, optimal prior
$(3/5,2/5)$, a likelihood ratio $5/2>2$ and $M_1=11/8$. All these claims
are formalized. Its uniqueness observation is a written supplement.

## What remains a written proof

The following statements have written arguments in the manuscripts and are
not certified by the adjoining Lean declarations:

- The canonical-covariance/BMV refinement and its skew-information identity.
- The exact small-contrast and large-background limiting coefficients.
- The $0<t<1$ classical capacity envelope and general operator-concavity proof.
- Classical/quantum asymptotic envelopes, the Fourier quantum construction,
  and the fixed-size unboundedness family above order two.
- The tensor-product finite-copy testing error bound and sample-scale limit.
- The exceptional-block frontier reduction, the restriction to two distinct
  background eigenvalues, and the zero-background exact frontier.

The further assertion that exceptional blocks of dimension at most two
suffice is an **unproved conjecture**. Numerical searches do not certify it.
Formal correctness of defined statements does not establish novelty,
physical modeling validity or scientific significance.

## Numerical and document checks

The three deterministic numerical scripts run without network access and
do not modify source files. Stored outputs are floating-point diagnostics,
not interval certificates.

| Diagnostic | Cases or checks |
|---|---:|
| Independent random quantum matrix pairs | 560 |
| Independent random classical-to-quantum ensembles | 80 |
| Scalar concavity samples for the moment envelope | 350 |
| Balanced classical-channel moment checks | 300 |
| Direct quantum moment checks | 12 |
| Independent qubit moment identities for the finite-copy note | 128 |
| Direct tensor-product Helstrom error checks | 80 |

Additional deterministic cases check the fixed-size unbounded family and
both asymptotic regimes. Large-background examples use explicit scalar
formulas where double precision cannot faithfully reconstruct the small
eigenvalues. Positivity and limits follow from the mathematical arguments.
Optional frontier searches are exploratory and are not release gates.

The publication script rebuilds both PDFs from the included Markdown/TeX.
Rendered pages were inspected for layout and mathematical legibility. The
final typesetting logs contain no missing-glyph or overfull-box warnings.
Typography is separate from Lean verification.

## Provenance and review

The research branch starts from the user-supplied pinned repository and adds
a separate directory, Lean target and workflow. The default `Extensions`
target retains its scope. The pinned project dependencies were not upgraded.
Some short spectral-helper proof patterns were adapted from QICLean;
the [third-party notice](third_party/NOTICE.md) records the source revision,
modifications and Apache-2.0 license. QICLean is not a build dependency.

Willy Nilsson directed the research. ChatGPT performed the mathematical
development, formalization, implementation, writing and internal adversarial
review. That review found no substantive error in the included written
arguments; it is not independent human review. The source papers and close
overlaps are identified in the manuscripts. Priority and expert acceptance
remain unestablished. Public availability on GitHub is not peer-reviewed
publication or acceptance by a scientific venue.
