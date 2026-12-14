# Explicit finite tomography for OAME-014

## Scope and ownership

`Extensions/RepetitionTomography.lean` supplies the finite informationally
complete measurement and reconstruction estimate needed to pass from a
classical finite selection argument to actual matrix trace norm. It does not
assume an informationally complete POVM, a reconstruction map, or norm
equivalence. It constructs and proves each of these from finite matrices.

The module is independent of density-space compactness, finite Ramsey,
selection, the universal covariance, and theorem assembly, which remain in
their separately owned modules. The completed `RepetitionSymmetric` module
was left unchanged throughout this work.

## Actual measurement

For a finite nonempty local basis type `H`, write `d = card H`. Outcomes are
the ordered triples `(a,b,p)` with `a,b : H` and `p : Fin 4`. The four phases
are `1,-1,i,-i`, and

\[
v_{abp}=e_a+\zeta_p e_b,\qquad
E_{abp}=\frac{|v_{abp}\rangle\langle v_{abp}|}{8d}.
\]

Repeated labels `a=b` are retained. The proof covers these cases, including
the zero vector at phase `-1`, without any distinct-index hypothesis.

The module proves positivity of every effect and `sum_effect : sum E = I`.
For arbitrary complex matrices, `measure A o = Tr(E_o A)`, and its explicit
entry formula is

\[
q_{abp}=\frac{A_{aa}+\zeta_p A_{ab}
  +\overline{\zeta_p} A_{ba}+A_{bb}}{8d}.
\]

The sign convention in the inverse is checked by Lean:

\[
A_{ab}=2d\sum_p\overline{\zeta_p}\,q_{abp}.
\]

`reconstructionMatrix (a,b,p)` is the literal matrix
`2d * conj(phase p) * |a><b|`. Summing the outcome value times this matrix
gives `reconstruct`; `reconstruct_measure` proves its left-inverse identity
for **every complex matrix**, not merely positive or Hermitian inputs.

Hermitian inputs have real outcome values. Positive inputs have nonnegative
real outcome values. Trace-one inputs have outcome values summing to one.
These are separate theorems so each assumption is explicit.

## Arbitrary-copy tensor extension

The tensor space is literally indexed by functions `I -> H`, for any finite
copy type `I`. No relation between copy count and local dimension is assumed.
The tensor effects and inverse coefficients are actual products of local
matrix entries, using `RepetitionPolar.productMatrix`.

`tensorReconstruct_measure` proves exact reconstruction of **every joint
complex matrix**, including arbitrary entangled states. Its proof tensorizes
the single-coordinate reconstruction kernel with `Fintype.prod_sum` and
then evaluates the finite matrix sums. The tensor POVM is positive and sums
to the identity. Its measurement factors on product inputs by
`tensorMeasure_productMatrix`.

## Actual trace norm and finite reconstruction constant

The norm being estimated is exactly the existing
`RepetitionMarginal.traceNorm A = Re Tr(CFC.abs A)`. Operator norms in this
module use mathlib's `Matrix.Norms.L2Operator` scope, which supplies the
matrix C-star norm, not the unrelated elementwise matrix norm.

`traceFunctional N` is the actual matrix trace as a continuous complex
linear map on the finite-dimensional matrix space. The theorem
`traceNorm_le_operatorNorm` proves

\[
\operatorname{Tr}|A|\leq \|\operatorname{Tr}\|_{op}\,\|A\|_{op}
\]

from the continuous-linear-map bound and `CFC.norm_abs`. For an explicitly
given finite family of inverse coefficient matrices `F_o`, define

\[
K(F)=1+\|\operatorname{Tr}\|_{op}\sum_o\|F_o\|_{op}.
\]

This is a fixed finite positive real number, independent of the input
matrix. The extra one handles even degenerate matrix spaces without a
separate positivity argument. Ordinary operator-norm triangle inequalities
then prove

\[
\operatorname{Tr}\left|\sum_o q_oF_o\right|
\leq K(F)\sum_o|q_o|.
\]

`tensorTomographyConstant I H` is this finite expression for the literal
tensor reconstruction matrices. Its strict positivity is proved. The main
selection interface is

```lean
tensor_traceNorm_sub_le_probabilities
  (A B : Matrix (I -> H) (I -> H) Complex)
  (hA : A.IsHermitian) (hB : B.IsHermitian) :
  RepetitionMarginal.traceNorm (A - B) <=
    tensorTomographyConstant I H *
      sum o, abs (tensorProbabilities A o - tensorProbabilities B o)
```

The displayed code is a readable signature sketch; the source file contains
the exact Lean syntax. The theorem does not require either matrix to be
positive or normalized. Positivity and normalization are needed only when
the outcome vectors are to be regarded as probability distributions.

The constant is intentionally not optimized to the smallest numerical
expression. The uniform selection argument fixes `I,H`; a finite positive
constant independent of the state suffices for its epsilon argument.

## Verification

Use the repository-pinned Lean 4.33.1 and exact mathlib lock:

```sh
env LEAN_NUM_THREADS=2 lake build Extensions.RepetitionTomography
```

No proof placeholders, custom axioms, unproved existence assumptions, or
weakened linter settings were introduced. The parent integration process
owns the exhaustive declaration audit and fresh kernel replay for the
combined round.

The strict module build passed (14 seconds for this module). A separate
`#print axioms` pass covered all 32 theorem declarations; every one depended
only on `propext`, `Classical.choice`, and `Quot.sound`.

Frozen source identity, 389 lines:

- SHA256: `df279283ce55b323669c3e3435d3a2a3ba4b5b0b93e783a27597034b7a9ad74b`
- Git blob: `24f33762dbd5affceb7955b2a0001134dbc674c9`
