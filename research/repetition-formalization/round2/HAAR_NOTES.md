# All-copy symmetric Haar moment and exact finite ensemble

## Scope and endpoints

`Extensions/RepetitionHaarMoment.lean` proves the actual probability-Haar
identity

\[
\int_{U(d)} (|Ue_h\rangle\langle Ue_h|)^{\otimes k}\,dU
=\frac{P_{\mathrm{sym}}}{\operatorname{Tr}P_{\mathrm{sym}}}
\]

for every finite copy index `I` and finite local basis `H`, given an actual
`h : H`. There is no restriction `card I ≤ card H`. Zero copies are included.
The operator `P_sym` is the literal average of the copy-permutation matrices
defined in `RepetitionSymmetric`.

The principal checked declarations in namespace
`Extensions.RepetitionHaarMoment` are:

- `average_basisPower_eq_normalized_projector`;
- `integral_columnState_tensorPower`;
- `exists_finite_columnState_ensemble`;
- `exists_finite_pureTensor_ensemble`.

The last declaration constructs a finite type `F`, a `Fintype F` instance,
real weights `p`, and vectors `v : F → H → ℂ` satisfying
`∀ j, 0 ≤ p j`, `∑ j, p j = 1`, `∀ j, star (v j) ⬝ᵥ v j = 1`, and the
exact matrix identity

```lean
(∑ j, p j • tensorPower (I := I)
    (Matrix.vecMulVec (v j) (star (v j)))) =
  (symmetricProjector I H).trace⁻¹ • symmetricProjector I H
```

These are actual normalized pure states and actual tensor powers. The result
is an exact finite convex combination, not merely membership in a closed
convex hull. Partial tracing this identity is left to the owning
`RepetitionUniversal` module.

`RepetitionSymmetric.projector_trace_eq_choose_dim` further identifies the
denominator as `choose (card I + card H - 1) (card H - 1)` when `H` is nonempty.

## Proof of the Haar moment without a stable-dimension restriction

1. Start with the literal matrix unit on the constant basis word `fun _ => h`.
   It has trace one and is invariant under left and right copy permutations.
2. Its actual collective-unitary Haar average inherits this permutation
   invariance and commutes with every collective unitary.
3. The unrestricted theorem `commute_all_of_commute_unitary` upgrades this
   commutation to every matrix tensor power. This theorem has no bound on the
   number of copies relative to dimension.
4. Diagonal phase matrices show that entries vanish unless the row and column
   words have equal occupation histograms.
5. Commutation with the all-ones matrix tensor power shows that every row has
   the same sum.
6. Equal histograms are equivalent to copy-permutation orbits. Right
   permutation invariance makes each histogram block constant. The literal
   symmetric projector has the same block pattern and row sums one. Thus
   the average is one scalar times this projector.
7. Trace preservation and the trace-one input identify the scalar as the
   inverse projector trace.

This proof does not invoke the stable-dimension permutation-span theorem.
The initially considered enlargement-and-compression approach was therefore
unnecessary; there is no unfinished embedding step.

## Why the finite ensemble is exact

`Extensions/RepetitionConvex.lean` supplies a general finite-dimensional
bridge from an actual compact continuous probability mixture to a finite
convex combination. It proves:

- `pad_combination`: extend a finite convex combination to a fixed larger
  index by adding zero weights;
- `isCompact_convexHull`: compactness of the convex hull of a compact set in
  a finite-dimensional real normed space;
- `integral_mem_convexHull_range`: the Bochner integral belongs to the actual
  convex hull of the continuous compact range;
- `exists_finite_integral_ensemble`: an exact finite convex combination of
  actual parameter values equals that integral.

The compact-hull proof uses Carathéodory's finite affinely independent
representation, bounds its cardinal by ambient real dimension plus one,
pads it to that fixed cardinal, and realizes the convex hull as the
continuous image of the product of a compact probability simplex and a
finite power of the compact original set. The integral theorem then uses
the resulting closed convex hull and chooses actual preimages in the
parameter space.

For the Haar application, the compact parameter space is the actual unitary
group, and the continuous map sends each unitary to its conjugate of the
constant basis projector. Hence the finite ensemble consists of actual
unitary columns.

## Reused observation infrastructure and ownership

The existing observation/Haar modules were copied unchanged by the parent
from PR #19 source commit
`4310383dbd33a9ddf228bd6396debe6e27d4cad2`, under the source directory
`research/four-lab-formalization/Extensions/`. Their exact import closure is:

- `ObservationUnitaryHaar.lean`;
- `ObservationTensorInvariant.lean`;
- `ObservationPermutation.lean`;
- `ObservationTensorBlocks.lean`;
- `ObservationTensorHaar.lean`.

The new pure-tensor moment and exact finite ensemble were not previously
proved in that closure. The four-laboratory/observation owner retains its
converse and decoder work; no observation source file was modified here.
The new module depends directly only on `ObservationTensorHaar`,
`RepetitionSymmetric`, and `RepetitionConvex`.

## Verification and limits

Both new modules were compiled with the repository's pinned Lean toolchain
using `-DautoImplicit=false -DwarningAsError=true`. The corresponding Lake
targets were built. No theorem contains a `sorry`, no new axiom is declared,
and the proof does not assume the desired finite ensemble or symmetric
moment as a premise.

These files establish the normalized symmetric moment and its exact finite
ensemble representation. The complete positive-operator tensor theorem,
selection step, and parallel-repetition consequence require the separately
owned integration modules and their verification; they are not claimed by
these files alone.
