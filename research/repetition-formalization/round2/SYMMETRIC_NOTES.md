# Symmetric-projector construction

`Extensions/RepetitionSymmetric.lean` constructs the literal operator on words
`I → H` by averaging the existing `ObservationTensorInvariant.copyPerm` matrices:

\[
P_{I,H}=\frac{1}{|\operatorname{Perm}(I)|}\sum_{\pi}\operatorname{copyPerm}(\pi).
\]

Every theorem applies to arbitrary finite copy and one-site index types. There
is no assumption that the copy count is at most the one-site dimension. Empty
copy and basis types are permitted in the general statements. Positive trace
and the dimension-minus-one binomial formula explicitly assume `Nonempty H`.

## Completed interfaces

- `copyPerm_mul_projector` and `projector_mul_copyPerm`: both permutation actions
  fix the actual average.
- `projector_commute_tensorPower`: it commutes with every collective tensor
  power, with no positivity assumption on that one-site matrix.
- `projector_isHermitian`, `projector_entry_real`, `projector_transpose`,
  `projector_mul_self`, `projector_posSemidef`, `projector_nonneg`: actual
  projection, reality and order properties.
- `tensorVector`, `tensorVector_inner`, `projector_mulVec_tensorVector`: the
  actual repeated tensor vector, its norm identity and its support in the
  projector range.
- `vector_rankOne_le_projector`: every vector with complex squared norm one
  that is fixed by the projector has its literal rank-one matrix below it.
  The proof shows that the difference is another Hermitian idempotent and
  hence a positive Gram matrix.
- `tensorVector_rankOne_le_projector`, `tensorPower_rankOne` and
  `tensorPower_rankOne_le_projector`: the resulting pure-tensor domination in
  both vector and matrix-tensor conventions.
- `copyPerm_submatrix` and `symmetricProjector_submatrix`: exact compression
  under any injective one-site basis embedding.
- `exists_perm_of_occupation_eq`, `occupation_comp_perm` and
  `projector_entry_eq_zero_of_occupation_ne`: unrestricted occupation and
  permutation support results, including repeated labels.
- `one_le_projector_trace`, `projector_trace_pos`, `projector_trace_ne_zero`:
  positive normalization whenever `H` is nonempty.
- `projector_trace_le_polynomial`:
  `trace(P).re ≤ (card I + 1 : ℝ) ^ card H`.
- `projector_trace_eq_multichoose`, `projector_trace_eq_choose` and
  `projector_trace_eq_choose_dim`: the exact trace normalization. The last
  theorem gives
  `trace(P) = (choose (card I + card H - 1) (card H - 1) : ℂ)` for nonempty `H`.

With `H` the product of a physical basis of dimension `d` and an equal
purifying basis, the last expression is exactly the manuscript's
`choose(k + d² - 1, d² - 1)`.

## Counting argument and conventions

The polynomial trace bound uses the actual permutation action on words.
Burnside's lemma identifies the trace with the number of word orbits. Mapping
an orbit to its occupation function in `H → Fin (card I + 1)` is injective,
which gives the stated polynomial bound.

The exact count replaces that injection by a bijection from word orbits to
`Sym H (card I)`. An arbitrary multiset of the correct cardinality is realized
by indexing its occurrence type with `I`. Mathlib's exact symmetric-power
cardinality then gives the multichoose/binomial formula.

The inherited `exists_perm_of_occupation` lemma assumes an injective reference
word. That assumption cannot handle arbitrary copy counts. The new
`exists_perm_of_occupation_eq` constructs bijections between the equal-sized
label fibers of two arbitrary words, so repeated labels cause no restriction.

The existing permutation convention is preserved:
`copyPerm π * copyPerm σ = copyPerm (σ * π)`. The averaging proofs account for
this order explicitly.

## Verification scope

The complete 441-line module passed `lake build Extensions.RepetitionSymmetric`
under the repository's pinned Lean 4.33.1 toolchain, strict warnings and
`autoImplicit = false`; its object file is available to the concurrent Haar
and covariance constructions. The final observed module build took 5.7 seconds.
The parent workstream owns the combined axiom audit, clean rebuild and fresh
kernel replay for the eventual round-two checkpoint.

This module proves the finite symmetric-projector statements above. The Haar
moment, reduced covariance, matrix square-root comparison, selection theorem
and operational repetition law are separate components handled elsewhere.
