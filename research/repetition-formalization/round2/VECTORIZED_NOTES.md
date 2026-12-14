# Vectorized test densities and actual cross reductions

## Scope and ownership

`Extensions/RepetitionVectorized.lean` supplies the actual paired-state bridge
used by the general repetition tensor theorem. The source does not introduce
an abstract cross-marginal approximation hypothesis. It starts with a literal
test matrix, forms its literal vectorized pure state, and transports an actual
selected paired-state approximation through an explicit positive,
trace-preserving partial trace.

The final identification with
`marginal (crossView (RepetitionBlockContraction.selectedTest ...))` is owned by
the final `RepetitionTensorTheorem` assembly agent. This keeps the selected
coordinate bookkeeping and the final finite Gram estimate together.

## Actual objects

For `X : Matrix (I → H) (I → H) ℂ`,

* `vectorized X w = X (fun i => (w i).1) (fun i => (w i).2)`;
* `vectorDensity X = |vectorized X⟩⟨vectorized X|`;
* `vectorDensity_nonneg` proves positivity without assuming positivity of `X`;
* `vectorized_sq` and `vectorDensity_mass` identify its mass with `hsSq X`;
* `vectorDensity_density` gives a genuine density whenever `hsSq X = 1`.

`crossSplit e f` is a literal basis equivalence: its retained indices are a row
word on `e` and a column word on `f`; its environment is the independently
omitted row and column words. `crossReduction e f` is the actual partial trace
in that basis. Positivity, trace preservation, linearity, and the sharp
trace-norm contraction are proved.

The composition theorem

```lean
crossReduction_comp e f s ρ :
  crossReduction e f (coordinateMarginal s ρ) =
    crossReduction (e.trans s) (f.trans s) ρ
```

identifies nested selected reductions exactly. It does not require the two
retained coordinate lists to be disjoint; disjointness enters only in the
tensor-power factorization below.

## Exact tensor-power factorization

`rowMarginal σ` and `colMarginal σ` are the actual two partial traces of a
paired-site matrix `σ`. Their positivity and trace identities imply that both
are genuine one-site densities whenever `σ` is a density.

For disjoint embeddings `e f : K ↪ I`, the exact endpoint is

```lean
crossReduction_tensorPower e f hd σ htr :
  crossReduction e f (tensorPower (I := I) σ) =
    tensorPower (I := K) (rowMarginal σ) ⊗ₖ
      tensorPower (I := K) (colMarginal σ)
```

where `hd : ∀ a b, e a ≠ f b` and `htr : σ.trace = 1`. There is no assumption
that `σ` itself factors, nor any positivity requirement for this algebraic
identity. The blocks may be noncontiguous, in arbitrary ambient finite
coordinate types, and the copy count may exceed the local dimension.

The proof first treats the canonical embeddings into `K ⊕ K`. The two
independent omitted-word sums factor into tensor powers of the literal row
and column partial traces. For general disjoint embeddings, `unionEmbedding`
selects exactly their union. The existing actual
`coordinateMarginal_tensorPower` theorem removes the remaining coordinates,
and `crossReduction_comp` gives the desired general identity. This avoids an
extra three-block product expansion or a guessed complement cardinality.

`crossReduction_tensorPower_mixture` distributes the same exact identity over
every finite real-weighted mixture.

## Error-preserving final interface

```lean
vectorDensity_cross_mixture_of_selection
  s e f hd X p hp σ hσ htr η herr
```

accepts a genuine selected paired-state approximation

```lean
traceNorm (coordinateMarginal s (vectorDensity X) -
  ∑ z, p z • tensorPower (I := R) (σ z)) ≤ η
```

and proves

```lean
traceNorm (crossReduction (e.trans s) (f.trans s) (vectorDensity X) -
  ∑ z, p z •
    (tensorPower (I := K) (rowMarginal (σ z)) ⊗ₖ
      tensorPower (I := K) (colMarginal (σ z)))) ≤ η.
```

The only mixture assumptions are nonnegative weights, positive paired-site
matrices, and unit trace of each paired-site matrix. Weight normalization is
not needed for this particular error-transfer theorem; the calling
`DensityEnsemble` already supplies it. The error constant is exactly one.

## Verification

The entire source passes pinned Lean 4.33.1 with `autoImplicit=false` and
`warningAsError=true`. It contains no admitted proofs, custom axioms, disabled
linters, or weakened trace norm. The final cross-view coordinate identity is
compiled separately in the consuming final assembly module.

* Strict module build: passed, 3.7 seconds for this module.
* Public theorem audit: all 29 declarations depend only on `propext`,
  `Classical.choice`, and `Quot.sound`.
* Source: 395 lines.
* SHA-256: `c511a922b89b56970007a4ef754281a12874b23263592a63698fc1670de0bd40`.
* Git blob: `8a23ff6e3140f4cbca17facf0f589e898fbd32d6`.
