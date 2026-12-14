# General complex-score root-limit completion

`Extensions/RepetitionComplexRate.lean` closes the general complex-score
limit obligation in manuscript `op:control`. The preceding frozen
`RepetitionRate` module defined the regularized supremum for all positive
scores and proved the actual root limit for symmetric scores. This new
module proves the actual limit for every positive complex score:

```lean
RepetitionComplexRate.tendsto_supportRoot_regularized Y hY :
  Tendsto (supportRoot Y) atTop (𝓝 (regularizedSupport Y))
```

There is no transpose/reality hypothesis and no assumed convergence or
logarithmic growth rate. The zero matrix is handled separately by the
already-proved zero-score case.

For a nonzero positive score, actual independent product inputs prove
`support Y ^ n ≤ support (copies Y)` and hence strict positivity at every
copy count. The zero-copy value is proved to be exactly one from the
literal one-dimensional zero-copy registers.

For the positive sequence `a n = support (copies (K := Fin n) Y)`, the
actual support supermultiplicativity makes `u n = -log (a n)` subadditive.
The proved all-copy bound `a n ≤ pairValue Y ^ n` gives an explicit lower
bound `min 0 (-log (pairValue Y))` for every quotient `u n / n`, including
the zero index. Mathlib's `Subadditive.tendsto_lim` therefore applies.

Exponentiating the negative quotient gives the actual nth-root sequence.
`Subadditive.lim_le_div` bounds every positive-copy root by the limit.
Conversely, convergence and the defining supremum bound put the limit
below the supremum. These two inequalities identify the root limit with
the existing `regularizedSupport` definition exactly.

The same module packages the full general operational chain:

```lean
operational_control_chain Y hY :
  support Y ≤ regularizedSupport Y ∧
    regularizedSupport Y ≤ pairValue Y ∧
      pairValue Y ≤ Real.sqrt (support (Y * Y))
```

All original proof modules remain unchanged. The new source passes strict
Lean 4.33.1 with `autoImplicit=false` and `warningAsError=true`.

* 150 source lines; six public theorems.
* Strict module build passed in 4.1 seconds.
* All six public theorems were axiom-audited; their only axioms are
  `propext`, `Classical.choice`, and `Quot.sound`.
* SHA-256: `097599ce7e291ab7f398621ea8f3cabbd412e16242078a155efbd26d4ab11464`.
* Git blob: `f0dd3e82dfea3fdf2535adb9c2cbbc8965704424`.
