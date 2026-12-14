# Exact operational conjugate-pair product law

## Completed endpoint

`Extensions/RepetitionOperationalProduct.lean` proves

```lean
pairValue_localTensor Y Z hY hZ :
  pairValue (localTensor Y Z) = pairValue Y * pairValue Z
```

for arbitrary positive complex score matrices on a common finite laboratory
set. Their local dimensions may differ. The theorem includes singular, zero,
and empty-dimensional cases and imposes no supplied multiplicativity premise.

Here `pairValue Y` is the actual quantity defined in
`RepetitionPurification`: the square root of the complex product-vector
support of `localTensor Y Yᵀ`. Under positivity the transpose is the
entrywise conjugate score. Thus the endpoint is the paper's operational
identity `g(Y ⊗ Z) = g(Y) g(Z)`.

## Proof objects and dependencies

`tensorPurification T U` is the literal rectangular matrix

```text
(a, (r,q)) ↦ T (first coordinates of a) r * U (second coordinates of a) q.
```

Its actual Gram matrix is exactly `localTensor (T*Tᴴ) (U*Uᴴ)`.

The auxiliary purifying register is an additional laboratory labelled `none`
in `Option L`, while `some l` retains each original laboratory label.
`tensorSpaceEquiv` explicitly identifies the combined rectangular
purification's local basis with the product of the two separate local bases,
including the purifying register. `rankOne_tensorPurification` proves the
resulting rank-one matrix identity entrywise.

`pairValue_localTensor_eq_purification_norm` applies the actual operational
purification identity and the proved local-basis invariance of the positive
local norm. `pairValue_gram_localTensor` then applies the unconditional
`RepetitionTensorTheorem.positiveLocalNorm_localTensor` theorem to the two
actual positive rank-one matrices. Finally, the positive square roots of
`Y` and `Z` supply their genuine rectangular Gram purifications.

No argument assumes product optimizers, restricts local complex vectors to
real vectors, or replaces the actual support function by a formal symbol.

## Verification

* Strict Lean 4.33.1 direct check passed with `autoImplicit=false` and
  `warningAsError=true`.
* Module build passed in 4.4 seconds.
* 125 source lines and five public theorems.
* All five public theorems were axiom-audited; their only axioms are
  `propext`, `Classical.choice`, and `Quot.sound`.
* SHA-256: `2345fb5fb4a09a13bb993bee7c37d65c30919e1392fd8c391d72987f8eb70b45`.
* Git blob: `d021db22ddb13df1a8a066211f09e2456b33704f`.

The module is frozen. It imports the frozen actual purification and completed
positive tensor theorem modules without modifying either.
