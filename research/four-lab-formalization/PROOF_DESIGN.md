# Actual labelled-state contraction bridge

Source: `research/observation-thresholds/observation.tex`, Proposition 69 and the
P1 handoff in `research/observation-thresholds/README.md`, both at commit
`0ea48977eb5831fd03b8fa08d5ce628e680fb21a`. Coordination: issue #12.

## First complete theorem

Let `E`, `H` be arbitrary finite basis types, and let `rho false`, `rho true`
be arbitrary complex matrices indexed by `E × H`. Assume their helper partial
traces agree, entry by entry on `E`. For the explicit rational labels
`ObservationComparison.Tag R k`, define the actual block diagonal matrices

```
omegaPlus  (e, (l,h)) (f, (l',h')) =
  if l = l' then tagProb l * rho (choice l) (e,h) (f,h') else 0
omegaMinus (e, (l,h)) (f, (l',h')) =
  if l = l' then tagProb l * rho (!choice l) (e,h) (f,h') else 0.
```

`ObservationComparison.choice` is `true` for a positive signed label. To match
the manuscript convention `T_i = 1` for a negative signed label, instantiate
`rho true = W_0` and `rho false = W_1`. Then the names above match the manuscript
`omega+` and `omega-`, including the later high/low fidelity orientation.

For every finite copy-index type `I` with `card I ≤ k` and every permutation
`pi : Equiv.Perm I`, prove equality of the matrices indexed by `(I → E)` whose
`x,y` entry is

```
sum (h : I → (Tag R k × H)),
  product (i : I), omega (x i, h i) (y i, h (pi i)).
```

This explicitly keeps the entire operator on all other systems open. The same
permutation acts on the entire enlarged helper basis `Tag R k × H`; no tag/data
frame separation or independent copy averaging occurs in this statement.

## Derived proof, with no assumed contraction formula

1. Define finite entrywise helper partial trace, labelled matrix, and open
   permutation contraction.
2. Quotient copy indices by `Equiv.Perm.SameCycle`. Reindex finite products and
   sums to derive factorization of the contraction over orbit fibres.
3. On a transitive orbit, split helper assignments into label/data functions.
   An unequal pair of adjacent labels makes the actual matrix product zero.
   Transitivity then forces one common label per orbit. Derive the exact
   weighted sum of core contractions with weight `p label ^ card orbit`.
4. On a singleton orbit, the contraction is a helper partial trace; use the
   stated equality of reductions to eliminate dependence on core choice.
5. On every other orbit, its size is between 2 and `k`. Apply the existing
   `ObservationComparison.blind_assignments` (complexified entrywise) or its
   one-orbit specialization to the derived weighted core contraction.
6. Multiply the proven orbit equalities, preserving arbitrary open entries.

## Evidence boundary

The algebraic theorem is meaningful for arbitrary complex matrices; positivity
and unit trace are not needed for its validity. If added, density-matrix
properties must be established from actual block diagonal matrices and explicit
`tag_distribution`, not included as unchecked numerical hypotheses.

The full whole-helper Haar identification is now supplied by the independently
developed `ObservationTensorInvariant`, `ObservationTensorBlocks`,
`ObservationUnitaryHaar`, and `ObservationTensorHaar` modules. The final
`ObservationFourLabBlindness.tagged_haar_blindness` theorem connects that
identification to the same actual normalized positive tagged states. It has
compiled strictly with only standard axioms. The root's clean combined build,
all-declaration audit and full imported-closure fresh replay have now passed;
see `verification/verification.json` and its source-binding record.

The specific coded core states' physical properties, the first opposing-cycle
witness, equal spectra and all proper marginals, and actual operational
Bell-fidelity bounds remain separate. This does not verify the full Theorem 67.

## Checking plan

Use the repository-pinned Lean 4.33.1 and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Compile the imported source from the
exact commit into this isolated directory, then compile the new module using
`-DautoImplicit=false -DwarningAsError=true`. Retain exact commands, outputs,
theorem types and standard-axiom audit. Independent clean replay follows only
after a successful proof, with the compiler slot coordinated with the parent.

## Checked component status

The actual-matrix orbit factorization, orthogonal-label cycle expansion,
singleton elimination, and rational-label open-contraction equality have now
compiled with the stated strict flags. The same matrix objects are connected to
positive semidefiniteness, trace one, and their common actual helper reduction
in `ObservationLabelDensity.tagged_reversal_physical`.

The explicit tag register has cardinality at least `k`; trace-one normalization
of a core matrix already forces a nonempty original helper. Thus the enlarged
helper's dimension bound required by the stable-range commutant theorem is
discharged for the actual construction. A separate general-label endpoint,
`ObservationLabelMoments.openContractions_of_signed_moments`, takes precisely
the manuscript's signed power-sum equations and derives the same actual-matrix
conclusion.

Every project declaration in the final composed closure has now passed the
standard-only axiom audit, including private and generated declarations.
The clean source build and one full imported-closure fresh kernel replay both
passed. The evidence is preserved in `verification/`; the earlier component
builds and interrupted redundant development replay are not used as the final
success certificate. LeanChecker uses the Lean kernel in a separate process,
not an independently implemented external verifier.

## End-to-end lower-order physical endpoint

`Extensions.ObservationFourLabBlindness.tagged_haar_blindness` is now strictly
compiled. Its only mathematical hypotheses are finite other-system and helper
bases, `R > 1`, positivity and trace one of the two original core matrices, and
equality of their helper partial traces. For the same `taggedPlus` and
`taggedMinus` objects, it concludes positivity, trace one, a common enlarged-
helper reduction, and equality of the complete Haar-averaged joint `m`-copy
matrices for every `m ≤ k`.

The Haar measure is canonical and normalized on the actual matrix unitary group
of `Tag R k × H`. The integrand is conjugation by the identity on the complete
retained system tensored with `U` raised to its collective tensor power. There
is one `U` for all copy positions. No retained-system index is traced. The
stable dimension bound is derived from the explicit tag cardinality and the
original trace-one condition; the final physical endpoint has no dimension,
commutant, measure-normalization, integrability, or assumed-contraction premise.

The general real-label theorem
`jointTwirl_labelled_eq_of_signed_moments` takes exactly the signed power-sum
equations from order two through `k` and transparently retains the stable
dimension hypothesis. Neither theorem assumes equality of the first signed
moment. Its absence is essential: singleton cycles are instead eliminated by
the original common reduction, preserving the label bias used by the later
Bell-fidelity separation.

The physical-wrapper source SHA256 is
`571434542b16d65354fcffcf4102f3e84c843e92b0b8fddfcfa8dbb07b79bbaa`.
Both exported theorem axiom audits are exactly
`[propext, Classical.choice, Quot.sound]`. The strict compilation log is
`verification/ObservationFourLabBlindness.log`. The root completed the final clean build,
all-declaration audit and fresh-closure replay, and records the precise
source-commit binding separately.
