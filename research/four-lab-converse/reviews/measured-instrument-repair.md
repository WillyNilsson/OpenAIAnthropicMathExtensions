# Measured-instrument interpretation error and repair

Date: 2026-12-14

Author of the affected module: `coded_preparation_witness`.
Independent reviewer identifying the issue: `coded_core_design`.

## Finding

The first strictly compiled version of `ObservationMeasuredLOCC.lean`
required integrability of the local effect `Lω† Lω` and of the Choi matrix
of the **continued** branch. These conditions suffice for its proved
CP/TP/PPT upper bound. They do not ensure that the intermediate local
instrument is measurable. Consequently, that first grammar was a sound
algebraic overclass for a converse but was too broad to be described as a
grammar of measurable local instruments.

The same version permitted a different local output type at each outcome
without defining a measurable common output-space interface.

The affected source SHA-256 was
`ae6735ee4dd53f163cb0646ff2af269352bdccffb5a7a9152c52ea2b6515a776`.
This version is superseded and must not be used as evidence for the repaired
operational interpretation.

## Counterexample to the original interpretation

On a probability space choose a set that is not measurable even up to a
null set. Choose `Lω` to be either the identity qubit unitary or the Pauli
Z unitary according to that set, and choose the continuation to conjugate
by `Lω†`.

Then `Lω† Lω = I` at every outcome, and the continued branch is identically
the identity channel. Both integrands tested by the original grammar are
constant and integrable. The intermediate local CP map nevertheless
depends nonmeasurably on the outcome: identity conjugation and Z
conjugation are distinct channels. The continuation hides that defect.

This is the reviewer's mathematical counterexample; this document does
not claim a separate Lean formalization of a nonmeasurable-set example.

## First repair: local density measurability

The supervisor requested a stricter operational definition, implemented
before publication:

- Every continuous node has one common finite local output type `A'` or
  `B'` for its instrument.
- Every node now requires integrability of its actual **local** Choi
  density, `fun ω => choi (sandwich (L ω))` or its right-local counterpart.
- Integrability of the effect and continued-branch Choi density, and the
  actual operator identity `∫ Lω† Lω = I`, remain explicit requirements.
- The natural-number bound on rounds remains part of the inductive type.
- Finite-outcome `FiniteLOCC` retains outcome-dependent local dimensions.
- The more general dependent-dimension integral lemmas remain algebraic
  bounds and are identified as such in the module documentation.

Requiring measurability of the local CP map through its Choi density is
appropriate: a nonmeasurable global phase of a Kraus representative has
no physical effect and need not be excluded when the resulting local CP
map is measurable.

This first repair compiled strictly at source SHA-256
`a9cf36e068a4c88d620adf4e2b96583006aa596aee22928e3581709afe3984cb`.
It excludes the one-node counterexample above. A further limitation of
the recursive definition was then identified by the module author and
independently confirmed by the reviewer.

## Remaining adaptive-policy issue and final scope correction

Membership of the continuations is a pointwise condition
`∀ ω, LocalIntegralClosure n (F ω)`. It does not encode joint
measurability of the selected subtrees or local operations with respect
to all earlier outcome history.

For example, the outer instrument can have constant identity density on
a probability space. For each fixed outcome `ω`, choose a two-step
continuation consisting of a singleton-outcome `Uω` operation followed
by its inverse. Each singleton instrument is integrable at that fixed
node. If `Uω` is selected nonmeasurably between identity and Z, the
history-dependent policy is not measurable, yet its composite channel
`Fω` is identically the identity. The outer continued Choi density is
therefore constant and meets the constructor's integrability condition.

The final identity channel also has an ordinary measurable realization,
so this example does not invalidate the proved channel or PPT bound.
It shows why the recursive evidence must not be presented as an encoded
globally measurable protocol tree.

Before final source freeze, the inductive was consequently renamed from
`MeasuredLOCC` to **`LocalIntegralClosure`**, including its member theorems.
The file and namespace remain `ObservationMeasuredLOCC` for coordination.
The header now calls it a recursive channel/integral converse class with
nodewise local-density conditions and pointwise continuations, rather
than a certified adaptive LOCC policy language. The first repair's
common output types and local Choi integrability remain in place.

## Checking and final scope

The final corrected source SHA-256 is
`5f2e504471a93c1c55f8f7b430f486894c0004cd78ddeb560474436bf13e57c8`.
The command

```text
python /workspace/scratch/82c5879e09ef/compile-converse.py ObservationMeasuredLOCC
```

completed with exit code 0 after the repair, using
`-DautoImplicit=false -DwarningAsError=true`.
The combined audit and fresh replay remain the supervisor's separate
registration gate; this module compilation is not presented as that gate.

The corrected theorem proves CP, TP and complete PPT preservation for
the depth-bounded recursive local integral class. Its upper bound is
sound, and its matrix-valued integrals are actual Bochner integrals with
their relevant integrability conditions. It does not prove representation
of every abstract continuous CP instrument by a Kraus density, nor does
it encode globally measurable adaptive policies. Both boundaries must
remain explicit. The separate `FiniteLOCC` theorem and the universal PPT
converse were unaffected by either interpretation issue.
