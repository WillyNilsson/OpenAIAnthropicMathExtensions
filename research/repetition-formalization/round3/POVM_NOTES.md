# Finite POVM physical bridge and optimization endpoints

## Scope and ownership

OAME-014, specialist II round three, Werner/physical-interface child task.
Only new `RepetitionPOVM*.lean` modules were written. The inherited tensor,
physical repetition, Bell/PPT, observation, and four-laboratory sources were
not changed. The parent integrates shared registries and release evidence.

## Actual objects

`RepetitionPOVM.outcomeEffect M y` is the literal column product of the
finite-alphabet effects `M (y k)` on the grouped laboratory registers.
`probability M ρ y = Re(Tr(ρ * outcomeEffect M y))`. The input set is the
actual convex hull of normalized complex product vector densities, with
arbitrary local entanglement across all copies and finite classical mixtures
across laboratories. `outputSet M` is the image of this input set under the
real-linear Born record map.

POVM positivity and completeness imply `IsProb` for the actual output.
The exact exponential moment is the score of the copied tilted observable
`Σ a, exp(v a) • M a`. The existing all-copy tensor theorem supplies its
conjugate-pair upper bound, including complex effects and odd copy numbers.

## Module interfaces

- `RepetitionPOVM`: effects, Born law, exact normalization, linearity,
  convexity, continuity, moment identity, all-copy moment bound.
- `RepetitionPOVMState`: actual local coordinate changes and independent
  tensor preparation preserve the convex hull of normalized product inputs.
- `RepetitionPOVMClosure`: physical copy equivalences, disjoint-block tensor
  products, finite classical mixtures, compactness and nonemptiness.
- `RepetitionPOVMPair`: explicit normalized complex pair vectors realize
  every positive-product Gram law; convexity realizes its complete family.
  This same-POVM two-column bridge explicitly assumes `M a` equals its
  transpose. The mixed vectorization identity has the order
  `Tr(Cᴴ Z C Y)`, which cyclically equals the required Gram expression when
  `C` is positive Hermitian.
- `RepetitionPOVMProducts`: arbitrary finite indexed independent blocks,
  uniform permutation averages, and midpoint mixtures are actual outputs.
- `RepetitionPOVMFaithful`: uniform classical mixing of normalized global
  product basis densities gives `u(a) = Re(Tr(M a)) / dim`. It is strictly
  positive at every nonzero positive effect and normalized for a full POVM.
- `RepetitionPOVMCompare`: the literal `CountLaw.pairSingleton` and
  `CountLaw.comparison` on `(P × Bool) ⊕ S` are actual physical outputs.
  The faithful singleton reference is constructed from the effects.
- `RepetitionPOVMRestriction`: physical output restriction/extension for
  arbitrary alphabet maps; exact iid KL and support-condition identities
  on a target face; exact histogram-fiber and histogram-mass identities.
  The same density realizes the full and restricted laws.
- `RepetitionPOVMEntropy`: every actual output obeys the normalized-tilt
  Gibbs lower bound, the exact `n * rate` KL lower bound on a positive face,
  and the matching exponential upper bound for exact type probabilities.
- `RepetitionPOVMOptima`: physical subprobability mass bound; finite-cost
  infimum and candidate interface; a faithful iid finite-cost bound for all
  copy numbers; exact finite-cost and infimum face equalities; attained
  physical type maximum and its dual-rate exponential upper bound; exact
  type-maximum face equality; an attained pair variational formula over all
  physical two-copy outputs and its literal two-copy-support dual identity.

## Support and normalization boundaries

Restricted effects are **not renormalized**. A completeness bound
`Σ a, M a ≤ 1` yields actual subprobability reference laws. The Gram and
physical comparison constructions work with those literal masses.

The finite relative entropy is the literal real logarithmic sum. Every
optimization cost carries its explicit `Supports` hypothesis. `finiteCosts`
contains only supported finite costs; `minCost` is its real infimum. The
faithful iid construction proves this set is nonempty whenever every effect
occupied by the target is nonzero. No infinite-cost assertion is inferred
from the real convention `log 0 = 0`.

`finiteCosts_face_eq` and `minCost_face_eq` use a generic set `S` and only
the assumption that the target vanishes outside `S`. These are exact equalities,
not asymptotic comparisons, and do not assume the face reference is normalized.
For exact histograms, `faceCounts`, `countLaw_face`, and `typeMaximum_face_eq`
likewise assume only that the prescribed counts vanish outside the face.

## Full physical pair variational formula

The earlier `PairFace.rate_eq_sInf_physical_pairCosts` optimizes its reference
only over the positive Gram family. That statement alone is narrower than
the manuscript's `stat:pairvar`, whose reference ranges over all actual
physical two-copy outputs. The extension in `POVMOptima` closes this gap.

`physicalPairLaws` is the complete actual output set in pair-array coordinates;
`physicalPairLaws_eq_image` proves exact equality with the coordinate image of
`outputSet (K := Fin 2) M`. The lower-bound theorem permits an arbitrary target
pair probability law, with only its averaged marginal fixed to `r`, against
every such physical reference. It assumes neither symmetry nor positive
semidefiniteness of the target pair law. Gibbs' inequality and the actual
physical moment bound supply this universal lower bound.

`physical_pair_variational_minimum` proves an attained `IsLeast` over the full
physical supported-cost set. The positive Gram optimizer supplies a member
of that larger set, through the explicitly proved physical realization.
`rate_eq_sInf_full_physical_pairCosts` states the resulting equality.
`logMoment_eq_physical_support` and `rate_eq_physical_support_dual` identify
the formal logarithmic moment and rate with the manuscript's
`(1/2) log h(Y(v)^{⊗2})` and its score supremum. The real-effect hypothesis
is retained for this same-POVM identification and the attained upper witness.

These statements cover the paper's finite case, including zero target
coordinates, provided every occupied effect is nonzero. The finite cost
domain keeps the support condition explicit; it does not assert an
extended-real infinite-rate theorem for targets occupying identically zero
effects.

The same-POVM physical Gram and comparison constructions require real
effects in the stated product basis. The general physical moment and KL
lower bounds retain complex effects and use the actual conjugate pair.

## Verification and continuation

All ten modules were developed with the pinned Lean 4.33.1 strict compiler
(`autoImplicit=false`, `warningAsError=true`) against the preserved round-two
compiled closure plus new round-three modules. This is development
compilation, not the clean combined replay or independent theorem audit.
The parent/coordinator owns clean rebuild, axiom inventory, recursive replay,
source binding, claim registry comparison, and publication-intake status.

The final type-law agent consumes these physical interfaces and owns the
uniform asymptotic upper construction and arbitrary-support statement.
The parent owns the count-entropy remainder assembly. No entropy curve,
memory/CEMI recovery theorem, or whole-paper completion is claimed here.

Useful failed approach: direct `Fintype.induction_empty_option` elaboration
for the indexed block theorem exhausted 1.2 million heartbeats. Explicit
`Fin n` induction followed by cardinality reindexing compiled quickly.
The finite-function enumeration also carries decidable-equality instances;
normalizing those instances by `Subsingleton.elim` is needed before some
copy-index reindexing proofs, avoiding long unification attempts.
