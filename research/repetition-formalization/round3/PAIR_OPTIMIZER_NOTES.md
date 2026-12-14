# Round 3: pair optimizer, physical Gram family and support faces

## Implemented modules

- `Extensions/RepetitionPairOptimizer.lean`: finite compact-convex Sion optimizer;
  coordinate derivative gives the exact prescribed marginal; diagonal exponential
  congruence preserves PSD; normalized PSD marginal implies `r_i² ≤ μ_ii`.
- `Extensions/RepetitionPairDuality.lean`: exact finite KL identity, attained
  Legendre optimizer, and the pair-cost infimum formula, including subprobability
  reference arrays.
- `Extensions/RepetitionPairFamily.lean`: actual positive local coefficient
  matrices, compact convex physical Gram family, positivity/symmetry/PSD, total
  mass equality or upper bound, one strictly positive diagonal witness, and exact
  equality of its moment maximum to the actual conjugate-pair support. The direct
  physical optimizer discharges every generic set hypothesis.
- `Extensions/RepetitionPairFace.lean`: restriction as a linear image of the
  physical family, full-alphabet lift of the optimizing face law, preservation of
  finite KL and marginal, the original all-score rate identity, and the physical
  pair-cost infimum theorem for arbitrary target laws.

All four modules compile under the pinned development compiler with
`autoImplicit=false` and warnings as errors. Printed principal theorem audits
contain only `propext`, `Classical.choice` and `Quot.sound`. Combined clean replay
and release registration remain the parent agent's responsibility.

## Proof decisions

For `r_i > 0`, use Sion on

`F(v,Q) = Σ_ij Q_ij exp(v_i+v_j) - 2 Σ_i r_i v_i`.

A single admissible Q with positive diagonal makes this coercive in every score
coordinate. The source proves an explicit exponential tangent lower bound and
constructs a finite score box whose boundary lies above the zero-score value.
Thus a compact saddle lies in the box interior. Ordinary one-coordinate
differentiation gives `Σ_j Q_ij exp(v_i+v_j) = r_i`; summing yields normalization
of the tilted pair law and the moment upper bound for every admissible Q.
No subgradient, optimizer or coercivity premise is supplied.

The physical family is the convex hull of

`Q_ij = Re Tr(M_i C M_j C)`, `C = ⊗_l X_l`, `X_l ≥ 0`, `||X_l||_HS = 1`.

Compactness follows from the actual finite matrix tester set. The positive
diagonal witness is `X_l = I/√dim(H_l)`, so its i-th diagonal is a positive scalar
times `||M_i||_HS²`. Parent `RepetitionPositivePair.positive_pair_attained` proves
the family moment maximum equals the true support for the conjugate pair. The
same-POVM two-copy bridge requires real/transposition-invariant effects and is
provided separately by `RepetitionPOVMPair.family_mem_outputSet`.

Zero target labels require genuine support-face reduction: restricted effects
need only sum to at most I, and the reference pair arrays are subprobabilities.
The Sion optimizer therefore has a subprobability version from the outset.
Restriction commutes with the physical convex hull, so the optimized face Q has
a full physical lift. Its normalized tilt is extended by zero; support, exact
KL and the target marginal all survive.

To identify the original full-score rate, extend the finite face score v by
`log t` outside the face. For `A ≥ max_i exp(v_i)` and `t > 0`, the source proves
the uniform estimate

`fullMoment(Q) ≤ faceMoment(Q) + 2 A t + t²`.

The mass upper bound makes this estimate uniform over the entire physical
family. A full-alphabet Gibbs bound gives the opposite inequality. Sending
`t = 1/(n+1)` to zero proves equality of the original Legendre supremum and the
attained face value; no minus-infinity scores or unproved limit interchange are
used.

## Exact scope and limitations

The arbitrary-target physical theorem assumes only that every positively
occupied effect is nonzero. Empty local Hilbert spaces are excluded by explicit
`Nonempty` instances. The finite KL formula explicitly requires `Supports P Q`;
an extended-value infinity convention for unreachable occupied labels is a
separate wrapper, not silently encoded by Lean's total real logarithm.

The optimizer and exact pair variational formula are complete components. The
manuscript's bounded total relative-entropy/type-law remainder additionally
needs the actual repeated-pair count construction, local lower estimate,
symmetrization and entropy averaging being developed by the other agents.

The initial attempted route through subgradients/Fenchel duality was replaced
by compact Sion plus elementary coordinate calculus. The initial full-probability
formulation was insufficient on support faces; the source now retains both the
full-probability convenience wrappers and the necessary subprobability theorem.
