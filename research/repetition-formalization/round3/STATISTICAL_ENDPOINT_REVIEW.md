# Read-only statement assessment: `stat:main` and `stat:pairvar`

## Scope and evidence

This is an AI semantic read-through of the final statistical endpoint statements
against `notes/repetition.tex`, not an independent human review or a replacement
for the clean kernel gate. The assessed proof source is the local freeze
`b3cbf8c33efd8517d0ff895ed010707eb30ad179`. A read-only Git comparison found no
changes from that freeze in the assessed pair-duality, face, physical-optima or
type-law modules. No proof or configuration files were edited during this
assessment. The combined clean verification was still running when this note
was written.

**Finding: no concrete remaining statement mismatch was found for the two
requested claims on their finite supported domain.** The explicit exclusion
of a target occupying an identically zero effect remains the stated scope
boundary. This assessment does not certify the separate binary-threshold
corollary `stat:binary` or other manuscript claims.

## Rate and physical objects

The manuscript defines `Y(v) = Σ_a exp(v_a) M_a` and
`J(r) = sup_v [r·v - (1/2) log h(Y(v)^{⊗2})]`.

`RepetitionPOVMOptima.rate_eq_physical_support_dual` identifies the implemented
rate with exactly this expression. Its intermediate
`logMoment_eq_physical_support` uses actual same-POVM two-copy support through
`copies (K := Fin 2)`. Thus the endpoint's rate is no longer merely a dual
quantity for the positive Gram subfamily. The transpose-invariance hypothesis
is retained when replacing the conjugate pair by two identical copies.

The output domain is literal Born probabilities of `outcomeEffect M y` for
states in `separableStates` on the laboratory registers `K → H_l`. Each local
register is an unrestricted complex vector space across all its columns;
separability is across laboratories. Real effects therefore do not impose real
inputs or separability between copies. Classical finite mixtures are included.

The final statements assume positive effects with `Σ M_a ≤ I`. A complete
POVM, as in the manuscript, satisfies this bound. This generalization is useful
for support faces and does not narrow the manuscript's complete-POVM case.
Normalization of actual full-POVM output laws is proved in the POVM interface.
The explicit finite, nonzero local dimensions agree with the manuscript's
global finite-dimensional complex Hilbert-space convention.

## `stat:main`: relative entropy

`RepetitionTypeLaw.bounded_relative_entropy` has the quantifier order

`fixed M, fixed normalized r → ∃ C ≥ 0, ∀ n, n J(r) ≤ minCost_n ≤ n J(r)+C`.

The constant is uniform in n. The lower bound includes every natural n, and
the upper bound includes the finitely many early n as well as both parities.
This is stronger than the manuscript's stated `n J(r)+O_r(1)` remainder.

`minCost` is the infimum of all finite supported costs over the actual physical
output set. It is not an optimization over a supplied numerical family or a
restricted ansatz. A faithful physical iid candidate proves this finite domain
is nonempty whenever every occupied target effect is nonzero. Its lower
boundedness is also proved, so Lean's real `sInf` is used on a genuine finite
cost domain. The explicit `Supports` condition prevents the total real
logarithm at zero from silently changing the KL convention.

Zero target coordinates are included. Both the original all-score rate and
the entire finite physical cost set agree exactly with their support-face
versions. The resulting comparison uses actual physical independent pair
blocks, bounded singleton blocks, a shared permutation and a faithful iid
mixture. No optimizer, diagonal bound, local-limit estimate or physical
feasibility premise remains in the final theorem type.

## `stat:main`: exact empirical types

`RepetitionTypeLaw.type_probability_bounds` quantifies over each actual
histogram k satisfying the exact equalities `k_a = n r_a`. This is the
count-vector formulation of the manuscript's integrality condition. The event
mass is the literal pushforward by `wordCounts`, not a supplied surrogate.

For `s = card(positiveSupport r)`, the theorem gives

`exp(-n J(r) - ((s-1)/2) log n - C) ≤ typeMaximum(M,k) ≤ exp(-n J(r))`

at every sufficiently large eligible n. The explicit polynomial lower factor
implies the requested `exp(-n J(r)+O_r(log n))` form. The lower bound is positive,
so taking a logarithm on these eligible types is legitimate. The physical
maximum is attained, as separately proved by `typeMaximum_attained`.

Exact histogram/site reindexing and full-alphabet/support-face equalities are
proved. The support dimension in the prefactor is therefore s rather than the
number of unused labels. Both odd and even n are covered by the explicit
`n = 2N+f` partition with `f=s` or `s+1`.

## `stat:pairvar`: all physical pair laws and attainment

`physicalPairLaws` contains exactly the pair-array coordinate transforms of
**every** actual two-column output law; `physicalPairLaws_eq_image` establishes
that equivalence. Membership does not restrict Q to a positive Gram law.

`physicalPairCosts` ranges over every normalized pair probability P whose
average of the row and column marginals is r, and every Q in that full physical
pair set, with finite supported cost `KL(P,Q)/2`. The definition does not impose
symmetry or positive-semidefiniteness on arbitrary competing P.

`physical_pair_variational_minimum` proves that J(r) is an `IsLeast` element of
this full cost set. This simultaneously proves a universal lower bound and
an attaining witness. The witness comes from the positive Gram subfamily,
but the lower bound is proved against all physical Q and all eligible P.
`rate_eq_sInf_full_physical_pairCosts` then states the exact infimum identity.
The factor one half and the average-marginal constraint match the manuscript.

The finite supported formulation is appropriate on the declared reachable
target domain, where an attaining finite witness exists. An explicit
extended-real theorem assigning infinity to unreachable occupied labels is
outside the present scope, as already documented in the source and handoff.
