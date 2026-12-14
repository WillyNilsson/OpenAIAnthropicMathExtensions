# Rectangular finite helper entropy

This isolated task extends the attained intrinsic finite helper entropy
optimum from a common square alphabet to finite unequal terminal alphabets.
It begins at `7128a410ccfd9c31536ae1d9ff149e34763ca209` and preserves the
existing physical modules byte-for-byte.

The checked construction embeds `A` and `B` isometrically in `A ⊕ B`, proves
reduced-density entropy invariance under the actual local operators, and
transports the entire finite helper score set in both directions. For the
reverse direction, zero support of the mean density confines every
positive-weight branch to the original rectangle. Zero-weight branches are
handled separately. A second transport identifies the graph costs on the
original rectangular positive support with the square padded objective.

## Exact result

`Extensions.RectangularHelper.graph_entropy_assistance` quantifies over
finite nonempty terminal alphabets `A` and `B`, an arbitrary finite helper
alphabet `H`, every nonnegative normalized table `p : A × B → ℝ`, and every
actual coefficient array `ψ : A × B → H → ℂ` whose terminal reduced density
is `diag p`. It gives a real number that is simultaneously the greatest
intrinsic finite helper score and the least graph-entropy cost on the
original rectangular positive support. It has no supplied Schmidt-data
premise and does not require equal terminal dimensions or full support.

The score domain uses actual normalized vectors `u_z : A × B → ℂ`,
nonnegative weights summing to one, and a complete realization on `ψ`'s
own helper space. The score is the weighted spectral entropy of the actual
left reduced densities. The graph domain is the convex hull of indicators
of occupied subsets whose pairs share a row or a column. Its cost is
`-∑ e, p e * log (q e)`, with `q e > 0` on the occupied support. All
entropies use natural logarithms.

| Theorem | Claim correspondence |
| --- | --- |
| `entropy_localAction` | Intrinsic reduced-density entropy is invariant under arbitrary actual finite local isometries, without normalized-input or supplied-Schmidt premises. |
| `padding_localAction` | Zero extension is precisely the coefficient action of the two explicit local isometric embeddings. |
| `purifies_padding`, `branch_padding` | Padding acts on the terminals and leaves the actual helper index unchanged; coefficient contraction agrees. |
| `occupied_branch` | Every positive-weight padded branch has zero amplitude outside the original rectangle. |
| `state_scores_padding` | The entire original rectangular score set equals the padded square score set. |
| `costs_padding` | The original rectangular stable-set cost set equals the padded square cost set. |
| `graph_entropy_assistance` | The checked square optimum composes with both equalities to establish the original rectangular attained optimum. |

The local coefficient action is `L * U * Rᵀ`. Orthonormal columns of `R`
give `Rᵀ * (Rᵀ)ᴴ = I`, hence the new left density is `L * ρ * Lᴴ`.
The previously checked rectangular characteristic-polynomial identity
then proves entropy preservation, including the extra zero eigenvalues.
The construction uses the convenient common space `A ⊕ B`; no minimal
ancilla or dimension-efficiency claim is made.

In the reverse score direction, a zero diagonal of the average ensemble
forces the corresponding amplitude of each branch to vanish. For positive
weights this forces the normalized vector itself to vanish there. Its
restriction is therefore normalized and has the same entropy. A zero-weight
branch is instead replaced by a normalized product basis vector. Its
amplitude and score contribution remain zero. The exact ensemble-realization
theorem then constructs a complete instrument on the original helper.

## Verification and provenance

The entire module strictly compiled with `autoImplicit=false`,
`warningAsError=true`, and one compiler thread, producing an object. A
separate compiled-environment audit checked every imported project
declaration, including private lemmas and definitions. It found 142 authored
public theorem statements in that imported closure, exactly 23 from this
module. Both commands exited zero. Only `Classical.choice`, `Quot.sound`,
and `propext` occur.

The exact isolated proof-source commit is
`d3ce4f197aa32140d7bb28a954d5b432e05718fc`, with source SHA256
`7f01c3b1cbad8f104006e994d6a624f180af38e93bef803ab8cee1a1c2a1fb05`.
The [evidence receipt](RectangularHelperEvidence.json) contains all 23 exact
compiled statement types and source, object, audit and dependency hashes.
All eight imported physical source modules, the pinned toolchain and the
dependency manifest were checked byte-identical to the previously verified
physical checkpoint before its objects were copied into a private build.
No dependency rebuild or existing Lean-source change was made.

The channel workstream's separate read-only AI review was refreshed at the
exact final source hash. It found no conceptual defect in the local-action
conjugation, entropy invariance, or reverse score-set transfer. The reverse
direction constructs a complete realization on the original purification
and original helper space. It does not assume an inverse instrument,
enlarge the helper, or require positive outcome weights.

This candidate is separate from the frozen root666 release. Supervisor
registration, combined compilation and a fresh kernel replay remain pending;
the isolated audit does not substitute for that gate. No independent human
expert review is claimed.

## Remaining boundaries

The scope is the existing `RealizesFrom` domain: finite complete helper
realizations of normalized pure outputs, with additional null completion
outcomes, and their intrinsic reduced-density entropy. Equality of score
sets does not assert preservation of instrument identity or outcome count.
Adaptive LOCC, comparisons of
mixed coarse-outcome objectives, finite success/fidelity flow and asymptotic
claims remain separate obligations.

Mathematical and technical work: ChatGPT. Research direction and
orchestration: Willy Nilsson.
