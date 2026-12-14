# Actual finite flow achievability

This isolated continuation starts from the frozen rectangular source package
`94d9c3061389bf3445cb24e9261574eeecb84f08`. It owns only
`Extensions/TerminalCorrection.lean`, `Extensions/FlowAchievability.lean` and
its own evidence, task and research brief. No earlier physical source is
edited.

The physical bridge is an actual finite protocol: a complete helper
measurement on the given purification, followed by conditional complete
local Kraus instruments, with a public success flag and exact Bell output.
Its success probability is the mass of a feasible fractional
matching flow. `Filter.lean` contains scalar inequalities and does not supply
these operator constructions.

`TerminalCorrection` constructs a complete decoder for an orthonormal
embedding. Its successful map is the adjoint embedding; failure maps are
rows of the orthogonal-complement projection, placed in a fixed target
basis vector. The failure maps vanish on the encoded subspace. Tensor and
Born-mass identities compose actual local instruments on bipartite inputs.

The flow source constructs uniformly signed, size-K matching success vectors
and a residual diagonal failure ensemble using the existing
arbitrary-purification theorem. The independent `MatchingFlow` workstream
proved that numeric nonnegative row/column-capacity data admits a fixed-size
matching mixture. Its checked checkpoint
`74600cf654e61e714deb4e6823a4fe54a5135182` is carried byte-identically in this
branch, with the original source and object hashes recorded in the evidence.
The checked `flow_achievable` composes that numerical theorem with the actual
helper and terminal operations. This closes the finite achievability
component; the combined supervisor integration replay remains pending.

## Exact finite operation class

`Protocol` contains a finite complete scalar helper family, followed by two
finite local Kraus families conditioned on the helper outcome. Each local
family is complete on its whole input terminal space. `output` contracts the
actual given purification with those operators. `successProbability` sums
the squared norms of the flagged output vectors. `BellAchievable` also
requires a normalized Bell target, total Born mass one, and an actual scalar
multiple of that target at every flagged outcome. The classical flag can
depend on all three recorded outcomes. The two local operator families are
chosen using the helper outcome; their measurement outcomes can be correlated.

For nonnegative normalized `p : A × B → ℝ` and an actual finite
`ψ : A × B → H → ℂ` satisfying `Purifies p ψ`, the theorem takes
`k > 0` and a numeric table `x` satisfying

\[
0\le x_{ab}\le p_{ab},\qquad
\sum_{a,b}x_{ab}=z,\qquad
\sum_b x_{ab}\le z/k,\qquad
\sum_a x_{ab}\le z/k.
\]

It constructs a protocol with exact Bell output on `Fin k × Fin k` and
success probability `z`. The positive-total case derives an ordered matching
mixture from `MatchingFlow.flow_decompose`. The zero-total case uses an empty
success family, so it does not assume that rank `k` fits a terminal dimension.
The original helper space `H` is retained; the construction may add null
outcomes to complete its instrument.

## Verification status

`TerminalCorrection` is checked at source commit
`db1621501a8140766a3ca54b399e7d648a9ab074`. Strict compilation with explicit
`-j1`, `autoImplicit=false` and `warningAsError=true` exited zero and emitted
the object. The separate compiled recursive audit inspected every imported
project declaration and found 170 authored public statements, including
22 new terminal-correction statements, with only `Classical.choice`,
`Quot.sound` and `propext` as axioms.

`FlowAchievability` is checked at proof-source commit
`9725baff440de6fb0e500e13e502e2b1216f444b`, with source SHA-256
`2c6a8e0a30f036a12977e7b794d1fe444672a1ab0d6b0d52c47e49eee7d75736`.
Its strict emitted-object compilation also exited zero with an empty
diagnostic log. The separate recursive compiled audit passed over all
imported project declarations and private helpers: 185 authored public
statements, including 13 new `FlowAchievability` statements, the 22 local
decoder statements and the two independently owned `MatchingFlow` statements.
Only `Classical.choice`, `Quot.sound` and `propext` occur as axioms.

Separate ChatGPT workstreams reviewed the operator class, residual ensemble,
success flag, exact probability and numeric boundary cases. These AI source
reviews are distinct from compiler evidence. The channel workstream refreshed
its review at the exact final source hash above, compared the saved earlier
draft with commit `9725baff`, and confirmed that the later changes were
elaboration repairs with the operation class and theorem signature unchanged.
No independent human expert
review or successful combined supervisor replay is claimed by this isolated
receipt. Heavy compiler work was strictly serialized, with explicit `-j1`.
No dependency or toolchain was changed or rebuilt.

The final fetched preflight observed main
`35a2eb7253d643069a50b07eeb9720ea4f03a4a0` at
`2026-12-14T04:43:47Z`, with no remote reservation overlap on the owned paths.
The inspected main changes did not alter these new modules or the existing
physical source/toolchain dependencies. Source publication and the combined
registration/replay are handled by the supervisor.

## Unformalized next step: a converse for this finite protocol class

The following derivation is a scoped research hypothesis developed by the
physical and channel workstreams. It is preserved for reuse, with its
missing Lean lemmas explicit. It is not a theorem registration, a completed
converse, or a reduction of general adaptive operations to `Protocol`.

Fix `k > 0`, a protocol with target alphabet `Fin k`, a classical flag and
exact flagged Bell outputs. Let `C` and `D` be subsets of the original
terminal alphabets, and put `r = |C| + |D| < k`. Define the rectangle-masked
source by

\[
\psi_R(a,b,h)=\mathbf1_{a\notin C}\mathbf1_{b\notin D}\psi(a,b,h).
\]

Run the **same complete protocol**, with unchanged helper and conditional
terminal operators, on this masked input. It need not be normalized. At a
helper outcome, let `M` be the coefficient matrix obtained from the original
source. The helper action commutes with this terminal-coordinate mask, so
the corresponding matrix from the masked source is
`M_rect = (1-P_C) M (1-P_D)`. The difference is

\[
M_{\rm bad}=M-M_{\rm rect}=P_C M+(1-P_C)M P_D.
\]

This difference has an explicit factorization through the finite index
`C ⊕ D`, of cardinality `r`. For `c ∈ C`, set

\[
U_{a,\operatorname{inl}c}=\delta_{a,c},\qquad
V_{\operatorname{inl}c,b}=M_{c,b}.
\]

For `d ∈ D`, set

\[
U_{a,\operatorname{inr}d}=\mathbf1_{a\notin C}M_{a,d},\qquad
V_{\operatorname{inr}d,b}=\delta_{d,b}.
\]

Then `M_bad = U V`. After local operators `L` and `R`, the bad part still
factors through the same index: `L M_bad Rᵀ = (L U)(V Rᵀ)`. This explicit
construction can avoid a general rank-addition theorem. It must itself be
proved; the final operational result should not assume the factorization.

The independent analytic lemma still needed is the finite entrywise bound

\[
(k-r)\operatorname{normSq}(\alpha)
\ \le\ \sum_{i,j}\operatorname{normSq}
\bigl(\alpha\delta_{ij}-(U'V')_{ij}\bigr),
\qquad U':k\times r,\quad V':r\times k.
\]

An orthonormal basis of `ker V'`, together with rank-nullity and the finite
Bessel inequality, is a possible proof: the kernel has dimension at least
`k-r`, and `αI-U'V'` acts as `αI` on that kernel. No Hermitian, positive or
normal-matrix hypothesis is suggested. The norm must be the displayed sum
of `Complex.normSq` entries. Mathlib's default matrix norm is not implicitly
the Frobenius norm; replacing this sum with that norm changes the claim.

At a flagged branch `β`, the original output is `c_β Bell_k`. Its bad part
has the factorization above, and its residual is exactly the output `v_β`
of the same protocol acting on `ψ_R`. Applying the distance lemma with
`α = c_β sqrt(1/k)` gives

\[
(k-r)\operatorname{normSq}(c_\beta)
\le k\sum_{i,j}\operatorname{normSq}(v_\beta(i,j)).
\]

Sum over flagged outcomes, enlarge the residual sum to all outcomes using
nonnegativity, and apply the actual `protocol_total_mass` identity to
`ψ_R`. Since the Bell vector has norm one, the proposed consequence is

\[
(k-r)\,\mathrm{successProbability}(P,\psi,\mathrm{flag})
\le k\sum_{a\notin C,\ b\notin D}\sum_h
\operatorname{normSq}(\psi(a,b,h)).
\]

This raw rectangle-mass inequality needs no diagonal reduced-state
assumption and no branch renormalization. It is homogeneous even for an
unnormalized input. When `Purifies p ψ` holds, the existing `row_mass`
identity rewrites the right side as `k` times the corresponding rectangle
mass of `p`. The restriction `r < k` gives the informative positive-denominator
cut bound. Zero-output flagged branches contribute zero throughout.

The missing distance lemma, explicit cut factorization and their full
composition remain unformalized here. General adaptive protocols,
max-flow cut-to-feasibility and the fidelity objective are separate targets.

This target is limited to achievability in a fully specified finite
helper-first operation class. Cut-to-flow existence, the rank/adaptive LOCC
converse and the fidelity optimization remain distinct obligations. No
equality against arbitrary adaptive protocols is inferred from a constructed
protocol.

Mathematical and technical work: ChatGPT. Research direction and
orchestration: Willy Nilsson.
