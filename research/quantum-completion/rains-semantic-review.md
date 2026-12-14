# Read-only semantic review: finite Rains program

## Finding

No channel-class, input-dimension, partial-transpose, target-overlap or objective-normalization mismatch was found in the reviewed finite distillation chain. The main `rains_finite_optimum` theorem is an attained maximum over all allowed operational maps for arbitrary separate finite input laboratories `A×B`, target rank `M≥2`, and a positive input of trace one. `rank_one_optimum` correctly handles `M=1` separately at the level of maxima.

This is an AI semantic review, not independent human expert review. The reviewer authored the compactness module but did not author the dual, constructive channel or finite operational equivalence. The root-owned combined compile/axiom/fresh-replay gate is separate evidence.

## Checked identifications

1. `dual F E` uses the full complex trace pairing. `trace_pairing` proves `Tr(dual(F,E) rho)=Tr(E F(rho))` for every complex matrix. The explicit Kraus identity gives `dual F E = sum K† E K` for CP maps, so this is the physical Heisenberg dual on the operational class. Positivity and unitality are derived, not assumed as extra hypotheses.
2. The new partial transpose and `transposeConjugate` support independently chosen `A,B,C,D`; there is no hidden identification of Alice's and Bob's input dimensions. `dual_partialTranspose` proves the exact `Γ_in ∘ F* ∘ Γ_out` relation. Trace preservation of the transpose conjugate follows from the trace invariance of the actual partial transpose.
3. The constructive Choi matrix is `Tᵀ ⊗ Phi_M + (I-Tᵀ) ⊗ omega_M`. The ordinary transpose on the effect is necessary for the Choi convention and gives the physical probability `Tr(T rho)`, not `Tr(Tᵀ rho)`. The code proves that action explicitly.
4. `omega_M=(I-Phi_M)/(M²-1)` is positive, normalized and orthogonal to the target for `M≥2`. The signed constraints `−I/M ≤ Γ(T) ≤ I/M` yield positivity of the actual partially transposed Choi matrix by its two swap sectors. Complete positivity is quantified over every finite ancillary space through the existing Kraus core.
5. The objective `Third.rt(Phi_M * F(rho))` is the pure-target **squared** fidelity/Bell overlap, with no factor of `M` or input dimension. It equals `Third.rt(T*rho)` exactly. Positivity and unit trace of `rho` put the optimum in `[0,1]`; attainment follows from compactness of the literal matrix test set.
6. The converse pulls `Phi_M` back using the actual dual. `0≤T≤I` follows from positive unitality; the partial-transpose bounds follow from the positive unital dual of the transpose-conjugated map and the target's signed swap bound. The converse quantifies over every operationally allowed map, not only the constructive test-and-prepare maps.

## Rank-one distinction that must remain explicit

The restriction `[Nontrivial K]` in `operational_fidelity_iff` is mathematically necessary for equality of **all attainable objective values**. At `M=1`, the feasible test `T=0` has objective zero on a normalized input. Every trace-preserving output into the one-dimensional target space is nevertheless the unique normalized state, whose Bell overlap is one. Therefore extending that value-by-value equivalence to `M=1` would be false.

The current source avoids the false extension. `rank_one_optimum` uses the identity test and constant preparation to attain one on both sides, and bounds every feasible test and every allowed channel by one. This is the correct equality-of-maxima endpoint. It never uses the singular denominator `M²-1`.

## Scope

These modules formalize the known finite Rains theorem and its endpoint. They do not prove a new asymptotic distillation-rate formula, computability of the regularized rate, an analytic envelope, an effective inverse/boost lemma, or the relation between all possible asymptotic error conventions. Those remain separate claims.

## Source snapshots

| Source | SHA-256 |
| --- | --- |
| `Extensions/PPTChannelDual.lean` | `ffc9390b8d01244763982746364ec5378b5f13633643fcb013f4c3f8795a2822` |
| `Extensions/PPTDistillationChannel.lean` | `159b7bfd246b8b82b65492cda092f46eee0ee227e2da7c5684eb27ad6f1882c8` |
| `Extensions/PPTTestCompactness.lean` | `32c85050da321d3d8755d16994f17eff0445e3242caaffdd2024918dc2b14cc0` |
| `Extensions/PPTDistillationFinite.lean` | `cc1e37f732f4f693e98accf2dd68a1039f949d5428b5035695a2fa965d1b26c8` |
