# Next central target: the low-source operational bound and optimal size

The coded-state, geometry and exact observation-threshold implementation is now present. Its current checking status and exact source evidence are in [README.md](README.md) and [claims.json](claims.json). This document records the remaining proof obligations, not additional verification claims.

## What the completed implementation supplies

The same `codedCore` matrices equal the actual uniform phase-record preparation. Their labelled versions are `rationalCorePlus` and `rationalCoreMinus`, with positive labels selecting type zero in the plus state. They have derived positivity, trace one, common proper reductions and global spectrum. The observation endpoint covers C-only equality through k and four-independent-frame inequality at k+1, with an invariant Hermitian witness.

The actual complete local measurement-and-correction protocol maps type zero exactly to the full Bell projector. The labelled plus source achieves Bell overlap at least `1-1/(R-1)`, hence `1-d^-2` at `R=d^2+1`. The Kraus completeness and explicit four-local factorization are available for reuse. Every outcome is included.

## 1. Prove the central low-source upper bound directly

Proposed reuse status: **hypothesis** pending a compiled coded-state implication and full protocol inclusion. Independent mathematical reviews support this route, but those reviews do not transfer the existing channel library’s proof status to the new converse.

The main theorem needs a universal upper bound, with

\[
f_H=\frac1d\sum_u 2^{-\operatorname{wt}(H^{\mathsf T}u)}.
\]

It does not require the exact type-one decoder optimum or its attainment first. The most direct next endpoint is a partial-transpose Bell bound for every allowed channel applied to the same actual coded source.

An independently reviewed candidate route uses partial transposition on B,D. If the partially transposed transform of a channel is completely positive, the Bell target's partial transpose is the swap divided by d, giving

\[
\operatorname{Tr}(\Phi_d\Lambda(\rho))
\le\frac{\|\rho^{\Gamma_{BD}}\|_1}{d}.
\]

For the actual core, write `Q_u = R_(1,u)^(Γ_D)`. Then

\[
W_1^{\Gamma_{BD}}
=\frac1{dL}(F_{AB}\otimes I)\operatorname{diag}_{(a,b)}Q_{a+b}.
\]

An inactive coordinate contributes trace norm 16 and an active coordinate contributes 8, so the intended exact value is

\[
\|W_1^{\Gamma_{BD}}\|_1
=\sum_u2^{-\operatorname{wt}(H^{\mathsf T}u)}=d f_H.
\]

A general trace-norm library may be unnecessary. Build the actual block-diagonal positive majorant M with `M ± W1^(Γ_BD)` positive semidefinite and `trace M = d f_H`, using the existing partial-transposed rank-one helper Bell factors and commuting sign unitary V. The explicit Gram certificate is

\[
M\pm X=\tfrac12(I\pm V)M(I\pm V)^\dagger,
\quad X=W_1^{\Gamma_{BD}},\quad V^\dagger=V,\quad V^2=I,\quad VM=MV.
\]

Combine positivity of the transformed channel and `I ± swap` with trace monotonicity. These are proof targets; this document does not register them as formalized.

### Reuse existing checked channel infrastructure

The same repository already contains useful primary implementations:

- `Extensions/BellChannelCore.lean`: Choi-to-Kraus factorization, `completely_positive`, and `trace_preserving`.
- `Extensions/BellPPTChannel.lean`: `PPTChannel`, `pptChoi_action`, and `transpose_completely_positive`.
- `Extensions/BellChannelInput.lean`: `bell_pt`, identifying the partial transpose of the normalized Bell projector with `swap/d`.
- `Extensions/BellCompletion.lean`: `one_add_swap_nonneg` and `one_sub_swap_nonneg`.
- `Extensions/Third.lean`: `pt_filter`, `trace_move`, `tr_nonneg` and `tr_mono`.
- `Extensions/TerminalCorrection.lean`: `reset_complete` and `pair_complete`, useful for the full-size product-output lower bound.
- `Extensions/InstrumentRefinement.lean`: finite Kraus refinement with completeness and unchanged unconditional coarse output.

The unlabelled core regrouping `(B×D)|(A×C)` has equal local basis `Bits I × Helper J`, fitting the existing square-input `PPTChannel` interface. **Orientation matters:** `Third.pt` transposes the first factor, whereas `ObservationCodedWitness.partialTransposeD` transposes the second helper. Use the displayed BD-first grouping and prove its entrywise connection to the existing coded matrix; do not identify the two operators by notation alone. A bridge between `BellChannelInput.bell` and the existing `phaseBell 0` is also required. Pin and include every reused source/dependency in the new combined audit and replay; importing a cached proof alone is not the registration gate.

### Preserve the actual operational class

The endpoint must cover the manuscript's actual finite-round LOCC convention, including permitted ancillas, adaptivity, discarding and classical outcomes. Complete product-Kraus maps give a concrete interface: transposing B,D replaces those local factors by entrywise conjugates and preserves global completeness. A finite-round protocol-to-channel bridge or a justified broader PPT-preserving envelope remains necessary. The source phase-record proof explicitly discusses integrating over outcomes if continuous-outcome instruments are allowed. If finite outcomes are used initially, prove any extension required for that convention before claiming the broader optimum.

## 2. Carry the upper bound through C's label

The label is in untransposed C, so partial transposition keeps its blocks separate. Equivalently, restrict any allowed channel to a fixed local label insertion at C, then apply the unlabelled core bound. The type-zero branch has Bell overlap at most one. For negative-label mass b_* this gives the main theorem's sufficient estimate

\[
F_{\rm low}\le f_H+b_*(1-f_H)\le f_H+b_*.
\]

The label bias supplies `b_* ≤ 1/(R-1)` for the existing rational family. A complete product-reset protocol supplies the independent lower bound `1/d`. Together with the already formalized high-source decoder, this closes the operational inequalities once the good-code bound is supplied.

The exact type-one erasure decoder and both exact weighted optimal-fidelity identities can follow later. They are required for the stronger exact `codefidelity` lemma, but should not displace completion of the central upper bound and the simultaneous size claims.

## 3. Supply the actual good code

For `|J|=4|I|`, prove existence of a binary H for which

\[
\sum_{u\ne0}2^{-\operatorname{wt}(H^{\mathsf T}u)}
\le(d-1)(3/4)^{4n}\le(81/128)^n<1.
\]

Uniform independent binary columns give the expectation. Derive full row rank from this strict bound: a nonzero left-null vector alone would contribute one. This produces the actual code needed simultaneously by the observation witness, operational bound and dimension count. Do not supply the good weight profile as a new hypothesis in the claimed existence theorem.

## 4. Complete optimal labels and dimensions

The rational labels currently formalized are sufficient for an arbitrary exact observation threshold and the high-source Bell bound. They do not prove the manuscript's polynomial helper dimension. Formalize the optimal real-label construction, its positive probabilities, signed power cancellations, bias and size. Then instantiate the same coded-state interfaces and prove

\[
\dim D=d^8,\qquad \dim C=O(k^3d^{12}).
\]

The general signed-label Haar theorem retains an explicit stable-dimension condition. Discharge it for the chosen real-label construction or prove the required extension; do not remove it by assumption.

## Further exact statements after the central theorem

The type-one erasure decoder, its exact rank/coset success probability and optimal fidelity f_H remain unformalized. The k≥5 necessity direction of Proposition 69, using the fourth- and fifth-order crossed-cycle witnesses, also remains open. These should follow completion of the operational separation and dimension claims above.

## Registration gate

For each completed central endpoint: compare its full theorem type with the manuscript, compile the complete composed project, inspect every declaration and axiom dependency, replay the full imported closure in a fresh process, and bind the actual checked input bytes to the published source commit. The supervisor owns integration and external publication. The whole Theorem 67 remains incomplete until all its simultaneous claims are discharged.
