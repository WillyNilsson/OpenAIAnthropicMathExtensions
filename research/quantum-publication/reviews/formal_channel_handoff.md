# Finite Bell completion and PPT channel: formal handoff

**Frozen source date: 14 December 2026.** This note describes the six new modules in `work/lean_release/src`. Every module has compiled with Lean 4.33.1, the pinned Mathlib checkout, `warningAsError=true`, and `autoImplicit=false`. The repository integrator is responsible for renaming these scratch namespaces under `Extensions`, registering every theorem, and running the repository's combined compile, axiom audit, and fresh kernel replay before updating its verification status. This note does not substitute for that final repository gate.

## Main formal result

`BellPPTChannel.formation_channel` proves physical finite preparation for the following explicitly specified coefficient data.

Let `I` be a finite word alphabet with at least two elements, let `K` be any nonempty finite resource alphabet, and set

\[
d=|I|,\qquad M=|K|,\qquad B(C)=\sum_{i,j\in I}|C_{ij}|.
\]

The input is a real matrix \(C\) whose complexification is positive semidefinite. Its entries are symmetric, its diagonal is the constant \(a\ge0\), and all its absolute row sums have a common value \(b\). The hypotheses are

\[
 da\le1,\qquad B(C)\le M.
\]

The theorem constructs a complex linear channel \(\Lambda\) from the bipartite input \(K\otimes K\) to \(I\otimes I\). The accompanying channel theorems establish all of the following.

1. \(\Lambda\) preserves the trace of **every** input matrix.
2. \(\operatorname{id}_A\otimes\Lambda\) is positive for **every finite ancillary space** \(A\).
3. \(\Gamma_{\rm out}\Lambda\Gamma_{\rm in}\) has the explicitly identified partially transposed Choi matrix, and its amplification is positive for **every finite ancillary space**.
4. On the actual normalized maximally entangled projector \(\Phi_M\), the output \(Y=\Lambda(\Phi_M)\) is positive and has trace one.
5. Its equal-word compression is exactly the prescribed matrix:
   \(Y_{(i,i),(j,j)}=C_{ij}\).
6. With \(X_C=\sum_{ij}C_{ij}|ii\rangle\langle jj|\), the added matrix \(Y-X_C\) is positive and diagonal in the product-word basis. The equal-word entries show that this added diagonal vanishes on the target subspace. In particular there are no unrecorded cross terms between equal and unequal words.

The theorem includes \(M=1\). That endpoint uses a constant channel preparing a PPT state; the formula with denominator \(M^2-1\) is applied only when \(M>1\). The output condition \(|I|\ge2\) is needed to place missing mass on an unequal word. For the manuscript this is the usual positive-copy case \(n\ge1\); the zero-copy target is a separate trivial case.

## Dependencies and principal declarations

| Module | Imports from this development | Principal mathematical declarations |
|---|---|---|
| `BellCompletion` | Existing `Third`, `FormationCertificate` | `partialTranspose_bounds`; `completed_le_scaled_majorant`; `completion_high`; `completion_low`; `exists_completion` |
| `BellCoefficient` | `BellCompletion` | `le_scalar_of_abs_rows`; `abs_rows_average`; `completion_of_uniform_rows` |
| `BellDilution` | `BellCompletion` | `reject_conditions`; `CompletionCertificate.dilution` |
| `BellChannelCore` | `BellDilution` | `completely_positive`; `trace_preserving` |
| `BellChannelInput` | `BellChannelCore` | `bell_nonneg`; `bell_trace`; `bell_idempotent`; `bell_pt` |
| `BellPPTChannel` | `BellCoefficient`, `BellChannelInput` | `pptChoi_action`; `prepareChoi_ppt`; `PPTChannel.trace_preserving`; `PPTChannel.completely_positive`; `PPTChannel.transpose_completely_positive`; `PPTChannel.transpose_action`; `completion_one_ppt`; `channel_of_completion`; `formation_channel` |

The other declarations are helpers for exact sums, embeddings, real traces, matrix entries, scalar algebra, and explicit Choi calculations. They should all remain in the exhaustive theorem/axiom registration, but there is no scientific reason to advertise every helper as a separate result.

Suggested compile order is `BellCompletion`, `BellCoefficient`, `BellDilution`, `BellChannelCore`, `BellChannelInput`, `BellPPTChannel`. `BellCoefficient` and `BellDilution` are independent once `BellCompletion` has compiled.

## The matrix completion that is now formal

Write \(X=X_C\), let \(P\) project onto the equal-word subspace, and let

\[
N=\sum_{i\ne j}|C_{ij}|\,|ij\rangle\langle ij|.
\]

The partial transpose is represented by `Third.pt`. The proof identifies

\[
 X^\Gamma=aP+O,
\]

where \(O\) acts as a real weighted swap on every unequal-word pair. The proofs of \(N\pm O\succeq0\) are actual matrix proofs. They decompose each real weight into its positive and negative parts and use positivity of \(I\pm F\), where \(F\) is the word swap. They do not assume two-by-two block positivity as a hypothesis.

For \(B>1\), put \(\alpha=da\) and

\[
w=\frac{1-\alpha}{B-\alpha},\qquad
Y=X+wN,\qquad
T=wX+(1-w)aP+N.
\]

The code proves \(0\le w\le1\), positivity of both \(Y\) and \(T\), the exact trace identities \(\operatorname{Tr}Y=1\), \(\operatorname{Tr}T=B\), and

\[
 MT\succeq Y,\qquad T^\Gamma-Y^\Gamma\succeq0,
 \qquad T^\Gamma+Y^\Gamma\succeq0.
\]

The ordinary domination includes the case \(Mw<1\), where the coefficient of \(X\) is negative. The required operator bound is **derived** from the row sums through Gershgorin's theorem, and uniformity gives

\[
 C\preceq bI,\qquad b=B/d.
\]

For \(B\le1\), the construction is

\[
Y=X+N+(1-B)|ij\rangle\langle ij|,\qquad i\ne j.
\]

It is a PPT density matrix. Setting \(T=Y\) proves the same certificate conditions. This branch also handles \(B=1\), including the degenerate \(B=\alpha=1\) case, without needing a separate Fourier-vanishing argument.

The formal certificate deliberately uses \(T^\Gamma\succeq\pm Y^\Gamma\). It does not claim or need the stronger identity \(T=|Y^\Gamma|^\Gamma\). The proved inequalities directly suffice for the channel construction. This removes an unnecessary functional-calculus interface from the finite sufficiency proof without weakening the operational result.

## From the completion to a physical channel

For \(M>1\), `BellDilution.reject_conditions` constructs

\[
 Z=\frac{MT-Y}{M^2-1},\qquad
 \tau=Z+(1-\operatorname{Tr}Z)\frac{I}{d^2}.
\]

It proves positivity and unit trace of \(\tau\), together with

\[
(M-1)\tau^\Gamma+Y^\Gamma\succeq0,\qquad
(M+1)\tau^\Gamma-Y^\Gamma\succeq0.
\]

`BellChannelInput` proves positivity, trace normalization, idempotence, reality under transpose, and the partial-transpose identity for the actual resource projector:

\[
\Phi_M^\Gamma=F/M.
\]

The prepared channel has the explicit unnormalized Choi matrix

\[
 J=\Phi_M\otimes Y+(I-\Phi_M)\otimes\tau.
\]

Its ordinary positivity follows from positivity of its two tensor factors. Its output partial trace is the identity. Partial transpose on the first input and first output laboratories gives

\[
 J^{\Gamma_{A_{\rm in}A_{\rm out}}}
 =\frac1{2M}\left[(I+F)\otimes((M-1)\tau^\Gamma+Y^\Gamma)
 +(I-F)\otimes((M+1)\tau^\Gamma-Y^\Gamma)\right],
\]

which is positive by the proved sector inequalities.

Complete positivity is not inserted as an external Choi theorem. `BellChannelCore` takes the positive square root \(V=\sqrt J\), reshapes each column into a Kraus operator, proves the exact Kraus expansion of the matrix map, and proves positivity after tensoring every Kraus operator with an arbitrary finite identity. The trace-preservation proof is an exact finite-sum calculation from the output partial trace. `pptChoi_action` proves that the transposed Choi matrix represents exactly \(\Gamma_{\rm out}\Lambda\Gamma_{\rm in}\).

At \(M=1\), trace saturation and \(Y\preceq T\) force \(T=Y\). The certificate then implies \(Y^\Gamma\succeq0\). `constantChannel` has Choi matrix \(I\otimes Y\) and produces \(Y\) on the resource state. All four channel properties are retained at this endpoint.

## Written connection to the manuscript's Fourier program

For a sign law \(q\ge0\) on \(\{0,1\}^n\), let \(D=2^n\), \(\alpha=\sum_s q_s\), and

\[
C_{zv}=\frac1D\sum_s q_s(-1)^{s\cdot(z\oplus v)}.
\]

Then

\[
C=\frac1D\sum_s q_s\chi_s\chi_s^T\succeq0,
\qquad C_{zz}=\alpha/D.
\]

It is real symmetric. Translation by a word permutes the columns of every absolute row, so

\[
\sum_v|C_{zv}|=\frac1D\sum_u|\widehat q(u)|,
\qquad B(C)=\sum_u|\widehat q(u)|.
\]

Thus \(\alpha\le1\) and the Fourier budget \(B(q)\le M\) supply exactly the formal theorem's hypotheses. The formal theorem then gives the full physical sufficiency construction, including \(M=1\).

These elementary Boolean-character identities have **not** yet been instantiated in Lean in these six modules. The matrices in the formal theorem are actual physical coefficient matrices, but the explicit map from the manuscript's probability vector \(q\) to those coefficients remains a written interface. The radial Krawtchouk reduction is also outside this extension.

For a normalized target law \(P\), the retained support information gives the written error identity

\[
\tfrac12\|X_P-Y\|_1
=\tfrac12\left(\sum_s|P_s-q_s|+1-\alpha\right)
=1-\sum_s\min(P_s,q_s).
\]

Here \(X_P-X_q\) is diagonal in the Bell-sign basis and the positive added mass has orthogonal support. The strengthened formal certificate records all the support facts needed by this calculation; the spectral/trace-norm calculation itself is still written mathematics.

## Remaining boundaries

The new development closes the substantial **matrix completion and physical channel sufficiency** bridge. It does not claim any of the following as Lean theorems:

- the Boolean-character/Fourier instantiation just displayed;
- the necessary Fourier-budget inequality for every arbitrary completely PPT-preserving channel, including trace-norm contraction and the weighted-swap dual witness;
- the exact trace-distance evaluation and optimization equality;
- the permutation/radial Krawtchouk reduction or import of the forty rational certificate files;
- the subharmonic barrier, positive-polynomial approximation, mean-to-product filtering, or any asymptotic cost/strong-converse result.

The existing generic finite dual-overlap theorem and its scalar completion-weight lemma remain valid and are reused. The new result is much stronger than those scalar ingredients, while the full finite optimal-error theorem and the asymptotic Bell-cost theorem still require their separately identified interfaces.

## Verification artifacts

`work/bell/BellChannelAudit.lean` audits every declaration owned by the six modules, including generated auxiliaries, against the allowed axiom set `propext`, `Classical.choice`, and `Quot.sound`. It is independent of the shared `ReleaseAudit.lean` and does not change repository metadata. The associated local audit output is `work/bell/bell_channel_axioms.log`.

That private audit **passed**: 216 owned declarations, including 163 theorem declarations generated or retained by Lean, use only those three standard axioms. The source contains **86 explicitly named lemmas/theorems**. The larger audit count includes compiler-generated auxiliaries and should not be advertised as 163 separate new scientific results. `work/bell/formal_channel_registry.json` records every named declaration, identifies 19 principal declarations separately from helpers, and includes the six source hashes and import dependencies.

The six files are ready to import into the public repository. Root integration must preserve the precise hypotheses above and replace scratch module references in this note with the registered `Extensions` names. The combined repository fresh replay remains the final status gate.
