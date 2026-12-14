# Next central target: the low-source operational bound and optimal size

The coded-state, geometry and exact observation-threshold implementation is now present. Its current checking status and exact source evidence are in [README.md](README.md) and [claims.json](claims.json). This document records the remaining proof obligations, not additional verification claims.

## What the completed implementation supplies

The same `codedCore` matrices equal the actual uniform phase-record preparation. Their labelled versions are `rationalCorePlus` and `rationalCoreMinus`, with positive labels selecting type zero in the plus state. They have derived positivity, trace one, common proper reductions and global spectrum. The observation endpoint covers C-only equality through k and four-independent-frame inequality at k+1, with an invariant Hermitian witness.

The actual complete local measurement-and-correction protocol maps type zero exactly to the full Bell projector. The labelled plus source achieves Bell overlap at least `1-1/(R-1)`, hence `1-d^-2` at `R=d^2+1`. The Kraus completeness and explicit four-local factorization are available for reuse. Every outcome is included.

## 1. Prove the operational converse on these same matrices

The central missing assertion is the type-one optimal full-Bell fidelity

\[
f_H=\frac1d\sum_u 2^{-\operatorname{wt}(H^{\mathsf T}u)}.
\]

The manuscript proves a helper-record guessing bound via partial transposition and connects it to conversion through its phase-record theorem. Formalizing that route requires the full operational connection, not only the scalar Fourier estimate.

A candidate direct route is to prove the Bell upper bound for channels whose partial-transposed transform is completely positive, then establish that the permitted finite-round LOCC protocols belong to that class. A complete product-Kraus representation gives a concrete finite-dimensional interface. Under transposition on B,D, the B and D local Kraus matrices are entrywise conjugated and completeness must be preserved. The Bell target's partial transpose is the swap divided by d, giving the candidate inequality

\[
\operatorname{Tr}(\Phi_d\Lambda(\rho))
\le\frac{\|\rho^{\Gamma_{BD}}\|_1}{d}.
\]

The remaining coded-state calculation is the exact partial-transpose trace norm, or an equivalent explicit positive majorant with the same trace. The already formalized helper partial-transpose matrices and their local Bell rank-one factors provide a starting point. This route is a mathematical proof plan; its channel and norm steps are not yet formalized.

The endpoint must explicitly cover the manuscript's actual protocol class, including permitted ancillas, adaptivity, discarding and classical outcomes. If a finite-outcome product-Kraus model is used first, any extension required for the manuscript's broader finite-round convention must be proved before claiming its optimum. A converse for a restricted decoder family does not settle the stated LOCC theorem.

## 2. Attain the type-one bound and recover the mixture optima

Formalize the actual data-and-flag measurement on the existing type-one record. Prove that its classical outcomes reveal each raw bit or erase it with probability one half. Conditioned on all outcomes, the erased bits must remain independent and uniform.

For an erased coordinate set S, derive the uniform phase coset and its optimal guess probability `2^(-rank H_S)`. Prove the finite character-count identity and average it to f_H. Completeness and unconditional normalization must be retained, as in the type-zero decoder already available.

For orthogonal labels at C, prove both directions of the exact weighted optimal-fidelity identities: announcing the label attains the weighted core optima, while restriction of any allowed protocol to a label branch bounds its contribution. This is needed for the low-source bound; the existing positivity argument establishes only an achievable high-source lower bound.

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

## Separate noncentral extension

The k≥5 necessity direction of Proposition 69, using the fourth- and fifth-order crossed-cycle witnesses, remains open in this project. It should not displace completion of the operational separation and dimension claims above.

## Registration gate

For each completed central endpoint: compare its full theorem type with the manuscript, compile the complete composed project, inspect every declaration and axiom dependency, replay the full imported closure in a fresh process, and bind the actual checked input bytes to the published source commit. The supervisor owns integration and external publication. The whole Theorem 67 remains incomplete until all its simultaneous claims are discharged.
