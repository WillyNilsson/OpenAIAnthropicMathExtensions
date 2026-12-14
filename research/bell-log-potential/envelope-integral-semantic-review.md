# Independent semantic review: envelopes and actual logarithmic integrals

**Date:** 14 December 2026. **Reviewer:** a separate ChatGPT agent under Willy Nilsson's direction. This is a read-only mathematical source review, not a second compilation or independent human peer review. The reviewer implemented Tail; Envelope and Integral were written by other agents. Tail's proof is therefore treated as the previously established dependency rather than independently certified here.

## Reviewed source identity

| Source | SHA-256 |
| --- | --- |
| `Extensions/LogPotentialEnvelope.lean` | `91a821cebab76c2134b62dff2261e6368534773be14a279ce231215d0ddbe383` |
| `Extensions/LogPotentialIntegral.lean` | `3a326f1b0e6483179e25f24e83f7affc23a5fe106ab888f6a64ade5e02f3ff49` |
| Kernel dependency | `cd1b0969bb2fa7070265aa9da0bda0e095a4e2d4a3082fc6928650c6dd56d029` |
| Tail dependency | `a6fcdaa35c455b51df397de8b6b77c409d006a7dc48fcfbd7083db7365489f4e` |
| Weak dependency | `e3eafa85f6a528bedc17845c4f0cf8a0e98b324017baf3b0f0f5b9fa67c7847b` |

These are working-tree source identities above reservation commit `48a0d05c64135f5706f0686c611cbf02ebed7040`, before the integration commit. Each file uses its matching `Extensions.LogPotentialEnvelope` or `Extensions.LogPotentialIntegral` namespace. Their owners reported completed strict targeted compilation. The combined build and replay belong to the separate root verification process; this review started no build and changed no proof source.

## Conclusion

**No substantive mismatch was found.** Envelope proves the actual compact normalized upper-envelope statement and the stated uniform convergence from uniform local mass control. Integral derives atomlessness and logarithmic integrability before identifying the actual integral. Neither module assumes the intended final integrability or convergence conclusion. No proof placeholders, custom axioms or unsafe declarations occur in these sources.

## Envelope

`compact_limsup_sup_le` is an extended-real compactness argument. A hypothetical strict gap between the limiting supremum and the limsup of suprema supplies an intermediate threshold. A cofinal subsequence and points in the compact set exceeding that threshold are selected. Compactness supplies a convergent subsequence whose limit remains in the set; the moving-point hypothesis then contradicts the threshold. No supremum attainment or finite lower bound is assumed. The argument includes a negative-infinite limiting envelope, a positive-infinite candidate limsup and the empty set.

`limsup_sup_normalizedPotential_le` instantiates that argument with the actual `normalizedPotential`. Weak measure convergence and the eventual anchor bound are transported along every selected cofinal subsequence. The anchor stays fixed and may lie outside the compact evaluation set. No extra local-mass hypothesis is imposed at numerator points.

`tendstoUniformlyOn_potential_toReal` uses the correct uniform quantifier order: eventually in the measure index, the same constants control every point of the evaluation set. One natural cutoff is chosen from the common tail bound before selecting an index or spatial point. The limit measure inherits those same constants pointwise by Portmanteau. Two uniformly small truncation errors and the global uniform fixed-cutoff convergence give the displayed three-term distance bound. The evaluation set need not itself be compact or measurable; compactness of the ambient space supplies the global cutoff convergence.

The normalized uniform theorem requires local control on `insert a K`, so both every evaluation point and the fixed anchor have finite potentials. `normalizedPotential_toReal` first rewrites both potentials as finite real coercions, explicitly discharges all four infinity exclusions for `EReal.toReal_sub`, and only then subtracts their real values. The final theorem combines uniform evaluation convergence with real anchor convergence. Early measure indices without the eventual local bound do not affect the filter limit.

## Integral

`Extensions.LogPotentialIntegral.SmallBall.measure_singleton_eq_zero` bounds the actual mass of the singleton by shrinking-ball masses and an exponentially decaying upper bound. This establishes that the center is a null set. The atomlessness result does not need compactness, Borel structure or a sign premise on `C`; its displayed small-ball condition itself supplies the relevant mass upper bounds.

Away from that null singleton, the exponential cutoff eventually lies below the strictly positive distance. The kernel is then exactly `Real.log (dist a z)`. Thus almost-everywhere convergence is established before using the ordinary total real logarithm, whose value at zero is irrelevant only because the atom has been proved absent.

For `SmallBall.integrable_log_dist`, the diameter-at-most-one hypothesis makes the natural kernels nonpositive. Their norm integrals consequently equal the negatives of their actual cutoff integrals. The finite potential established by Tail gives a common finite upper bound on those norm integrals. Fatou's lemma transfers that bound to the extended norm integral of the almost-everywhere limit, while almost-everywhere convergence supplies strong measurability. This proves actual Bochner integrability. The argument is not circular: Tail's finiteness proof used bounded continuous truncations and layer cake, not integrability of the untruncated real logarithm.

Antitone convergence now applies to integrable cutoff kernels and the newly proved integrable limit. Uniqueness of the resulting extended-real limit establishes

\[
\operatorname{potential}(\mu,a)
=\left(\int \log\operatorname{dist}(a,z)\,d\mu(z):\mathrm{EReal}\right).
\]

The pinned Mathlib Fatou, antitone-integral convergence and finite extended-real subtraction declarations were inspected; their measurability, integrability and infinity side conditions are supplied explicitly.

## Scope

The actual-integral identity is proved at locally controlled points, under compact metric/Borel probability structure and the explicit diameter bound. It is not asserted at arbitrary singular numerator points. Those points retain the infimum-defined extended-real potential and the already reviewed upper-limit/negative-infinity conclusions. No unjustified equality at uncontrolled endpoints is introduced.

The later application still needs the actual chordal metric, polynomial zero measures and factorization, fixed normalization constants, and the relevant positive-polynomial approximation and potential-theory results. These source-level theorems do not by themselves close the analytic Bell cost curve.
