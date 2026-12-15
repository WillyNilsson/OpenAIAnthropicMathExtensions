# Successor semantic review: Bell operational strong converse

**Date:** 14 December 2026. **Reviewer:** a separate ChatGPT review agent in the successor publication-package session. Willy Nilsson directed the continuation. This agent did not author the six proof modules and made no changes to the repository. This is a bounded AI source and statement review, not human peer review or a new kernel replay.

**Scientific source:** `7e0b199527c5195601f765d355ff02ea159f1349` in `WillyNilsson/OpenAIAnthropicMathExtensions`.

## Finding

No substantive semantic mismatch or missing hypothesis was found in the examined strong-converse chain. The final statement does concern arbitrary actual admissible quantum preparation channels, the independently defined tensor target, literal global trace distance, and squared purification fidelity. Its rate threshold is the actual vanishing-global-error operational cost. The explicit potential-theory evaluation of that threshold is not a premise or consequence of these six new modules.

The successor can finish source binding and hosted verification without changing the frozen mathematical sources. This review does not certify the other analytic claims in the manuscript or establish scientific priority.

## Inputs and evidence boundary

I read all six new Lean modules, the strong-converse manuscript section and formalization-scope discussion, the existing semantic review, the final saved compiled statements, and the principal underlying definitions in `BellAsymptotic`, `BellChannelRepresentation`, `BellTraceNorm`, and `BellTensorPower`. I also checked the cited finite-channel bridges and the mean-cost endpoint interface. I did not independently re-review every inherited proof in the earlier finite formation and mean-cost development.

The six files contain 98 theorem names in the freeze manifest. Each file's SHA-256 matches `proof-freeze.json` and the scientific commit above:

| Module | SHA-256 |
| --- | --- |
| `BellMeanRegularity` | `89dc1252ca4b78a9129168ede01f96a0668c04246a34a7ce3182b90d886656df` |
| `BellExponentialTilt` | `f0a06d835028b8e96ee107d91177278a25d96ff69a662eb4056400c93d62079c` |
| `BellBinomialTail` | `5e3fddd4d86896a235490dc88ba817d8a9166dcd4d2ec7739c8d9a5b8c22e7cc` |
| `BellConverseEndpoints` | `f4212d2ccdb9294393e0c255a7ba4c5dd8baea32010bc11942584f5b00ab5dd8` |
| `BellFidelity` | `71e69b904a33bf0135c7f87095e510264e20e179f2400a35a9dc801323a0e868` |
| `BellStrongConverse` | `35ac1c92f8103db821b0019534e26e0ef94a9ee440a98e88b5436df952b458d7` |

The reviewed manuscript source hash is `86e67a664d577da22824c31e972fbfa38759945b0d8d9d75375c81d04e29134f`. All eleven directly read semantic source inputs were compared byte for byte with the scientific commit. The saved root audit contains exactly the 98 new frozen names and standard-only axiom lists for them. The saved compiled final theorem types agree with the source statements. These are checks of existing historical evidence. I ran no Lean or Lake command, rebuilt no proof object, and made no claim of a new compilation or independent-kernel result.

## Actual object and quantifiers

`BellAsymptotic.QuantumMap n M` is a complex-linear map from matrices on the rank-`M` bipartite input to matrices on the entire two-party `(n+1)`-qubit-per-party output space. `IsPPTMap` requires complete positivity on every finite ancillary space, trace preservation on all input matrices, and complete positivity after conjugation by input and output partial transposes. It does not restrict the map to one explicit construction or require a Bell-diagonal output.

`BellTensorPower.oneCopy` is the mixture of the literal `(00+11)/sqrt(2)` and `(00-11)/sqrt(2)` projectors with plus probability `p`. `tensorPower` independently multiplies one-copy matrix entries. `groupedTensor` applies the explicit Alice/Bob coordinate regrouping. Equality with the Fourier-law mixture is a proved bridge. Thus the target is the physical tensor state, rather than a scalar law simply assigned that name.

`quantumCost` is the infimum of the extended-real limsup rates of actual channel sequences whose global trace distance tends to zero. `upperRate` is the actual extended-real limsup of `log(M_n)/(n+1)`. The attempted channel sequence in `operational_strong_converse` has no convergence or vanishing-error assumption. It needs only positive integer ranks, admissible channels, the physical parameter interval, and a strict gap between its limsup rate and that operational cost.

For `1/2 <= p <= 1`, the final theorem supplies one `gamma > 0` and eventual bounds

\[
T(\rho_p^{\otimes(n+1)},\sigma_n)\ge 1-2e^{-\gamma(n+1)},
\qquad
F_{\rm sq}(\rho_p^{\otimes(n+1)},\sigma_n)\le4e^{-\gamma(n+1)}.
\]

The common exponent is the minimum of the two separately proved positive exponents, with the inequalities weakened in the correct direction. The finite rate-cap statements choose their exponent before quantifying over lengths, ranks and channels. The limsup gap supplies an intermediate finite real rate that bounds all sufficiently late finite rates. The indexing `n+1` covers every positive integer block length and imposes no subsequence restriction.

## Tilt and regularity argument

The essential argument preserves the measured output as a subprobability `q`: it has nonnegative entries, total mass at most one, and Fourier budget at most `M`. The normalized target is the genuine independent sign law. No normalization of `q` is silently assumed.

For `Q=sum q(s) exp(x J(s))`, the zero-normalizer case proves `q=0`. When `Q>0`, the explicitly constructed tilted law `mu=q exp(xJ)/Q` is normalized. Its Fourier budget bound is derived from the per-bit affine Walsh expansion, giving `B(mu)<=exp(nx) B(q)/Q`.

The low-mean case uses finite Jensen and the original mass bound: `E_mu exp(-xJ)=sum(q)/Q<=1/Q`, so `Q<=exp(x E_mu J)`. In the high-mean case, mixing with the uniform law lowers the mean exactly to the chosen threshold without increasing Fourier budget. The definition of the finite mean cost then bounds `B(mu)` below. This yields the stated maximum of two exponential upper-tail bounds.

The smaller mean threshold is derived from a finite-law correction estimate. Repeating the block removes the rounding term before taking the block infimum. This gives the quantitative interior estimate with denominator `min(p,1-p)`; continuity is not assumed. With `u<p`, `t=(u+p)/2` and `x=(L(u)-R)/2`, both output exponents are strictly positive. The target's lower tail is proved from its actual binomial exponential moment and a negative derivative at zero. The target event is `J<nt` and the output event is `J>=nt`, so the partition retains boundary atoms.

## Global quantum errors and endpoints

The trace distance is `Tr sqrt((rho-sigma)* (rho-sigma))/2`, with the adjoint understood in the matrix product. The previously proved channel measurement inequality bounds the complete finite error expression, including its missing-mass term, by this global matrix distance.

The count effect is the sum of the selected Bell-sign projectors. Its positivity and upper bound by the full identity are proved. The complementary effect is `I-E`, so output outside the Bell-sign subspace is retained in the rejection outcome. No support or diagonal-state premise is added downstream.

`squaredFidelity` takes the supremum of squared overlaps over all finite common-ancilla amplitude matrices with `AA*=rho` and `BB*=sigma`. Positive square roots provide witnesses for singular as well as nonsingular states. Reindexing covers arbitrary finite ancillary index types, and Cauchy--Schwarz bounds the set uniformly. Thus the supremum is neither empty on physical states nor artificially restricted to one ancilla dimension. The binary-test bound is proved directly for every purification and yields the factors two and four used in the theorem. A separate theorem identifying this definition with a square-root trace-norm formula is not exported here; the manuscript explicitly uses the purification definition.

At `p=1`, Fourier inversion gives `q(all-plus)<=M/2^n`, proving the advertised pure-state estimates. At `p=1/2`, cost zero and `M>=1` make a strict negative rate cap impossible. Rank one is included; rank zero is excluded. The theorem exports the manuscript interval `0<=c<=1` under `p=(1+c)/2`; it does not claim a formal sign-flip extension to `p<1/2`.

## Manuscript correspondence and remaining scope

The strong-converse section, its constants, endpoint cases, natural-log rates, global error convention and actual operational threshold agree with the reviewed source and saved compiled statements. The manuscript correctly separates this theorem from the remaining explicit analytic cost curve, the half-pair evaluation and the sharper filtering schedules.

No optimal decay exponent, computable convergence rate for the finite-block infimum, completion of the full analytic paper, or independent human verification follows from this packet. Those boundaries should remain visible when the new source binding and hosted receipts are added.
