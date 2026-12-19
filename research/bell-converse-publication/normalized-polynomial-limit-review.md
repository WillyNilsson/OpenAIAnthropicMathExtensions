# Independent check of the normalized polynomial-limit note

**Date:** 14 December 2026. **Reviewer:** a separate ChatGPT review agent under Willy Nilsson's direction. This is a written mathematical review. No Lean compilation, new formal theorem, source change or novelty assessment is asserted.

**Reviewed note:** `normalized_polynomial_limit_review.md`, SHA-256 `d1c5b6d26f69fe48f5fb780689a37a16647e9fd3105f26537cbbf9e72d5e7385`, together with the control-after-normalization lemma and analytic achievability argument in `notes/bell-formation.tex` at scientific source `7e0b199527c5195601f765d355ff02ea159f1349`. The review also checked the earlier analytic review and independently opened the [Bergweiler--Eremenko author PDF](https://www.math.purdue.edu/~eremenko/dvi/saddle13.pdf), especially Theorem 1, equation (1.3), and its appendix's definition of convergence of measures.

## Verdict

I found no false lemma or substantive mathematical correction needed in the note. The compact-metric truncation theorem is valid under its stated small-ball and weak-convergence hypotheses. The sphere specialization, local uniform positive-ray convergence, moving-point upper bound and compact upper-envelope conclusion are valid. The explicit chordal constants work. The counterexamples correctly separate normalization at a positive finite point from the stronger, false endpoint-equality statements.

The correspondence with the current Bell manuscript is also correct at this interface. The full analytic cost curve remains dependent on the separately stated obstacle, Riesz-representation and positive-polynomial approximation results. This check does not discharge those obligations or formalize the measure-theoretic lemma.

Two small additions would make the written proof easier to formalize: explicitly derive integrability before subtracting the integrals in (B), and include the compact-envelope argument in the extended-real case. Neither changes the result. Details follow.

## 1. Integrability and the exact truncation error

On the compact metric space with distance bounded by one, set

\[
Y(z)=-\log\operatorname{dist}(a,z)\in[0,\infty],
\qquad k_M(a,z)=-\min\{Y(z),M\}.
\]

The identity holds at the anchor as well, using the explicit extended-value convention. For any one fixed `M >= 0` with `exp(-M) < t0`, layer cake gives

\[
\int(Y-M)_+\,d\nu_j
=\int_M^\infty\nu_j\{\operatorname{dist}(a,z)<e^{-s}\}\,ds
\le\frac C\alpha e^{-\alpha M}.
\]

Before writing a difference of logarithmic integrals, one can therefore state

\[
\int Y\,d\nu_j
\le M+\frac C\alpha e^{-\alpha M}<\infty.
\]

This establishes that the anchor logarithmic integral is a finite real number, with a bound uniform in `j`. It also removes any possible ambiguity about subtracting extended infinities in (B). The small-ball hypothesis itself implies zero atom at the anchor. Once integrability is established, the claimed error formula and constant follow exactly.

For open balls, Portmanteau has the direction used in the note:

\[
\nu(B(a,t))\le\liminf_j\nu_j(B(a,t))\le Ct^\alpha.
\]

The limit measure thus has the identical estimate and is integrable at the anchor. The use of open balls is appropriate: it aligns with the strict inequality in the layer-cake event, so no mass on a sphere or cutoff level is lost. The full singular-part estimate also checks:

\[
\int_{Y>M}Y\,d\nu_j
=M\nu_j(Y>M)+\int_M^\infty\nu_j(Y>s)\,ds
\le C(M+1/\alpha)e^{-\alpha M}.
\]

## 2. Weak convergence and moving points

For fixed `M`, the function `(x,z) -> k_M(x,z)` is bounded and jointly continuous on the compact product. If `x_j -> x`, split the difference of the integrals into the change from `x_j` to `x` and the change from `nu_j` to `nu`. Uniform continuity makes the first difference vanish uniformly in `z`; weak convergence makes the second vanish.

Each untruncated numerator integral is below its truncated counterpart. The finite anchor integrals converge by the preceding uniform truncation error. Thus for every `M`, the limsup of the normalized potentials is at most the normalized truncated limit. Sending `M` to infinity uses monotone convergence of the nonnegative functions `-k_M`. The resulting upper bound remains valid when the limiting numerator is `-infinity`. No small-ball control at the moving numerator is needed for this one-sided statement.

The same fixed-`M` argument is uniform in `x` on a compact set: cover it by a finite net, apply weak convergence at the net points, and use uniform continuity to control the rest. Combining that estimate with uniform local small-ball bounds at every positive-ray point gives the locally uniform positive-ray convergence claimed in the note.

## 3. Compact upper envelope, including an all-singular limit

Here is an explicit proof covering the case where the supremum of the limit potential on `K` is `-infinity`.

Write `H_j(x)` for the numerator potential minus its anchor integral, and `H(x)` for the limit. The functions have a uniform finite upper bound because numerator logarithms are nonpositive and the anchor integrals converge to a finite number. Let `A = sup_K H`, possibly `-infinity`.

If `limsup_j sup_K H_j > A`, choose a finite real number `q` strictly between them. There is a subsequence and points `x_j in K` with `H_j(x_j) > q`. Compactness supplies a further subsequence converging to `x in K`. The moving-point upper bound gives

\[
q\le\limsup_jH_j(x_j)\le H(x)\le A<q,
\]

a contradiction. If the limsup itself is `-infinity`, the desired conclusion already holds. Thus the compact-envelope result is valid without a finite lower bound on the limit potential or a maximum-attainment assumption for the approximants. Adding the fixed chordal normalization constant does not affect the argument.

## 4. Chordal and sector constants

For `r in [a,b]`, put `A=sqrt(1+b^2)`, `K=2(b+1)A`, and `t0=min(1/(2A),a/(2K))` as in the note. If `chi(r,z)<t<t0`, then `z` cannot be infinity, since `chi(r,infinity)>=1/A`. The chordal inequality gives

\[
|z-r|<tA\sqrt{1+|z|^2}\le tA(1+|z|).
\]

As `tA<1/2`, the triangle inequality gives `|z|<2b+1`, and therefore `|z-r|<Kt<a/2<=r/2`. This excludes zero and bounds the argument by `2Kt/a<1<pi/2`. The stated arcsine argument is valid. An alternative is `Re(z)>=r-|z-r|>r/2`, followed by `|arg z|<=|Im z|/Re(z)<=2|z-r|/r`.

Equation (1.3) in the primary source bounds sector mass by `(2 theta/pi)` times the nonzero-root mass. That mass is at most one for the empirical probabilities here. Therefore the exact constant `4K/(pi a)` in (E) is valid uniformly throughout the interval. Portmanteau then supplies the same open-ball bound for the limiting measure.

## 5. Normalization and endpoints

The chordal factorization constant is correct:

\[
\frac1d\log|G(w)|-\frac12\log(1+|w|^2)
=I_\mu(w)-I_\mu(1)-\frac12\log2.
\]

For an actual polynomial zero measure, its value at infinity is the logarithm of the normalized leading coefficient divided by degree. This identity uses probability mass one. At any positive finite anchor, the chordal kernels at zero and infinity are finite, so no raw endpoint logarithmic moment is needed for the limit theorem.

I checked all four counterexample types in the note. The exponentially near-anchor root produces the stated upward normalization error when sector control is absent. The far negative root and the exponentially small negative root produce the stated one-unit downward endpoint discrepancies despite positive coefficients. Roots converging entirely to an endpoint can give an infinite negative limiting weighted potential there. The palindromic generating functions have the asserted cusp limit and zero derivative at zero. In the first mixed-sign example, write `n^{-1} log|G_n(r)|` explicitly if expanding it, since `G_n(r)` need not be positive.

The author PDF defines plane convergence by compactly supported continuous test functions. The note's distinction from weak convergence of probability measures on the compact sphere is therefore useful and correct. Full limiting plane mass one prevents loss to infinity; if plane mass is smaller, the sphere limit acquires the missing mass at infinity. Neither case requires a convergence rate for raw logarithmic moments.

## 6. Bell-paper application and limits

Given the separately proved identification of the manuscript's obstacle potential with the normalized Riesz potential, the compact imaginary-circle upper bound follows from the general compact-envelope result. Endpoint equality is needed only for the particular limiting obstacle function and is established separately in the manuscript; equality of approximating endpoint values is not used.

Locally uniform convergence on the positive ray becomes locally uniform convergence of the convex logarithmic generating functions on finite real `x`-intervals. At a fixed positive differentiability point, the two secant inequalities give convergence of derivatives. The note correctly avoids differentiating at the cusp at zero.

For positive fixed tilt `x`, dilation preserves the imaginary circle and the weight ratio is at most `exp(x)`. Subtracting the convergent normalizer `x/2+h_b(x)` gives the rate bound `e_b+x/2-h_b(x)`. The coefficient-extraction overhead vanishes when actual degrees tend to infinity. Taking positive integer powers preserves empirical zero measures and normalized per-degree potentials, so it supplies degree divergence whenever the approximants are nonconstant.

No exchange of endpoint limits in `b`, no effective convergence rate for the approximants, and no global formal cost evaluation is implied. The remaining-obligations table in the reviewed note correctly preserves those distinctions.
