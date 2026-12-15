# Independent review of the normalized positive-polynomial limit

Date: 14 December 2026. Mathematical derivation and review by ChatGPT under Willy Nilsson's direction. This is a follow-up written research note, not a new paper, a Lean verification, or an independent human review. No repository proof or manuscript source was edited for this review.

## Sources and conclusion

Reviewed `notes/bell-formation.tex`, especially Lemma `polynomial-control`, and `research/bell-strong-converse/analytic-review.md` from public scientific source `7e0b199527c5195601f765d355ff02ea159f1349`. The local manuscript SHA-256 is `86e67a664d577da22824c31e972fbfa38759945b0d8d9d75375c81d04e29134f`; the analytic-review SHA-256 is `238e5454c958e95c9b68088da8a39f929fe9cdfb99cf77a0b0afb93cdb2b1ce1`.

**Conclusion:** the normalized limit lemma is valid as currently used. Uniform sector control supplies exactly the missing logarithmic uniform integrability at every positive real normalization/evaluation point. Sphere weak convergence and truncated chordal logarithms then give the claimed upper bound at arbitrary moving points, including zero and infinity. The argument actually yields locally uniform convergence on the positive ray.

There is an important boundary to that conclusion. Sector control and weak convergence alone do not guarantee a finite continuous potential at zero or infinity, and do not give equality of potential limits there. The current manuscript correctly requests only an upper bound at those points and proves regularity of its particular limiting obstacle potential separately. No invalidating counterexample to its lemma was found.

The primary source inspected was Bergweiler and Eremenko, *Distribution of zeros of polynomials with positive coefficients*, [author PDF](https://www.math.purdue.edu/~eremenko/dvi/saddle13.pdf), [arXiv:1409.4640](https://arxiv.org/abs/1409.4640). Its Theorem 1 supplies the zero-measure approximation after the specified potential satisfies the conjugation and radial-maximum conditions. Its equation (1.3) states the Obrechkoff bound for empirical zero measures of polynomials with nonnegative coefficients. Those external results are inputs here; the proof below derives the needed normalization and limit passage.

## 1. Precise polynomial statement

Let `P_j` be nonconstant polynomials with nonnegative real coefficients. Write `d_j >= 1` for the actual degree, with `d_j -> infinity`, and normalize

\[
G_j(w)=P_j(w)/P_j(1).
\]

The normalizer is strictly positive. Count roots with algebraic multiplicity and define the probability measure

\[
\mu_j=\frac1{d_j}\sum_{P_j(\zeta)=0}\delta_\zeta
\]

on the Riemann sphere `S = C union {infinity}`. Suppose `mu_j` converges weakly on `S` to a probability measure `mu`.

Let `chi` be chordal distance, including

\[
\chi(w,z)=\frac{|w-z|}{\sqrt{1+|w|^2}\sqrt{1+|z|^2}},\quad
\chi(w,\infty)=\frac1{\sqrt{1+|w|^2}},\quad
\chi(\infty,\infty)=0.
\]

Use the extended convention `log 0 = -infinity`. Define

\[
I_\nu(w)=\int_S\log\chi(w,\zeta)\,d\nu(\zeta)\in[-\infty,0].
\]

The sector estimate below proves that `I_mu(1)` and every `I_mu_j(1)` are finite. Therefore the normalized weighted potential is unambiguously

\[
\Phi_\nu(w)=I_\nu(w)-I_\nu(1)-\tfrac12\log 2.
\]

Then:

1. For every compact interval `K` contained in `(0,infinity)`, `Phi_mu_j -> Phi_mu` uniformly on `K`.
2. For every sequence `w_j -> w` on the sphere,

   \[
   \limsup_j\Phi_{\mu_j}(w_j)\le\Phi_\mu(w).
   \]

3. For every nonempty compact subset `K` of the sphere,

   \[
   \limsup_j\sup_{w\in K}\Phi_{\mu_j}(w)
       \le\sup_{w\in K}\Phi_\mu(w).
   \]

For finite `w`, polynomial factorization identifies these quantities exactly:

\[
\Phi_{\mu_j}(w)
 =\frac1{d_j}\log|G_j(w)|-\frac12\log(1+|w|^2).
\]

If `a_j` is the leading coefficient of `G_j`, its value at infinity is

\[
\Phi_{\mu_j}(\infty)=\frac1{d_j}\log a_j.
\]

Thus the theorem is about the actual normalized polynomials, not only an unrelated scalar potential. Nonnegativity of the coefficients is used only to obtain the uniform sector estimate and a positive normalizer. Conjugation symmetry is not an extra premise of the limit passage itself.

The degree condition is needed later for `log(d_j+1)/d_j -> 0`, not for the measure-theoretic convergence proof. If an approximation theorem provides degrees without a divergence condition, replacing each polynomial by a sufficiently large positive integer power preserves both its empirical zero measure and its per-degree normalized logarithm, while forcing the degrees to diverge.

## 2. A smaller general theorem for formalization

The real core can be proved on any compact metric space `(X,dist)` with `dist <= 1`.

Let probability measures `nu_j` converge weakly to `nu`. Fix an anchor `a`. Assume constants `C>0`, `alpha>0`, and `t0>0` exist such that

\[
\nu_j(B(a,t))\le C t^\alpha
\quad\text{for every }j\text{ and }0<t<t_0.
\tag{A}
\]

For `M>=0` define the finite continuous kernel

\[
k_M(x,z)=\log\max\{\operatorname{dist}(x,z),e^{-M}\}.
\]

For `e^{-M}<t0`, the following explicit error bound holds:

\[
0\le \int k_M(a,z)\,d\nu_j(z)
       -\int\log\operatorname{dist}(a,z)\,d\nu_j(z)
\le\frac C\alpha e^{-\alpha M}.
\tag{B}
\]

The limit measure satisfies the same ball bound, so the same estimate holds for `nu`. It follows that

\[
\int\log\operatorname{dist}(a,z)\,d\nu_j(z)
\longrightarrow
\int\log\operatorname{dist}(a,z)\,d\nu(z)\in\mathbb R.
\tag{C}
\]

No ball estimate at a moving numerator point is necessary for the upper bound. For `x_j -> x`, compactness and continuity imply

\[
\int k_M(x_j,z)\,d\nu_j(z)
\longrightarrow\int k_M(x,z)\,d\nu(z)
\quad\text{for each fixed }M.
\]

Since the untruncated numerator is at most every truncated numerator, and the anchor integrals converge by (C), take the limsup and then let `M -> infinity`. Monotone convergence applied to the nonnegative functions `-k_M` proves the normalized moving-point upper bound, even if its right side is `-infinity`.

For the compact-supremum statement, suppose the asserted upper inequality failed. Choose a subsequence and points in the compact set whose values exceed the proposed bound by a fixed positive amount, and then choose a convergent subsequence of those points. The moving-point upper inequality contradicts that excess. If the limiting supremum is minus infinity, perform the same argument with any fixed finite real threshold. This proves that the upper bound is minus infinity in that case as well.

This formulation makes the proof obligation concrete: (A) is a local measure estimate; (B) is a tail integral; the remaining steps use bounded continuous integrals and weak convergence. It does not assume the desired polynomial limit or a logarithmic-potential convergence conclusion.

### Derivation of the tail estimate

For `Y(z)=-log dist(a,z)`, interpreted as a nonnegative extended value, the truncation error is `(Y-M)_+`. Tonelli's layer-cake identity gives

\[
\int(Y-M)_+\,d\nu_j
 =\int_M^\infty\nu_j\{\operatorname{dist}(a,z)<e^{-s}\}\,ds
 \le C\int_M^\infty e^{-\alpha s}\,ds.
\]

The same calculation first establishes finiteness: for any such finite M, the integral of Y is at most M + (C/alpha) exp(-alpha M). Thus both anchor integrals in (B) are finite real numbers, and their subtraction is legitimate. This proves (B). Bound (A) also implies `nu_j({a})=0`. For the limit measure, Portmanteau on an open ball gives

\[
\nu(B(a,t))\le\liminf_j\nu_j(B(a,t))\le Ct^\alpha.
\]

Discarding the entire singular piece, rather than only the truncated excess, gives the also useful estimate

\[
\int_{\operatorname{dist}(a,z)<e^{-M}}-\log\operatorname{dist}(a,z)\,d\nu_j
 \le C(M+1/\alpha)e^{-\alpha M}.
\]

For `alpha=1`, this is the manuscript's `O(epsilon(1+|log epsilon|))` bound. The sharper excess bound is `C epsilon`.

## 3. Sector control supplies the required local bounds

For `0<=theta<=pi/2`, write

\[
S_\theta=\{z\in\mathbb C\setminus\{0\}:|\arg z|\le\theta\}.
\]

The primary source's equation (1.3) implies, for the empirical measures above,

\[
\mu_j(S_\theta)\le\frac{2\theta}{\pi}.
\tag{D}
\]

Its more precise right side includes the nonzero-root mass, which is at most one. A zero root is deliberately excluded from `S_theta`; this does not cause a problem near a fixed positive real point.

Here are explicit uniform constants on any interval `[a,b]`, where `0<a<=b<infinity`. Put

\[
A=\sqrt{1+b^2},\quad K=2(b+1)A,\quad
t_0=\min\{1/(2A),a/(2K)\}.
\]

If `r` is in `[a,b]` and `chi(r,z)<t<t0`, then `z` is finite: the chordal distance from `r` to infinity is at least `1/A`. The chordal inequality and `tA<1/2` give `|z|<=2b+1` and

\[
|z-r|\le Kt<a/2\le r/2.
\]

Consequently `z` is nonzero and

\[
|\arg z|\le\arcsin(|z-r|/r)\le 2Kt/a<1<\pi/2.
\]

Combining this containment with (D) proves

\[
\mu_j(B_\chi(r,t))\le\frac{4K}{\pi a}\,t,
\quad r\in[a,b],\ 0<t<t_0.
\tag{E}
\]

Thus the same `C,t0` work for all points of any compact positive-ray interval. Add the anchor `1` to the interval if needed.

Uniformity also strengthens pointwise convergence to uniform convergence. For fixed `M`, joint continuity of `k_M` on a compact product and weak convergence imply

\[
\sup_{r\in[a,b]}
\left|\int k_M(r,z)\,d(\mu_j-\mu)(z)\right|\to0.
\]

An elementary finite-net argument proves this assertion. Adding the two uniform truncation errors from (B) gives the desired uniform limit after first taking `j -> infinity` and then `M -> infinity`.

## 4. Normalization, lost mass, and root endpoints

Factorization and `G_j(1)=1` give

\[
\frac1{d_j}\log|G_j(w)|
 =\int\bigl(\log|w-z|-\log|1-z|\bigr)\,d\mu_j(z).
\]

The chordal formula follows by cancellation. Its constant is exactly `-(log 2)/2`, because the measures have mass one. At infinity it yields the logarithm of the normalized leading coefficient divided by degree.

The normalized chordal formulation requires no uniform raw logarithmic moment at zero or infinity. At fixed finite `r>0`, both kernels at `z=0` and `z=infinity` are finite. A limiting atom at zero contributes `log|w|` to the unweighted finite-point potential. A limiting atom at infinity contributes zero to that unweighted potential. Such atoms can make the weighted potential at the respective endpoint equal to `-infinity`, which the moving-point upper statement permits.

The approximation theorem's plane convergence can allow lost mass. If its limiting plane measure has mass one, vague convergence of the probability measures becomes tight convergence, and hence weak convergence on the sphere with no atom at infinity. A compactly supported cutoff carrying arbitrarily nearly all limiting mass proves this. No bound on how quickly the small amount of escaping root mass grows in radius is needed. If the limiting plane mass is less than one, the corresponding sphere limit includes the missing mass at infinity; the general theorem still works, but one must not identify it with a degree-one logarithmic-growth potential with finite value at infinity.

For this manuscript, the separate potential construction states that `mu` has mass one and that its normalized weighted potential is continuous at both endpoints. That identification must remain a separate proof obligation. The limit theorem does not prove the obstacle function's Riesz representation, mass, continuity, radial maximum property, or the existence of positive-polynomial approximants.

## 5. Counterexamples to stronger or underspecified variants

### Weak convergence alone does not control the normalizer

Take

\[
\nu_n=(1-1/n)\delta_{-1}+(1/n)\delta_{1+e^{-n}}.
\]

These measures converge weakly to `delta_-1`, but the tiny root mass exponentially close to the anchor changes the anchor logarithmic integral by a nonvanishing amount. The normalized polynomials

\[
G_n(w)=\left(\frac{w+1}{2}\right)^{n-1}
       \frac{w-(1+e^{-n})}{1-(1+e^{-n})}
\]

have `G_n(1)=1`, while for each fixed positive `r != 1`, their per-degree logarithms n^(-1) log|G_n(r)| converge to `log((r+1)/2)+1`, rather than the normalized potential of `delta_-1`. They have mixed-sign coefficients and violate the sector estimate. This example isolates the necessity of the local anchor control.

### Positive coefficients do not give equality at infinity

Take the strictly positive-coefficient normalized polynomials

\[
G_n(w)=\left(\frac{w+1}{2}\right)^{n-1}
       \frac{w+e^n}{1+e^n}.
\]

Their empirical measures converge to `delta_-1`, all roots lie on the negative axis, and their fixed positive-ray potentials converge correctly. Nevertheless,

\[
\Phi_n(\infty)=-(1-1/n)\log2-\frac1n\log(1+e^n)
 \longrightarrow-\log2-1,
\]

whereas the limiting weighted potential at infinity is `-log2`. The strict inequality is compatible with the manuscript's upper bound. It refutes endpoint equality from these assumptions.

Replacing `e^n` by `e^{-n}` gives the same one-unit downward discrepancy at zero. Thus sector control does not control raw log moments at either endpoint, even when the limiting potential is finite and continuous at the endpoint in question. Normalizing at zero or normalizing the leading coefficient instead of at a positive finite point would reintroduce these failures into the additive constant.

### Finite continuity everywhere is not supplied by sector control

The normalized polynomials `(w+epsilon_n)^n/(1+epsilon_n)^n`, with `epsilon_n -> 0`, have strictly positive coefficients and zero sector mass near the positive ray. Their zero measures converge to `delta_0`; the limiting potential is `log|w|`, which is `-infinity` at zero. An analogous example with roots tending to infinity makes the weighted limiting potential `-infinity` at infinity.

### Zero-tilt derivative convergence would be invalid

For `G_n(w)=(1+w^n)/2`,

\[
f_n(x)=n^{-1}\log G_n(e^x)-x/2\longrightarrow |x|/2,
\]

but `f_n'(0)=0`, while the limiting right derivative is `1/2`. Arbitrarily small positive palindromic coefficients can be added to make every coefficient strictly positive without changing this example's limits. The manuscript correctly differentiates only at a fixed positive tilt where its limiting function is differentiable.

## 6. Consequences for the actual analytic bridge

For the specific potential `U` already constructed in the manuscript, the separate identity

\[
U(w)-\tfrac12\log(1+|w|^2)=\Phi_\mu(w)
\]

identifies the general limit theorem with Lemma `polynomial-control`. On the compact imaginary circle `i R union {infinity}`, the obstacle bound yields

\[
\log2+\Phi_\mu(w)\le e_b.
\]

At zero and infinity the separately stated endpoint values give equality. Compactness and the moving-point upper bound therefore imply the exact uniform upper estimate needed for the Fourier budget. No uniform lower convergence on this circle is needed.

On the positive ray, local uniform convergence gives

\[
f_j(x)=d_j^{-1}\log G_j(e^x)-x/2\to h_b(x)
\]

locally uniformly in real `x`. Each `f_j` is convex. At every fixed `x>0` where `h_b` is differentiable, the two secant inequalities prove `f_j'(x)->h_b'(x)=a_b(x)`. There is no differentiation of a weakly convergent zero measure.

For a fixed positive tilt, dilation maps the imaginary circle onto itself. The inequality

\[
\frac{\sqrt{1+e^{2x}|w|^2}}{\sqrt{1+|w|^2}}\le e^x
\]

and the convergent normalizer give the sharper rate `e_b+x/2-h_b(x)`. The coefficient-extraction overhead is `log(d_j+1)/d_j`, explaining why degrees must diverge. Mean correction is then performed with `b`, the positive tilt, and the resulting finite block fixed in the stated order.

The curve is defined for fixed `b>0`; this review supplies no uniform exchange of `b -> 0` or `b -> infinity` with the polynomial approximation. The operational endpoints `c=0` and `c=1` are handled separately in the manuscript and existing formalization. No uniform positive lower bound on `min(p,1-p)` is required as `p -> 1`, because the correction step fixes an interior target first.

## 7. Recommended bounded formalization task

Prove the compact-metric truncation theorem in Section 2 first, including its explicit tail error and compact-family uniform variant. Then establish the chordal/sector bridge (E), the exact polynomial factorization identity, and the compact imaginary-circle supremum corollary. These are meaningful dependencies of the manuscript's analytic achievability argument.

The implementation must treat a logarithm at zero as `-infinity`, or define the potential as the infimum of integrals of the continuous kernels `log(max(dist,exp(-M)))`. Lean's ordinary real logarithm is totalized with `Real.log 0 = 0`; using that value literally for moving-point root evaluations would formalize the wrong potential. All truncated kernels have strictly positive arguments, so they avoid this problem until the explicit extended-real limit.

Do not represent the desired polynomial limit, obstacle comparison, or zero-measure approximation as an unexplained hypothesis and then call the complete analytic cost curve formalized. Completing this bounded theorem would close the normalization/convergence interface. The full obstacle/Riesz construction and the imported Bergweiler--Eremenko existence theorem would retain their separate written/external status.

## 8. What would remain after formalizing this lemma

| Obligation | Relationship to the result proved in this review |
| --- | --- |
| Holomorphic branch, boundary values, reflection, and subharmonicity of `h_b` | Not proved by a measure limit theorem; the actual analytic construction still needs its own formal development. |
| The obstacle comparison and the mean lower bound | Still require the maximum principle on the stated contact-set complement, end behavior, and the normalized contact derivative. The already formal operational strong converse does not replace this evaluation of the threshold. |
| Riesz mass one, potential representation, and normalized target identity | Required to identify the abstract kernel limit with this particular `U`. The stated density/tail estimates and harmonic uniqueness argument must be justified independently. |
| Existence of the positive-coefficient approximants | Remains the Bergweiler--Eremenko theorem, together with verification of its precise hypotheses. The kernel result begins after those measures have been obtained. |
| Obrechkoff's sector estimate for actual polynomial zero measures | Verified here against the primary source, but not formalized here. A formal abstract theorem with the ball/sector condition explicit is useful and honest, while an end-to-end claim still needs this input discharged. |
| Convex derivative passage and Fourier-budget conversion for the literal polynomials | The proof above gives these written consequences; their actual Lean interfaces must be implemented or matched to existing finite results. A scalar rate hypothesis alone would not be that bridge. |
| Curve range, endpoint parameter limits, and explicit half-pair evaluation | Unchanged by this lemma. The operational states at `c=0,1` have separate formal endpoint proofs, but that does not prove all analytic parameter identities. |
| Mean correction and preparation at all large copy lengths | The earlier Bell packet already reports these actual operational results formalized; reuse their precise statements instead of duplicating them. |
| Sharper quantitative filtering schedules and an effective block-length bound | Not obtained: weak convergence plus these compactness arguments provides no computable speed of approximation. The two sharper schedules retain their existing written status. |

This gives a bounded, reusable next theorem with a quantitative singular-tail bound. It sharpens the analytic interface by isolating sufficient assumptions and proving local uniformity, but it does not by itself convert the full analytic cost curve into a formally verified theorem.
