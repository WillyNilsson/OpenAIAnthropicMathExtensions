# Independent reconstruction of the remaining Bell analytic bridge

**Date:** 14 December 2026. **Reviewer:** ChatGPT/Codex, under Willy Nilsson's direction. **Reviewed source:** `work/bell_asymptotic/notes/bell-formation.tex`, the obstacle and positive-polynomial sections, together with the earlier analytic audits. This is an internal mathematical review, not a Lean verification or an independent human review. The initial review was read-only; this checkpoint was subsequently authorized within the new strong-converse reservation.

## Assessment

I found no counterexample or missing hypothesis that invalidates the stated obstacle or positive-polynomial argument. I reconstructed the delicate steps below rather than taking the earlier favorable assessments as evidence. The central analytic curve remains a written theorem: the current formal mean-cost characterization does not establish its potential-theory evaluation.

The new direct exponential-tilt route being developed in this reservation can remove the obstacle argument from the dependency chain of the strong converse. It does not evaluate the explicit curve. This is a useful separation of the two remaining questions.

## 1. Square-root and arctangent branches

For `u=x+iy` in `x>0, 0<y<pi/2`,

\[
\operatorname{Im}(b^2+\sinh^2u)
 =\tfrac12\sinh(2x)\sin(2y)>0.
\]

Consequently the principal square root `R_b(u)` has both real and imaginary parts positive; the denominator `t^2+R_b(u)^2` does not vanish for real `t`. The integral defining `A_b` is holomorphic locally by domination, and the primitive is unambiguous in the simply connected quadrant, with analytic continuation from a neighborhood of zero.

For `R` in that quadrant, the branch of `arctan(R/t)` continuing from positive real `R` satisfies

\[
0<\operatorname{Re}\arctan(R/t)<\pi/2,\qquad
\operatorname{Im}\arctan(R/t)
 =\tfrac12\log\left|\frac{t-iR}{t+iR}\right|\ge0.
\]

As `R` approaches `ir` from the right, its real part tends to `pi/2` for `t<r` and zero for `t>r`. The Stieltjes density has no atoms. Its only possible finite endpoint singularity is inverse square root, so its logarithmic integral is locally uniformly integrable. In particular `A_b` has continuous finite boundary values, including the junction `b=1,R=0`; at that junction the potentially problematic term is of order `R log(1/R)`, which tends to zero.

## 2. Boundary and reflection checks in all three regimes

For `b<1`, write `t0=sqrt(1-b^2)`. On the noncontact part of the vertical edge, `r^2=sin^2(y)-b^2<t0^2`, so `p_b(r)=0` and `h_x=0`. On the horizontal edge, `r^2=cosh^2(x)-b^2` and `p_b(r)=tanh(x)`, giving `h_x=g'(x)`.

For `b=1`, the vertical edge is a contact edge and the horizontal edge also contacts its obstacle. The common endpoint is harmless by the preceding boundary estimate. The explicit `b=1` calculation independently gives `c_1=2/pi` and `e_1=(log 2)/2`.

For `b>1`, the vertical edge is entirely a contact edge. The horizontal noncontact interval ends at `x0=arcosh(b)`. On that interval,

\[
h_x\ge p_b(0)/2=\tfrac12\tanh(x_0)\ge g'(x).
\]

Integrating backwards from `x0`, where equality with the obstacle is known, gives the required upper obstacle inequality; integrating in the opposite direction would give the wrong conclusion. On this interval `h_y=0`, which is exactly what is needed for harmonic reflection.

The distributional jumps after reflection are `2h_x` across a vertical seam and `-2h_y` across an upper seam. Both are nonnegative and vanish off the contact sets. The real edge has zero normal derivative. Locally bounded first derivatives exclude additional point masses at the finitely many junctions.

## 3. End behavior and the actual comparison domain

The density satisfies `dp_b(t)=O_b(t^-3)dt` at infinity and has a finite first moment. In the Stieltjes representation, split at `t=|R|/2`. The lower part uses `arctan(R/t)=pi/2-arctan(t/R)`; the upper part is controlled after scaling, including the integrable logarithmic singularity when `R` approaches the imaginary axis. This gives `A_b=1/2+O_b(1/|R|)` uniformly in the closed quadrant.

Since `|R_b(x+iy)|` is comparable to `e^x` uniformly for `0<=y<=pi/2`, the asserted end expansion and its gradient control follow. The constant is exactly `e_b-log 2` by the defining real integral for `e_b`.

The comparison domain must be the cylinder with **contact portions** removed. Removing all boundary lines would lose the correct boundary data on noncontact portions. The manuscript makes the correct choice. For every `delta>0`, truncate sufficiently far out so the two end boundaries have `H-h_b<=delta`; the other boundary limits are at most zero. Apply the maximum principle on each component and let the truncation grow, then let `delta` decrease to zero. Polynomial zeros cause values `-infinity`, not a positive obstruction.

The mean conclusion uses the normalized contact `H(0)=h_b(0)=0` and a right derivative. It must not be inferred for subnormalized laws; the manuscript correctly retains only comparison for those laws.

## 4. Potential normalization and the zero measures

The end gradient bounds imply that `U(w)=h_b(log w)+(log|w|)/2` extends continuously at zero without an atom in its Riesz measure, and has total Riesz mass one by the large-circle flux. A seam density `O(e^{-|x|})` becomes a ray density `O(1)` at zero and `O(r^-2)` at infinity under `r=e^x`. The circle contributions have bounded densities.

These estimates establish continuity of the logarithmic potential `V` and `V(w)=log|w|+o(1)`. A more explicit tail proof is available: the contribution inside radius `R/2` is bounded using a truncated first moment `O(log R)` divided by `R`; the annulus `R/2<|zeta|<2R` has density `O(R^-2)` and an integrable rescaled logarithmic singularity; outside `2R`, the integral of `t^-2 log(t/R)` is `O(1/R)`. Thus `U-V` is bounded and entire harmonic and is constant.

Bergweiler–Eremenko's Theorem 1 requires conjugation symmetry, mass at most one, and radial maximality of its specified potential. All three are the properties actually established here. Its equation (1.3) is the Obrechkoff sector estimate used below. Primary source: [author PDF](https://www.math.purdue.edu/~eremenko/dvi/saddle13.pdf), also [arXiv:1409.4640](https://arxiv.org/abs/1409.4640).

The normalization lemma does not follow from weak convergence alone. For each fixed `r>0`, the sector estimate gives

\[
\mu_m(B(r,t))\le C_r t,
\quad
\int_{|\zeta-r|<\delta}-\log|\zeta-r|\,d\mu_m
 \le C_r\delta(1+|\log\delta|).
\]

This is the needed uniform integrability at both the evaluation point and the normalizing point `1`. The chordal kernel handles infinity: its normalizing term tends to a finite value at infinity, so a small amount of zero mass escaping very far cannot corrupt the normalization through a large raw logarithmic moment. The limiting mass is one, so plane convergence gives sphere convergence without loss of mass.

For moving evaluation points, truncate the numerator chordal logarithm from below. The truncated kernel is continuous on the product of two spheres; weak convergence and joint continuity apply. Then remove the truncation monotonically. Compactness gives the upper bound on the entire imaginary circle. No lower semicontinuity of an unbounded logarithmic kernel is being assumed.

If the approximation theorem is used without an explicit increasing-degree clause, replace approximating polynomials by arbitrary large positive integer powers. This preserves their empirical zero measures and their normalized per-degree potentials and ensures degrees tend to infinity.

## 5. Tilt and mean correction

The pointwise limit of convex logarithmic generating functions gives convergence of derivatives at each fixed positive tilt by the two secant inequalities. At zero the even barrier has a cusp, so derivative convergence there would be unjustified. The positive fixed tilt in the manuscript is essential and correct.

In fact its budget estimate can be sharpened. Keeping the normalization denominator instead of dropping it yields

\[
\limsup_m\frac1m\log B(\widetilde G_m)
 \le e_b+\frac x2-h_b(x),
\]

whereas the paper only needs the valid weaker bound `e_b+x`. If the tilted mean is `p_m`, append

\[
r=\left\lceil m|p-p_m|/\min(p,1-p)\right\rceil
\]

independent signs with their common mean chosen to correct the total exactly. Their budget is at most `2^r`. First take the fixed tilt small and then the polynomial degree large; `r/m` becomes arbitrarily small. Fix the resulting finite block before invoking the formal mean-to-product theorem. The final staircase runs through fixed blocks and therefore supplies every sufficiently large output length. No variance control of the polynomial zero approximants is needed.

## 6. Newly checked 2026 prior work

Kondra, Brinster, Kampermann, Bruß and Wyderka, [*Very Strong Irreversibility of Quantum Entanglement*, arXiv:2607.27195](https://arxiv.org/abs/2607.27195), Appendix C.1, Theorem 6, equation (156), proves for completely PPT-preserving formation

\[
F(\Lambda_n(\Phi_M),\rho^{\otimes n})
 \le 2^{\log_2 M-nE_{N,\mathrm{PPT}_2}^{1/2}(\rho)}.
\]

Their exactly solved examples in Appendix C.2 are weighted complete-bipartite mixtures of antisymmetric vectors and have formation cost one ebit. Thus neither a general PPT formation exponential-converse bound nor the existence of exact strong-converse formation examples is new here. The paper does not state the noisy two-Bell-state cost curve. Lami's [arXiv:2610.12454](https://arxiv.org/abs/2610.12454) concerns PPT **distillation** and should remain a separate comparison.

The following separation is our own direct calculation, not a result attributed to that source. For the noisy Bell state, the separable state

\[
\tau=(|00\rangle\langle00|+|11\rangle\langle11|)/2
\]

belongs to their comparison set `PPT_2` (choose the positive witness `Y=tau`). Since `rho_c` and `tau` commute,

\[
F(\rho_c,\tau)=\frac{1+\sqrt{1-c^2}}2,
\qquad
E_{N,\mathrm{PPT}_2}^{1/2}(\rho_c)
\le-\log_2\frac{1+\sqrt{1-c^2}}2.
\]

At `c=2/pi`, this upper bound is strictly below `1/2`, whereas the manuscript's proposed exact cost is `1/2` ebit. Therefore their displayed general formation bound cannot by itself prove the full sharp Bell threshold. This comparison does not require an exact evaluation of their SDP.

Retrieval detail for the parent: the primary full text was accessible by opening search reference `turn925585016academia8`, producing `turn854532817view3`; direct URL opens happened to fail. Theorem 6 is at text lines 662–670, and the antisymmetric definition at 729–740. The parent should reopen the primary reference before using its web citation in the user response.

## 7. Bounded formalization priorities

The pinned Mathlib provides complex arctangent, harmonic functions, weak finite-measure convergence and uniform-integrability infrastructure, but I found no ready subharmonic/Riesz-potential comparison framework. A complete formal obstacle construction would require substantial foundational work, including reflection in distributions, boundary values of the logarithmic Stieltjes transform, and the Riesz representation of this particular potential. Merely wrapping the extremal inequality as a hypothesis would not close it.

Two bounded central targets are more realistic now. First, the direct exponential-tilt argument can establish the strong converse from the already formal mean cost without evaluating the potential. Second, the quantum fidelity step can be proved directly with the existing `Third.trace_cauchy`: represent purifications by arbitrary finite rectangular amplitude matrices `A,B`, split them by an actual orthogonal projection `E` and `1-E`, and bound both Hilbert–Schmidt overlaps. Taking the supremum over all finite ancilla dimensions gives squared Uhlmann fidelity, with no imported monotonicity assumption. That module is the next assigned implementation.

For a later analytic formalization, the most useful standalone theorem is the normalized positive-polynomial limit lemma: sector mass control plus sphere weak convergence implies convergence on the positive ray and the moving-point upper bound for normalized potentials. It isolates the only nontrivial passage from the external zero-measure theorem to actual probability polynomials. Proving only the final scalar tilt inequality would leave this central approximation obligation open.

## Integration update after implementation

The direct operational strong converse and the purification-fidelity module proposed above have now been implemented in the six frozen source modules. Their exact theorem meanings and compiled checks are recorded in [semantic-review.md](semantic-review.md); the combined root gate has its own receipt. The revised manuscript includes the sharper written tilt estimate from Section 5. The remaining analytic obligations described here are unchanged. This dated initial reconstruction remains an AI review of written mathematics.
