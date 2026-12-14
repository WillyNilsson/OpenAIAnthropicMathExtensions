# Next bridge: actual polynomial roots and chordal normalization

**Status:** proposed bounded formalization task, based on source/API inspection only. No new bridge was implemented or compiled for this note. Willy Nilsson directed the work; ChatGPT performed the analysis.

## Recommendation

The smallest substantive next bridge is the **exact representation of a normalized polynomial by the potential of its actual root multiset on a concrete chordal sphere**. End the next reservation at that identity, including zero evaluations and infinity. This connects the five completed measure-theory modules to actual polynomial objects without opening the much larger obstacle/Riesz or positive-polynomial existence proofs.

Use two bounded source paths with matching namespaces:

- `Extensions/ChordalGeometry.lean`: a concrete sphere model, its finite-point coordinates and infinity, and the exact distance formulas needed by the existing kernel.
- `Extensions/PolynomialRootPotential.lean`: the multiplicity-weighted probability measure of an actual polynomial and its exact normalized potential identity.

The subsequent sector-to-small-ball lemma is specified below as the next independent task. It is not necessary to assume or formalize Bergweiler–Eremenko approximation to prove the proposed single-polynomial representation.

## Source and dependency boundary

Inspected `notes/bell-formation.tex`, especially `eq:transforms`, `lem:polynomial-control`, `eq:moving-point`, `eq:weighted-bound` and the following achievability proof. Its inspected SHA-256 is `d0f7be9a4293700ea45c0b5e4cfac064b7a2984dbf9182f6ba74188c4e79fe06`. The earlier normalized-limit note has SHA-256 `e0c16e329ef065bd1b7dfeae93d9c2d4fa04006bb636f7e0c9b3dfd8c8ccdbc7`.

The final Kernel/Tail/Weak/Envelope/Integral sources reviewed here are exactly those recorded in the two semantic-review notes in this directory. In particular, the current modules already supply:

| Existing interface | What the polynomial application still must supply |
| --- | --- |
| Actual cutoff integrals on compact metric probability spaces | The actual chordal metric space and empirical root probability measures |
| `SmallBall` and its tail/integral consequences | Uniform local mass bounds for positive-polynomial root measures |
| Normalized moving-point upper control | Exact equality between polynomial weighted values and normalized root potentials |
| Compact normalized-envelope bound | The compactified imaginary axis and the limiting obstacle bound on it |
| Uniform real convergence on controlled sets | Uniform local constants on compact positive-ray intervals and at the anchor |

The pinned Mathlib checkout inspected is `0df444a360eaa60ab8c11dca51a86af692955474`, with Lean 4.33.1. No named chordal/Riemann-sphere metric or Obrechkoff/Bergweiler–Eremenko theorem was found in that source tree.

## 1. Concrete geometry, with the scale fixed

A direct model avoids replacing Mathlib's global metric instances:

```lean
-- Proposed definitions; these identifiers do not yet exist.
abbrev ChordalSphere :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2 : ℝ)
finite : ℂ → ChordalSphere
infty : ChordalSphere
```

Equip the subtype with its inherited Euclidean metric and Borel sigma-algebra. Use the explicit coordinates

\[
\operatorname{finite}(z)=\left(
 \frac{\Re z}{1+|z|^2},\;
 \frac{\Im z}{1+|z|^2},\;
 \frac{|z|^2-1}{2(1+|z|^2)}\right),
\qquad \operatorname{infty}=(0,0,1/2).
\]

The required geometry endpoint is:

\[
d(\operatorname{finite}(z),\operatorname{finite}(w))
 =\frac{|z-w|}{\sqrt{1+|z|^2}\sqrt{1+|w|^2}},
\qquad
d(\operatorname{finite}(z),\operatorname{infty})
 =\frac1{\sqrt{1+|z|^2}}.
\]

Also prove compactness, `dist ≤ 1`, continuity/injectivity of `finite`, and that its range is the complement of `infty`. The inverse finite coordinate is `(x₀ + i*x₁)/(1/2 - x₂)`. These facts identify the model with the actual compactified complex plane; a homeomorphism to `OnePoint ℂ` can be constructed through the existing one-point API. The imaginary axis with infinity is the closed coordinate slice `{x | x.val 0 = 0}`, so its compactness is elementary in this model.

**Scale trap:** `onePointEquivSphereOfFinrankEq` supplies a homeomorphism, not the manuscript's metric identity; it uses a chosen continuous linear equivalence. In addition, Mathlib's `stereographic_apply` uses `2/(1 - inner)`, and `stereographic'_symm_apply` has denominators `‖x‖² + 4`. To recover the usual complex coordinate on the unit sphere, the plane coordinate must be scaled appropriately, followed by the factor `1/2` for the chordal sphere. Direct coordinates above make this normalization explicit. A unit sphere with its ordinary distance would introduce a factor of two.

## 2. Actual root measure and the required equality

First work with `P : Polynomial ℂ`, `0 < P.natDegree` and `P.eval 1 ≠ 0`. Positivity of coefficients is not needed for factorization. Let `d := P.natDegree` and define

\[
\mu_P=\frac1d\sum_{\zeta\in P.\mathrm{roots}}
 \delta_{\operatorname{finite}(\zeta)},
\]

where the sum is over the **multiset**, retaining multiplicity. `PMF.ofMultiset` already provides exactly the count/cardinality distribution and a probability measure. Construct it on `P.roots.map finite`; complex splitting and `Splits.natDegree_eq_card_roots` identify its denominator with `d`. Do not replace the roots by `toFinset` without retaining their counts.

For polynomial evaluations use an actual extended logarithm:

```lean
-- Proposed helper, backed by an existing Mathlib logarithm.
def logNorm (z : ℂ) : EReal :=
  ENNReal.log (ENNReal.ofReal ‖z‖)
```

This returns `⊥` at a zero. The following are Lean-shaped target statements, **not compiled declarations**. `rootMeasure`, `finite` and `infty` are the new concrete definitions above; `normalizedPotential` is the existing Weak definition.

```lean
theorem polynomial_potential_finite
    (P : Polynomial ℂ) (hd : 0 < P.natDegree)
    (h1 : P.eval 1 ≠ 0) (w : ℂ) :
    normalizedPotential (rootMeasure P hd) (finite 1) (finite w)
        - ((Real.log 2 / 2 : ℝ) : EReal) =
      ((1 / (P.natDegree : ℝ) : ℝ) : EReal) *
          logNorm (P.eval w / P.eval 1)
        - ((Real.log (1 + ‖w‖ ^ 2) / 2 : ℝ) : EReal)

theorem polynomial_potential_infty
    (P : Polynomial ℂ) (hd : 0 < P.natDegree)
    (h1 : P.eval 1 ≠ 0) :
    normalizedPotential (rootMeasure P hd) (finite 1) infty
        - ((Real.log 2 / 2 : ℝ) : EReal) =
      ((Real.log ‖P.leadingCoeff / P.eval 1‖ /
          (P.natDegree : ℝ) : ℝ) : EReal)
```

The proof should explicitly cover `P.eval w = 0`: the empirical measure has a positive atom at `finite w`, so its cutoff potential is `⊥`. For nonroots, all support distances are positive and the finite cutoff sum eventually equals the ordinary logarithmic sum. Factorization and the chordal distance formulas then give the identity. The anchor is not a root because of `h1`; its finiteness must be proved rather than silently cancelling undefined extended quantities. Infinity is not an atom of a single actual-degree empirical measure, and its formula follows from the normalized leading coefficient.

This argument requires new finite-support/cutoff reasoning, but no new general convergence theorem or general extended-real integration framework. A finite-support integral formula can use the existing PMF or finite-sum-of-Dirac APIs. Do not define the polynomial's weighted value to be the normalized potential and then claim the displayed equality by definition: the polynomial side must remain its actual evaluation/leading-coefficient expression.

For the real nonnegative-coefficient wrapper, use explicit hypotheses `∀ k, 0 ≤ P.coeff k` and `P ≠ 0`. Prove `0 < P.eval r` for `r > 0` by the finite coefficient sum. Map to `ℂ`, preserving degree, and normalize by `P.eval 1`. This supplies the manuscript's `G(1)=1` and excludes positive-real roots without imposing strict positivity on every coefficient.

## 3. Following task: sector control to the exact `SmallBall` input

For a sphere probability measure define a visible sector hypothesis using

\[
S_\theta=\{\operatorname{finite}(z):z\ne0,\;|\arg z|\le\theta\},
\qquad \nu(S_\theta)\le 2\theta/\pi
\quad(0\le\theta\le\pi/2).
\]

For `0 < a ≤ b`, set

\[
A=\sqrt{1+b^2},\quad K=2(b+1)A,\quad
r_0=\min\{1/(2A),a/(2K)\},\quad C=4K/(\pi a).
\]

The concrete next statement is

```lean
-- A separate proposed theorem after the geometry exists.
theorem smallBall_positive_interval_of_sector_bound
    (ν : ProbabilityMeasure ChordalSphere)
    (hsector : SectorBound ν) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∀ r ∈ Set.Icc a b,
      SmallBall ν (finite (r : ℂ)) C 1 r0
```

Here `C,r0` are the displayed definitions. Prove the ball excludes infinity, then use the distance formula to obtain `‖z-r‖ ≤ K*t < r/2`, which also excludes zero. Elementary planar geometry gives `|arg z| ≤ 2*K*t/a`; apply the sector bound and measure monotonicity. The constants work simultaneously over the entire interval. Enlarge the interval to include the anchor `1` before using normalized uniform convergence.

The external input must remain visible. Bergweiler–Eremenko's author version, [equation (1.3)](https://www.math.purdue.edu/~eremenko/dvi/saddle13.pdf), records Obrechkoff's bound with the extra factor equal to the nonzero-root mass, at most one. Its Theorem 1 supplies approximation from separate conjugation/radial-potential hypotheses. Neither classical theorem is present in the pinned Mathlib search. A theorem parameter `hsector` is an honest conditional interface; a custom axiom or an unconditional positive-polynomial theorem would not be acceptable. Proving Obrechkoff itself is a separate reservation.

Once root representation and sector conversion exist, the current Weak/Envelope theorems immediately yield the polynomial-control moving-point bound and positive-ray locally uniform convergence, conditional on weak convergence of the actual root measures. Identifying the limiting potential with the manuscript's specifically constructed `U`, and proving its imaginary-circle obstacle bound by `e_b`, remain separate potential-theory obligations.

## 4. Normalization, degree and infinity checks

- **The additive constant is negative:** the weighted value is `normalizedPotential - log(2)/2`. At `w=1`, both sides must be exactly `-log(2)/2`. At infinity the result is `log ‖leadingCoeff(P)/P(1)‖ / d`.
- **Degree means actual degree:** the approximation sequence is indexed by `j` with `d_j := P_j.natDegree`; it need not satisfy `d_j=j`. Degree divergence is unnecessary for this representation and the measure-limit theorem. It is needed later for `log(d_j+1)/d_j → 0` in the Fourier coefficient-extraction overhead.
- **A Bell block length can exceed polynomial degree:** for `G(w)=∑_{j=0}^n p_j w^j`, `natDegree G` can be less than `n`. The initial bridge above deliberately uses actual degree. A later block-length version must add `(n-d)/n` mass at infinity and scale finite root masses by `1/n`. If `d<n`, its weighted value at infinity is `⊥`, not the finite leading-coefficient formula. Do not silently substitute `d` for `n`.
- **Multiplicity is essential:** repeated roots carry repeated mass; taking roots as a set changes the potential.
- **Finite support does not give a sequence-uniform anchor bound:** each polynomial avoiding `1` has a positive distance from its roots to the anchor, but those distances may shrink with `j`. The uniform sector estimate is still needed.
- **Do not use `Real.log 0` for moving numerator evaluations.** The extended numerator at a root is `⊥`; the ordinary real logarithm is safe only on a proved nonzero evaluation or a proved null singularity.
- **No endpoint equality follows from weak convergence/sector control.** The finite-polynomial leading-coefficient formula is exact, but its sequence need not converge to the limiting sphere potential at infinity. Existing written counterexamples also rule out unconditional equality at zero.
- **Plane convergence must match its topology:** `ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous` transfers genuine weak probability convergence through the finite embedding. If an external theorem supplies only vague plane convergence, first prove tight/no-lost-mass convergence using the limiting mass-one hypothesis. A mass deficit becomes a sphere atom at infinity.
- **Degree growth can be arranged separately:** for positive integers `k`, `P^k` has the same empirical root probability and normalized per-degree logarithm. `roots_pow` and `natDegree_pow` support the proof. The case `k=0` must be excluded.

## 5. Verified pinned API starting points

| API | Exact import / source family |
| --- | --- |
| `Polynomial.Splits.eval_eq_prod_roots`, `Splits.natDegree_eq_card_roots` | `Mathlib.Algebra.Polynomial.Splits` |
| `Complex.isAlgClosed`, hence `IsAlgClosed.splits` | `Mathlib.Analysis.Complex.Polynomial.Basic` |
| `Polynomial.mem_roots`, `count_roots`, `roots_pow` | `Mathlib.Algebra.Polynomial.Roots` |
| `Polynomial.natDegree_map_eq_of_injective`, `natDegree_pow` | `Mathlib.Algebra.Polynomial.Degree.Lemmas`, `.Domain` |
| `Polynomial.eval_eq_sum_range` | `Mathlib.Algebra.Polynomial.Eval.Degree` |
| `PMF.ofMultiset`, `ofMultiset_apply`, `support_ofMultiset` | `Mathlib.Probability.Distributions.Uniform` |
| `PMF.toMeasure.isProbabilityMeasure`, `toMeasure_apply_singleton` | `Mathlib.Probability.ProbabilityMassFunction.Basic` |
| `PMF.integral_eq_tsum` | `Mathlib.Probability.ProbabilityMassFunction.Integrals` |
| `integral_finsetSum_measure`, `integral_smul_measure`, `integral_dirac` | `Mathlib.MeasureTheory.Integral.Bochner.Basic` |
| `ENNReal.log_zero`, `log_ofReal_of_pos`, `log_mul_add`, `log_pow` | `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog` |
| `EuclideanSpace.real_norm_sq_eq`, `Complex.isometryOfOrthonormal` | `Mathlib.Analysis.InnerProductSpace.PiL2` |
| `isCompact_sphere` | `Mathlib.Topology.MetricSpace.ProperSpace` |
| `onePointHyperplaneHomeoUnitSphere`, `onePointEquivSphereOfFinrankEq` | `Mathlib.Topology.Compactification.OnePoint.Sphere` |
| `stereographic_apply`, `stereographic'_symm_apply` | `Mathlib.Geometry.Manifold.Instances.Sphere` |
| `ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous` | `Mathlib.MeasureTheory.Measure.ProbabilityMeasure` |

These names were located in source; their proposed composition above has not been compiled. The two new modules should receive strict compilation, compiled type/axiom review and the normal combined replay before any status upgrade. Reserve only the chordal/polynomial paths; repetition, Werner, four-laboratory and existing Bell operational proofs are disjoint and need no modification.
