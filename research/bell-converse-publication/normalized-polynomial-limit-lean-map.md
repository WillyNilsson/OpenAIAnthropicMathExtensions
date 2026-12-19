# Lean feasibility map: normalized logarithmic-potential limit

**14 December 2026. Source inspection only; no new formalization or compilation.** Read the reviewed `normalized-polynomial-limit.md` and the actual pinned Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` (Lean 4.33.1). No dependency or repository files were changed.

## Recommended next assignment

Formalize Section 2's compact-metric theorem first: derive finite anchor potentials and their convergence, the explicit truncation error, moving-point upper semicontinuity under weak convergence, and uniform convergence on compact sets with uniform local mass control. The required measure-theory and compactness foundations already exist. The new work consists of the logarithmic-tail estimate and assembling the interfaces. Explicit chordal geometry and the connection to actual polynomial zeros should be a subsequent task.

Use `ProbabilityMeasure X`, with `[MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]` and the explicit bound `∀ x z, dist x z ≤ 1`. Use natural-number truncation levels:

```text
k m x z = Real.log (max (dist x z) (Real.exp (-(m : ℝ))))
A μ m x = ∫ z, k m x z ∂(μ : Measure X)
potential μ x : EReal = ⨅ m : ℕ, (A μ m x : EReal)
```

These are proposed definitions, not checked Lean code. Prove `-m ≤ k m x z ≤ 0`, joint continuity for each fixed `m`, and antitonicity in `m`. Defining the potential by the infimum preserves `-∞` at atoms and avoids the incorrect use of `Real.log 0 = 0`. First prove that the anchor potential is a real number; only then subtract it in the normalized potential. A separate representation lemma can identify the infimum with the negative nonnegative Lebesgue integral of the extended negative logarithm.

## Existing APIs verified in this pin

All paths below are relative to the pinned Mathlib checkout, and every named declaration was located in its source.

| Obligation | Existing declaration and import |
| --- | --- |
| Weak convergence of probability measures | `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `tendsto_iff_forall_lintegral_tendsto`, and `continuous_integral_boundedContinuousFunction`; import `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`. These use `X →ᵇ ℝ` or `X →ᵇ ℝ≥0`. |
| Finite-measure version | `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto`, `tendsto_iff_forall_lintegral_tendsto`, and `continuous_integral_boundedContinuousFunction`; import `Mathlib.MeasureTheory.Measure.FiniteMeasure`. Probability measures are simpler for the present theorem because their masses are exactly one. |
| Compact-domain continuous test functions | `MeasureTheory.ProbabilityMeasure.continuous_integral_continuousMap`; `ContinuousMap.equivBoundedOfCompact` and `ContinuousMap.isometryEquivBoundedOfCompact` in `Mathlib.Topology.ContinuousMap.Compact`. |
| Transfer of the local ball bound to the weak limit | `MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto`; import `Mathlib.MeasureTheory.Measure.Portmanteau`. It gives `(μ : Measure X) G ≤ L.liminf (fun i ↦ (μs i : Measure X) G)` for an open `G`. It requires `HasOuterApproxClosed X`, supplied in the metrizable setting. Combine with `Metric.isOpen_ball` and the uniform bound. No boundary-null hypothesis is necessary. |
| Tail / layer-cake identity | `MeasureTheory.lintegral_eq_lintegral_meas_lt` in `Mathlib.MeasureTheory.Integral.Layercake`: for an a.e.-nonnegative **real-valued** a.e.-measurable `f`, `∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ t in Ioi 0, μ {x | t < f x}`. It does not assume integrability. `MeasureTheory.Integrable.integral_eq_integral_meas_lt` gives the real-integral form once integrability is known. |
| Exponential tail evaluation | `integrableOn_exp_mul_Ioi` and `integral_exp_mul_Ioi` in `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals`; the latter gives `∫ s in Ioi M, exp (a*s) = -exp(a*M)/a` for `a<0`. Use `a=-α`. `exp_neg_integrableOn_Ioi` also exists in `Mathlib.MeasureTheory.Integral.ExpDecay`. |
| Integral bounds uniform in the measure | `BoundedContinuousFunction.integrable`, `norm_integral_le_norm` for probability measures, and `norm_integral_le_mul_norm` for finite measures; import `Mathlib.MeasureTheory.Integral.BoundedContinuousFunction`. Apply the bound to a difference of two kernels. |
| Continuity into the space of test functions | `ContinuousMap.curry` and `ContinuousMap.continuous_of_continuous_uncurry` in `Mathlib.Topology.CompactOpen`, followed by the compact-domain bounded-function isometry above. This converts joint continuity into sup-norm continuity of `x ↦ k m x`. |
| Uniformity over a compact parameter set | `Equicontinuous.tendsto_uniformFun_iff_pi` in `Mathlib.Topology.UniformSpace.Ascoli`, together with `UniformFun.tendsto_iff_tendstoUniformly` in `Mathlib.Topology.UniformSpace.UniformConvergenceTopology`. The compact-subset version is `EquicontinuousOn.tendsto_uniformOnFun_iff_pi'`; alternatively work on the compact subtype. |
| Monotone nonnegative integration | `MeasureTheory.lintegral_iSup`, `lintegral_iSup'`, and `lintegral_tendsto_of_tendsto_of_monotone` in `Mathlib.MeasureTheory.Integral.Lebesgue.Add`. Apply to `ENNReal.ofReal (-k m x z)`, which increases in `m`. |
| Extended logarithm at zero | `ENNReal.log : ℝ≥0∞ → EReal`, `ENNReal.log_zero`, `log_ofReal_of_pos`, and `log_monotone` in `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog`. `ENNReal.continuous_log` and `ENNReal.measurable_log` are in `Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp`. Thus an extended logarithm itself does **not** need to be developed. |
| Extended infimum and limsup passage | `tendsto_atTop_iInf` in `Mathlib.Topology.Order.MonotoneConvergence`; `Filter.limsup_le_limsup` in `Mathlib.Order.LiminfLimsup`; `Filter.Tendsto.limsup_eq` in `Mathlib.Topology.Order.LiminfLimsup`. `EReal.tendsto_coe`, `EReal.limsup_add_le`, and `EReal.continuousAt_add` are in `Mathlib.Topology.Instances.EReal.Lemmas`. The latter two have explicit conditions excluding incompatible infinite endpoints, which the finite anchor supplies. |
| Compact-supremum corollary | `IsCompact.tendsto_subseq` in `Mathlib.Topology.Sequences` extracts a convergent subsequence of chosen points. Metric spaces supply the first-countability requirement. Use finite real thresholds also when the limiting supremum is `⊥`. |

The weak-convergence signature is precisely `Tendsto μs F (𝓝 μ) ↔ ∀ f : X →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure X)) F (𝓝 (∫ x, f x ∂(μ : Measure X)))`.

## Two implementation choices that avoid unnecessary infrastructure

**Prove the tail bound with two finite truncations.** For `N≥M`, apply the existing real-valued layer-cake theorem to the bounded continuous function

```text
z ↦ max (-k N a z - M) 0.
```

Its positive level sets, for `0<t<N-M`, are the metric balls of radius `exp(-(M+t))`; for larger `t` they are empty. The small-ball assumption therefore gives

```text
0 ≤ A μ M a - A μ N a ≤ (C/α) * exp(-α*M)
```

when `exp(-M)<t₀`. This proof includes the singular point without assigning it a false finite untruncated logarithm. It makes the real sequence `A μ M a` Cauchy and supplies finiteness of the anchor and the limiting tail estimate. Alternatively establish the zero mass of `{a}` first and apply layer cake to the a.e. real logarithm. The two-truncation route has fewer a.e. singularity obligations.

**Derive the moving-test-function lemma by splitting the difference.** For `f_j → f` in the bounded-continuous sup norm and `μ_j → μ` weakly, use

```text
|∫ f_j dμ_j - ∫ f dμ|
  ≤ ‖f_j-f‖∞ + |∫ f dμ_j - ∫ f dμ|.
```

The first term uses `BoundedContinuousFunction.norm_integral_le_norm`; the second uses weak convergence. For a fixed truncation level, currying the continuous kernel gives the sup-norm convergence required when `x_j→x`. Equicontinuity of the integral family follows from the same estimate, and Ascoli supplies uniform convergence on compact parameter sets. No new general Portmanteau theorem, uniform-integrability theory, or Banach-space integration theory is needed.

## Concrete module decomposition

These are proposed task paths/names and require a fresh ownership reservation before implementation.

| Proposed module | Exported mathematical interface / finish condition |
| --- | --- |
| `Extensions/LogPotentialKernel.lean` | Define the truncated kernel/integral and the `EReal` infimum potential. Prove continuity, bounds and monotonicity; prove joint convergence of the truncated integrals under a weakly convergent measure and a moving point, plus compact-family uniform convergence. |
| `Extensions/LogPotentialTail.lean` | Define the actual small-ball condition. Transfer it to the weak limit using open-set Portmanteau. Prove the two-truncation estimate with the exact constant `C/α`, real finiteness of the anchor, and the final truncation error. These are the main new analytic estimates. |
| `Extensions/LogPotentialWeak.lean` | Prove anchor convergence and normalized moving-point upper bounds, including right-hand value `⊥`; compact-supremum upper bound; uniform convergence on compact sets carrying uniform small-ball constants. **This three-module task is the recommended first deliverable.** |
| `Extensions/ChordalGeometry.lean` | Define the actual compactified complex space and chordal kernel, establish finite-point and infinity formulas, continuity and the bound by one; prove the explicit positive-interval ball-to-sector containment. This is separate elementary geometry with real proof work. |
| `Extensions/PolynomialRootPotential.lean` | Build probability measures from actual roots with multiplicity; prove the normalized factorization identity, including root evaluations and infinity; make degree normalization and `P(1)>0` explicit. |
| `Extensions/BellPolynomialLimit.lean` | Instantiate the abstract theorem for the actual zero measures and chordal geometry; prove positive-ray uniform convergence and compact imaginary-circle upper control. Keep Obrechkoff and the positive-polynomial approximation theorem explicit until their proofs are separately formalized. |

For factorization, existing APIs include `Polynomial.Splits.eval_eq_prod_roots` and `Polynomial.Splits.natDegree_eq_card_roots` in `Mathlib.Algebra.Polynomial.Splits`, `Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C` in `Mathlib.Algebra.Polynomial.Roots`, and `IsAlgClosed.splits` with the complex instance supplied by the complex polynomial imports. These supply factorization, but the normalized empirical-measure/potential identity remains new glue.

## What is actually missing

A full Mathlib text/name search found no chordal metric or named Riemann-sphere API, and no Obrechkoff or Bergweiler--Eremenko theorem. There is useful sphere infrastructure: `onePointHyperplaneHomeoUnitSphere` and `onePointEquivSphereOfFinrankEq` in `Mathlib.Topology.Compactification.OnePoint.Sphere`, with `stereographic`, `stereographic_apply`, and `stereographic'_symm_apply` in `Mathlib.Geometry.Manifold.Instances.Sphere`. These give topology and coordinates, but not the manuscript's exact chordal-distance formula or its normalization. In particular, half the Euclidean chord distance on the **unit** sphere is the manuscript's `χ`; a homeomorphism by itself does not establish that metric identity.

To minimize global instance work, a later implementation may state the kernel theorem for a jointly continuous `q : X → X → ℝ` with `0≤q≤1` and local sublevel-mass bounds, then instantiate `q` as half the sphere chord distance. That is an optional representation change, not a way to avoid proving the explicit complex-coordinate identities or sector estimate.

The missing ingredients for the first task are narrowly the specialized tail estimate, the finite-anchor identification, and the assembled uniform/moving-point theorem. General measure weak convergence, the extended logarithm, layer cake, compact-family uniformity and monotone convergence already exist. The obstacle/Riesz construction, positive-coefficient approximation existence, Obrechkoff's theorem, and the explicit half-pair evaluation remain separate mathematical obligations after this interface is formalized.

## Acceptance boundary

The first task should take only compact metric/Borel structure, probability-measure weak convergence, and the stated quantitative local ball bounds as analytic assumptions. It must derive the logarithmic convergence statements rather than assume them. Check the `⊥` numerator case and anchor finiteness explicitly. Later polynomial claims must use actual polynomial factorization and actual zero measures; the abstract measure theorem alone does not close the full Bell analytic cost curve. No compilation or proof-completeness claim follows from this API map.
