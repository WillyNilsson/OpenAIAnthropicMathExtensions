# Classical empirical and conditional-mixture estimate

## Checked mathematical endpoint

`Extensions/RepetitionClassical.lean` formalizes the finite classical part of
the marginal-selection proof in `notes/repetition.tex`, including the
empirical estimate, conditional Jensen step, l1 tensor telescoping, and the
interpretation as uniformly choosing one site from every block.

Let `Ω` be a finite experiment space, `p : Ω → ℝ` actual nonnegative weights
with sum one, `J` a finite set of blocks, `L` a nonempty finite set of sites
per block, and `Q` a finite outcome alphabet. Actual outcomes are a function
`out : Ω → J × L → Q`. Write `r = card J`, `ell = card L`, and `q = card Q`.

The definitions are literal finite sums:

```lean
IsProb p := (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1

empirical out ω j a :=
  (Fintype.card L : ℝ)⁻¹ *
    ∑ t : L, if out ω (j, t) = a then 1 else 0

agreement p out s t :=
  expectation p (fun ω => if out ω s = out ω t then 1 else 0)
```

If `c ≥ 0`, `δ ≥ 0`, and every pair of distinct sites satisfies
`|agreement p out s t - c| ≤ δ`, then `empirical_l2_bound` proves

\[
\mathbb E\|V_j-V_k\|_2^2\le 2/\ell+4\delta\qquad(j\ne k).
\]

Only same-outcome pair probabilities are used. The theorem
`agreement_symm` proves their symmetry directly; this does not assert
symmetry of an entire ordered two-site density matrix.

For a finite conditioning code `b : Ω → B`, a probability-vector reference
`u : B → Q → ℝ` with `u (b ω) = V₁(ω)`, and an independent fallback `f`,
define

```lean
fiberMass p b t := ∑ ω with b ω = t, p ω

conditionalMean p b v f t a :=
  if fiberMass p b t = 0 then f t a
  else (fiberMass p b t)⁻¹ * ∑ ω with b ω = t, p ω * v ω a
```

The main integration endpoint `empirical_bound_fiberMixture` proves

\[
\left\|P_{\rm selected}-
  \sum_{t\in B}\Pr[b=t]\,W_t^{\otimes r}\right\|_1
\le 2r\sqrt{q(2/\ell+4\delta)},
\qquad W_t=\mathbb E[V_2\mid b=t].
\]

The target is an actual finite mixture with actual `fiberMass` weights.
`fiberMass_isProb` proves that those weights are a probability vector.
`conditionalMean_isProb` proves that every `W_t` is a probability vector
when the input vectors and the fallback are probability vectors.

The source `selectedLaw` is defined as the literal average over all
`t : J → L` of the selected outcome law. Its normalization uses
`(card (J → L) : ℝ)⁻¹`. The exact identity
`productMixture_empirical_eq_selectedLaw` proves that this is precisely
`E[V₁ ⊗ ... ⊗ V_r]`. `selectedLaw_isProb` proves its normalization.

## Independent physical fallback

A first-block empirical frequency vector need not lie in the image of an
informationally complete quantum measurement. Thus it must not be forced
as the quantum state's probability vector on a zero-mass conditioning
fiber. The `_fallback` variants accept an independent fallback, allowing
the Born vector of any fixed genuine density matrix.

`weight_eq_zero_of_fiberMass_eq_zero` proves that every sample in a
zero-mass fiber has weight zero. Consequently:

- `expectation_conditionalMean_fallback` proves equality of every weighted
  statistic under any two choices of fallback;
- `productMixture_conditionalMean_fallback` proves equality of the actual
  mixtures of tensor powers under any two fallback choices.

The Jensen, squared-error, l1, and product-mixture bounds are all available
with the independent fallback. Their norm conclusions do not need a
probability hypothesis on that fallback because its values only affect
zero-weight terms. For an all-fiber ensemble of physical states, supply a
genuine probability fallback and use `conditionalMean_isProb` separately.

## Proof components

1. `weighted_sum_sq_le` and `expectation_l1_sq_le` prove the finite weighted
   Cauchy--Schwarz estimates from nonnegative weights.
2. `l1_productLaw_one_change` gives the exact l1 change caused by replacing
   one probability factor. Finite-set induction proves
   `l1_productLaw_le_sum` for all factors.
3. `conditionalMean_sq_le` derives the scalar Jensen bound by applying
   Cauchy--Schwarz to the defining fiber sum. The zero-mass case is handled
   explicitly. Summing fibers and coordinates proves
   `conditionalMean_l2_le_fallback`.
4. `conditionalMean_error_four_fallback` derives the factor-four squared
   error from Jensen and the squared triangle inequality.
   `conditionalMean_l1_le_fallback` then derives `2 * sqrt (q * e)`.
5. `empirical_inner` and `expectation_empirical_l2` expand the empirical
   square into actual pair-agreement probabilities. Repeated positions
   give the `2 / ell` term; the distinct-pair bounds give `4 * δ`.
6. Mixing and tensor telescoping produce the final actual-law estimate.

No conditional-error estimate, tensor telescoping conclusion, or final
distance inequality is supplied as a primitive assumption in the empirical
endpoints.

## Concrete conditioning labels

`FrequencyLabel out j₁` is the actual range of the first empirical vector.
Its finiteness follows from the finite domain `Ω`; there is no `Fintype ℝ`
instance. `empirical_conditionalMixture_bound_fallback` supplies a concrete
finite-frequency-image endpoint.

For quantum integration there is also a simpler valid choice: condition
on the full first-block outcome word `B := L → Q`. Set
`b ω t := out ω (j₁,t)` and let `u z` be the empirical vector of the word
`z`. Then `u (b ω) = V₁(ω)`, so the generic endpoint applies with exactly
the same constant. Conditional Jensen requires the reference vector to
be determined by the conditioning code; it does not require that the code
contain only the frequency. This choice permits direct conditioning by
the product POVM of the first block.

The classical estimate does not need `j₁ ≠ j₂`; the quantum construction
uses distinct blocks to ensure that the retained state belongs to factors
disjoint from the measured block.

## Verification and boundary

The complete module strictly compiled with the pinned repository toolchain
and `-DautoImplicit=false -DwarningAsError=true`. It contains no `sorry` and
declares no axioms. The finite probabilities, conditional means, empirical
vectors, and selected law are explicitly constructed.

The quantum instrument/conditional-state identification, tomography bound,
finite density nets, and Ramsey selection are owned by the other current
agents. This classical module does not claim those separate bridges or
the complete parallel-repetition theorem on its own.
