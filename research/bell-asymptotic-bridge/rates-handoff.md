# Asymptotic Fourier formulation: completed operational bridge

Willy Nilsson directed the research. ChatGPT developed the proof and Lean implementation below. This continues the finite Bell-formation theorem without changing either other specialist's proof scope.

## Completed statement

`Extensions/BellAsymptotic.lean` proves the manuscript's asymptotic Fourier formulation for arbitrary normalized target sign laws `P n : Word (n+1) → ℝ`, and then for the literal i.i.d. tensor-power targets in `BellTensorPower`.

`QuantumApproximation rho` contains an actual integer resource rank `M n ≥ 1` and an actual complex-linear map from matrices on `Fin (M n) × Fin (M n)` to matrices on `Word (n+1) × Word (n+1)`. Complete positivity, trace preservation on every input matrix and complete positivity of the actual partial-transpose conjugate are fields of the structure. Its convergence condition uses the literal matrix trace distance to the normalized maximally entangled resource output.

`FourierApproximation P` contains genuine nonnegative normalized sign laws, converging to `P` in finite total variation. Both rates are the **actual extended-real limsup** of natural logarithm divided by `n+1`. The extended-real codomain retains unbounded resource sequences correctly; it avoids a real-valued conditional-limsup convention silently assigning an arbitrary value to unbounded sequences.

The principal declarations are:

- `achievable_iff` and `achievable_sets_eq`: equality of the achievable upper-rate sets, for every normalized target sequence and every `R : EReal`.
- `asymptotic_fourier_cost`: equality of the infima of the actual limsup-value sets of all operational and Fourier approximations.
- `iid_achievable_iff` and `iid_asymptotic_fourier_cost`: the same statements for `BellTensorPower.groupedTensor p (n+1)`, for every `0 ≤ p ≤ 1`.
- `quantumCost_bounds`: the common cost is between zero and `log 2`; in particular it is finite for every normalized target sequence.

All names above have namespace prefix `Extensions.BellAsymptotic`.

## Actual proof connections

The quantum-to-classical construction measures each actual channel output in the Bell-sign projectors. `operational_born_feasible` and `operational_born_error_lower` derive the Fourier budget and complete finite-error bounds from the existing actual-channel representation and finite theorem. They do not accept those scalar bounds as additional premises.

The measured masses tend to one. The normalized law is `q / mass(q)` whenever the mass is positive; zero-mass terms use the normalized target itself. This handles every initial index without restricting the theorem to a tail. The module proves the exact inequality

\[
\operatorname{TV}(P,q/\operatorname{mass}(q))\le
\tfrac12\bigl(\sum_s|P(s)-q(s)|+1-\operatorname{mass}(q)\bigr).
\]

It also proves exact Fourier homogeneity and the bound `B(q/mass(q)) ≤ M/mass(q)`. Eventually the mass is at least one half, so the normalized budget is at most `2 M`. Its extra rate is at most `log 2/(n+1)`, which tends to zero. The actual extended-real limsup comparison covers finite and infinite original resource rates.

In the reverse direction, every normalized law has `B ≥ 1`. The integer rank `ceil B` is positive and at most `2 B`. The finite operational theorem supplies actual channels at every length with error at most the law's total variation. Integer rounding therefore has the same vanishing rate overhead. Both directions are implemented as constructions of approximation structures with proved rate inequalities.

The i.i.d. specialization imports `BellTensorPower.groupedTensor_eq_mixture`, whose target is defined independently from actual one-copy product entries and explicit tensor-factor regrouping. The resulting asymptotic corollary has no remaining tensor-power/sign-mixture identification premise.

## Verification snapshot

The reservation head observed during this component check was `18dfcd42d5cb0f91d569866c47cbf6f1f5ac98f0`. The new proof files were working-tree sources; that reservation commit alone does not contain or certify them. Root integration will bind the final checked inputs to their later public source commit.

- `BellAsymptotic.lean` SHA-256: `63ff93f4ef1d4ef20e8faa42f45435ec8e31d00d9d251287e8f5a9b9928485b9`.
- Imported `BellTensorPower.lean` SHA-256: `1830667eff8918be9966e8b343be95146e023244c18e349392f0a2869fa1e944`.
- Authored public theorem declarations in this module: **43**.
- `lake env lean -DwarningAsError=true Extensions/BellAsymptotic.lean`: exited zero, with no output.
- `lake build Extensions.BellAsymptotic`: exited zero; the new module compiled, and the dependency build reported success for 2,731 jobs. This is an incremental component build, not a claim that every dependency was rebuilt from source.
- A separate `lake env lean -DwarningAsError=true --stdin` import and principal-declaration audit exited zero. `achievable_iff`, `asymptotic_fourier_cost`, `iid_asymptotic_fourier_cost` and `quantumCost_bounds` each depend only on `propext`, `Classical.choice` and `Quot.sound`.

The root integrator still owns the combined source build, full declaration audit, fresh imported-environment replay, registry updates and exact public source binding. These component checks do not replace that gate.

## Scope that remains separate

This closes the operational asymptotic Fourier reduction and the i.i.d. tensor identification used by that reduction. It does not by itself prove the mean-to-product filtering theorem, the potential-theory extremal curve or its analytic strong converse. The completed reduction is an existing written corollary now formalized, rather than a new novelty claim. Independent human review and external submission remain separate from this formalization checkpoint.

## Finite filtering protocol added

`Extensions/BellFilteringProtocol.lean` now composes the actual Dirichlet filter, clipped independent reserve, coordinate concatenation, permutation average, binomial count estimates and operational preparation theorem. Its principal output `finite_iid_protocol` constructs a genuine normalized law `ν` on `Word (n+l)` for the literal product target. With `N=n+l` and actual normalizer `Z`, it proves

\[
\operatorname{TV}(P_N,\nu)\le
\frac{Np(1-p)}{d^2}
+\frac{(N/(qW))^{2r}}{Z}
+\frac{W}{2\sqrt{(N+1)p(1-p)}},
\qquad
B(\nu)\le \frac{e^{\pi rq/2}B(\mu)}{Z}\,2^l.
\]

The hypotheses remain concrete finite conditions: the source is a normalized law; `0<p<1`, `q>0`, `N>0`, `W>0`, `d>0`; the integer center is between zero and the source length; the safety margins satisfy `j0+d≤Np` and `Np+d≤j0+l`; and the actual normalizer is positive. `sourceFilterNormalizer_ge_plusMass` proves that this normalizer is at least the source's actual center-count probability. The concentration module can therefore discharge positivity with its selected center atom.

The reserve law is explicitly the pushforward of an independent target word to a canonical word with the clipped reserve count. `countHistogram_join_reserve` proves its exact concatenated count law. `countHistogram_average` proves count preservation by coordinate averaging, and `totalVariation_eq_count_tv` proves equality of full-sign and count total variation for exchangeable laws. The proof does not assume these count identities or a quantum error bound.

`prepare_law_at_ceiling` converts a proved law budget `K` into an actual CP, trace-preserving and completely PPT-preserving channel of integer resource rank `ceil K`, with `1≤ceil K≤2K`. `finite_iid_quantum` applies it to the full protocol and the actual grouped i.i.d. tensor target. Thus the finite operational bridge is complete; the all-length parameter choice and limit argument are a separate integration with `BellMeanSufficiency`.

Verification of this additional component:

- Source SHA-256: `4fae524ead45d9d4158dae9972571b8a7eabdd3e242159c8e21d18ad6d52f325`.
- 413 lines, **30 public theorem declarations**.
- `lake env lean -DwarningAsError=true Extensions/BellFilteringProtocol.lean`: exited zero, with no output.
- `lake build Extensions.BellFilteringProtocol`: exited zero, new module built in 3.7 seconds; 2,781 dependency jobs reported successful, mostly cached/replayed.
- A separate import and `#print axioms` audit of all 30 public declarations exited zero. Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The complete component source has no custom axioms, `sorry` or `admit`.

Root retains the combined audit and public source-binding responsibilities described above. This component used the extended reservation reported as `40ee12495bbe9c96a3e111dd332e5e33772dff3a`.
