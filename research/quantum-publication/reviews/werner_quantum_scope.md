# Finite Werner quantum bridge: completed formal scope

Prepared 14 December 2026. The new source is `lean_release/src/WernerQuantum.lean`. It imports the previously verified `WernerTwoCopy` and `Third` infrastructure without changing either file. It closes the finite physical interface identified in the earlier release: the scalar constraints and endpoint feasibility are now derived from concrete quantum matrices and normalized vectors.

## Principal results

`WernerQuantum.separable_twoColumn_optimum` proves the exact attained maximum

\[
\max_{\rho\in\mathrm{Sep}(A_1A_2:B_1B_2)}
\operatorname{Re}\operatorname{Tr}\!\left[
\rho\,(AI-BF)^{\otimes2}\right]
=\max\left\{A^2,\ A^2-\frac{2AB}{d}+B^2\right\}
\]

for real `A,B ≥ 0` and a finite index type of cardinality `d ≥ 2`. The tensor-product matrix is explicitly regrouped from column order to laboratory order. The theorem is an `IsGreatest` statement: it proves both the upper bound for every allowed state and existence of a normalized physical state attaining it. It does not merely prove a supremum bound or assume the swap-contraction inequalities.

`WernerQuantum.tilted_optimum` specializes the actual matrix to

\[
Y(u)=P_++e^uP_-,\qquad
P_\pm=(I\pm F)/2,
\]

and proves, for **every real** `u` and `d ≥ 2`, the exact attained value

\[
h(Y(u)^{\otimes2})=
\begin{cases}
1,&u\le0,\\[2pt]
\displaystyle\max\!\left\{
\left(\frac{1+e^u}{2}\right)^2,
1-c+ce^{2u}\right\},&u>0,
\end{cases}
\qquad c=\frac{d-1}{2d}.
\]

The companion theorem `tiltedScore_posSemidef` proves positivity of this concrete two-column matrix for every real tilt. The nonpositive branch proves the matrix order bound `tiltedScore u ≤ I` and constructs a state attaining one. The explicit `tilted_nonnegative_optimum` theorem covers `u = 0` as well. Half the logarithm of the maximum is the finite moment used by the manuscript; no asymptotic repetition statement is used in this module.

## Physical definitions and the completed bridge

The local two-column vector spaces have basis `D × D`. The definition `reshape` is an explicit equivalence between arbitrary complex amplitude vectors on that basis and complex matrices `D × D`; `reshape_normSq` proves that its squared Frobenius norm is precisely the squared vector norm. Thus no restriction to product vectors within a laboratory is introduced by the matrix notation.

For matrices `X,Y`, `productVector X Y` has amplitudes

\[
(X\otimes Y)_{(i,j),(k,l)}=X_{ij}Y_{kl}.
\]

`swapFirst` exchanges the laboratories' first-column registers; `swapSecond` exchanges their second-column registers. `permutationMatrix` turns these coordinate maps into actual complex matrices. The one-column score is `AI−BF`; `columnTensor` forms its literal Kronecker product and reindexes it to laboratory ordering. `expectation` is the real part of its complex vector quadratic form, not a scalar optimization surrogate.

The formal identities prove that the two single swaps have expectations

\[
f_1=\|X^*Y\|_F^2,
\qquad
f_2=\|(X^T)^*Y^T\|_F^2,
\]

and that the double swap has expectation

\[
r=|\operatorname{Tr}(X^*Y)|^2.
\]

The previously compiled complex trace inequality is then applied to these actual contractions. For unit local Frobenius norms the new module proves

\[
0\le r\le1,\qquad f_1\ge r/d,\qquad f_2\ge r/d.
\]

`score_expansion` derives the quantum expectation

\[
A^2\|X\|_F^2\|Y\|_F^2-AB(f_1+f_2)+B^2r
\]

from the tensor-product matrix. `score_upper` applies the older scalar lemma only after proving its physical hypotheses. Those hypotheses are no longer external assumptions in the finite quantum theorem.

Both endpoints are constructed explicitly:

- `productLetter i` is the coefficient matrix of `|i,i⟩`. Distinct letters at the two laboratories are normalized and have score `A²`.
- `maximallyEntangled` is the coefficient matrix of `d^(−1/2) Σᵢ |i,i⟩`. Its norm is proved to be one, its overlap with itself is one, and both marginal contractions are exactly `1/d`.
- Identical product letters have score `(A−B)²`, supplying the value one in the nonpositive-tilt branch.

These are vectors in the local two-column Hilbert spaces, not abstract feasible scalar triples.

## Mixed separable states

`pureDensity v` is the matrix `|v⟩⟨v|`. The module proves its positive semidefiniteness, its trace formula, and the identity between its matrix trace pairing and the vector expectation.

`productPureStates` consists of normalized pure product density matrices across `A₁A₂ : B₁B₂`. `separableStates` is their real convex hull, the usual finite-dimensional separable set expressed directly in matrices. Local vectors may be arbitrarily entangled across their own two columns. The definition includes arbitrary finite convex mixtures; it does not restrict to a particular decomposition length or to real vectors.

`separableStates_density` proves that every member is positive semidefinite with unit trace. `traceFunctional` is a real-linear map. Its linearity extends the pure-product upper bound to the entire convex hull, and the pure endpoint constructions remain members of that hull. This proves the exact mixed-state optimization, not merely the pure-product version.

## Antisymmetric specialization

`antisymmetric_twoColumn_optimum` proves the exact attained value

\[
h(P_-^{\otimes2})=\frac{d-1}{2d},\qquad d\ge2.
\]

This is the finite endpoint already attributed to prior work in the manuscript. Its inclusion here is a formal specialization of the completed quantum bridge, not a new priority claim.

## Verification and trust boundary

The frozen source compiled successfully with **Lean 4.33.1**, Mathlib revision **`0df444a360eaa60ab8c11dca51a86af692955474`**, and both `autoImplicit=false` and warnings treated as errors.

An exhaustive module-ownership axiom audit inspected **125 declarations**, including **99 theorem constants** after generated equations and auxiliary proofs are counted. Only `propext`, `Classical.choice`, and `Quot.sound` occurred in their transitive axiom dependencies. The source contains **52 exported named theorems** and **17 private named helper theorems**, for **69 explicit named theorem declarations**. These are counts of proof structure, not counts of independent scientific results.

A focused `leanchecker WernerQuantum` replay passed. It rechecks the new module using the existing imported environment; this focused run did not request `--fresh` for all Mathlib imports. The parent repository release must still perform its combined compilation, complete axiom audit, and fresh imported-declaration replay after the namespace/import port. No claim is made that this port has already passed those gates.

Evidence files are:

- `werner_quantum_verification.json`: exact commands, outputs, source hash, exit codes, and timings.
- `lean_release/logs/WernerQuantum_verification.txt`: human-readable compilation, full owned-declaration audit, and focused kernel log.
- `werner_quantum_audit.lean`: the independently invoked ownership-based audit script.
- `werner_quantum_registry.json`: every exported theorem, separated into two principal results and helper groups, with all counts and the source hash.

The source was frozen before those checks. No previous proof source, shared `ReleaseAudit`, Lake configuration, verifier, or release metadata was edited by this task.

## Repository integration

The new module must be compiled after `WernerTwoCopy`. In the scratch project the required import is `import WernerQuantum`, and its complete ownership audit needs the module-array entry `` `WernerQuantum ``. The only added Mathlib import beyond the previous matrix and square-root infrastructure is `Mathlib.Analysis.Convex.Hull`.

The public repository's namespace and module naming convention is being applied by the parent agent. The machine-readable registry preserves the current scratch names so that the prefix can be changed consistently. Register all 52 exported theorem names, with `separable_twoColumn_optimum` and `tilted_optimum` as the principal finite results. The 17 private implementation lemmas are covered by the ownership audit and are separately listed in the registry.

## Remaining mathematical and formal scope

There is no remaining matrix-reshaping, swap-contraction, scalar-feasibility, endpoint-realization, or finite-convex-mixture gap in the stated two-column optimization.

This module does **not** prove the universal positive-operator tensor theorem, the all-copy repetition formula, the statistical variational argument, the Werner regularized relative-entropy curve, the CEMI consequences, a local-twirling channel construction, or any asymptotic operational rate. Those remain separate statements and proof obligations in the overall project. The fact that the finite two-copy optimization is now complete does not supply their additional hypotheses or limiting arguments.
