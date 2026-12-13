# Information tails, local interactions, and quantum-network reliability

**Research direction: Willy Nilsson. Mathematical development, proofs,
formalization, implementation and writing: ChatGPT.** 13 December 2026.

This extension answers four follow-up questions about the conditional
information-fluctuation theorem. It weakens its spectral hypothesis, proves
a sharp classical interaction bound, makes its large-system scaling explicit,
and connects the applicable estimates to operational reliability. It also
strengthens the seven-site finite-block converse and identifies two reasons
the fluctuation theorem cannot by itself settle that network's capacity.

**The unrestricted reliable seven-site capacity remains open in the interval
23/6 to 4 GHZ bits per copy.** No permanent unrestricted rate gap is claimed.

![Exact two-W reliability and the distinction between logarithmic and permanent losses](figures/reliability_and_scaling.png)

## Results at a glance

| Question | Result of this extension | Boundary |
|---|---|---|
| Can the hard spectral restriction be weakened? | Yes: actual positive information tails suffice. A sharp-leading moment estimate gives Q ≤ 2I + sqrt(M3 I). | A uniform moment/tail resource is still needed across growing systems. |
| Can physical interactions replace the full energy spread? | Yes, sharply for classical Gibbs models: Q ≤ kappa(2delta) I, with delta depending only on the crossing interaction. | Explicit fixed-dimension quantum Gibbs families violate any universal interaction-only linear coefficient. |
| Does the simplification survive repeated copies? | Independent variances and whole cut covariances add exactly; the single-copy coefficient and normalized model remain valid. | Adding helpers is a different limit; the current approximate reconstruction requires quantified scaling. |
| Does it predict operational reliability? | Existing pure-source helper theorem plus a checked three-coordinate calculator; recovery error budgets; finite-sample classical tests. | These do not imply a general noisy-network capacity formula. |
| Is the seven-site obstruction permanent? | Stronger finite-block converse, a precise heralding cost, and a method limitation. | Reliable rate still unresolved; nonzero-success asymptotic yield is already 4 by known SLOCC theory. |

## 1. A spectral-free, sharp-leading moment estimate

For a faithful finite quantum state, form its exponential conditional
reference T and the associated Nussbaum–Szkoła variable U. Let

\[
I=\mathbb EU,\quad Q=\mathbb EU^2,\quad
z=\mathbb Ee^{-U}\le1,\quad d=I+z-1,\quad M_p=\mathbb E(U_+)^p.
\]

For every p>2,

\[
Q\le2d+M_p^{1/(p-1)}d^{(p-2)/(p-1)}
\le2I+M_p^{1/(p-1)}I^{(p-2)/(p-1)}.
\]

The exponent and leading coefficient one are sharp, already for strictly
positive classical tables with their actual compatible marginals. For p=3,
the estimate is Q≤2I+sqrt(M3 I). Its centered variance consequence subtracts
I². No minimum eigenvalue is assumed in the finite-law theorem.

The general replacement is an actual-tail estimate

\[
Q\le\kappa(R)d+\mathbb E[U_+^2\mathbf1_{\{U>R\}}].
\]

The note also proves an exponential-tail modulus, gives energy hypotheses
that imply the required moments, and constructs bounded-energy sequences
where I tends to zero while Q stays nonzero or diverges. Ordinary entropy
continuity does not guarantee fluctuation continuity.

Read [the complete spectral and energy proofs](SPECTRAL_FREE_EXTENSION.md).
The finite-law squared-tail and p=3 moment bounds are proved in
[Lean](formal/FluctuationExtensions/Tails.lean). General p, sharpness and
the quantum matrix transfer remain written proofs.

## 2. A sharp local-interaction theorem, and a quantum separation

For a classical Gibbs law

\[
p(a,b,c)\propto e^{-\beta[H_{AB}(a,b)+H_{BC}(b,c)+W(a,b,c)]},
\]

put delta=|beta| sup_b osc_(a,c) W. Then

\[
Q\le\kappa(2\delta)I,\qquad
\kappa(x)=\frac{x^2}{x-1+e^{-x}}.
\]

The coefficient is sharp uniformly over dimensions. Arbitrary local
background fields and countably infinite, normalizable alphabets are
allowed. A more precise version uses conditional odds rectangles and
removes interaction terms that can be absorbed into the backgrounds.

For quantum states, even two qubits give a contrary result. Hold the
interaction g(|00><11|+|11><00|) fixed and increase the local excitation
energy L(n_A+n_C). At fixed positive temperature,

\[
V_L/I_L\sim4\log L\longrightarrow\infty.
\]

Every state is full rank. Thus the classical interaction-only linear
coefficient cannot be extended to arbitrary noncommuting quantum Gibbs
systems. The moment version remains available under its explicit hypotheses.

Read [the local-interaction proof, quantum counterexamples and scaling
results](LARGE_SYSTEMS_AND_LOCAL_INTERACTIONS.md).

## 2a. Thermal continuation: canonical control and energy conservation

The focused follow-up manuscript is [Sharp interaction bounds for ordinary and canonical information fluctuations](https://github.com/WillyNilsson/thermal-information-fluctuations). It supplies three complementary results:

- For arbitrary faithful bipartite quantum Gibbs states, the **canonical** mutual-information variance obeys the sharp interaction-only bound. This uses operator Jensen and the established BMV representation; no conservation assumption or bound on local energy widths is needed.
- If the state commutes with a faithful product reference, the same sharp coefficient controls **ordinary conditional-information** variance, including fully quantum conditioning systems. Exactly energy-conserving Gibbs interactions satisfy the hypothesis.
- Faithful **separable** two-qubit Gibbs states can have interaction, every fixed commutator order and every fixed imaginary-time-window norm tending to zero while ordinary V/I diverges and canonical V/I tends to two. Their absolute moments still vanish. Marginals stay fixed only within each fixed-background perturbation family.

Read the [canonical proof](CANONICAL_INTERACTION_BOUND.md), [conservation theorem and stronger obstruction](ENERGY_CONSERVATION_AND_OBSTRUCTION.md), and [cross-thread interface](RESEARCH_INTERFACE.md). These quantum results remain written proofs. The actual finite classical Gibbs theorem is now proved in [ClassicalInteraction.lean](formal/FluctuationExtensions/ClassicalInteraction.lean), including normalization and actual marginals; its sharpness limit remains written.

## 3. Large systems and operational reliability

For independent copies, I_n=nI, V_n=nV and C_n=nC for the entire cut
covariance. Applying a global width nb and losing a factor of n is avoidable.
Normalized fluctuations retain the single-copy estimate. For growing helper
count m, the existing explicit reconstruction gives sufficient conditions
m²d→0 for normalized omitted covariance and m³d→0 for maximum Gaussian
approximation error; no sharp threshold in m is claimed.

The [operational note](OPERATIONAL.md) supplies a reproducible bridge to
communication and observation. It independently reconstructs the existing
two-W helper example: the limiting success probability at its entropy
threshold is 0.0804306233, although each individual cut predicts one-half.
Its actual covariance has rank three. The new stability estimates provide
Gaussian error brackets, with the applicable logarithm units explicit.

Established recovery theorems give an unconditional verification-error
budget sqrt(1-exp(-I)), subject to the recovery operation's physical
location. For n copies this comparison alone deteriorates to
sqrt(1-exp(-nI)); it does not prove a capacity statement at fixed small I.
The classical testing calculation gives exact finite-sample error bounds
and checks them against an explicitly soluble binary model.

## 4. What changed for the seven-site problem

The [seven-site note](SEVEN_SITE_ASYMPTOTIC_BOUNDARY.md) gives three results.

1. Established Vrana–Christandl theory makes the asymptotic nonzero-success
   exact GHZ yield four. A converse that discards success probability and
   remains valid under arbitrary tensor restrictions cannot prove a strict
   reliable rate bound below four.
2. The all-seven-recipient route at output 4n-o(n) has success probability
   at most 2^(-7n+o(n)). This statement concerns that route; it is not a
   converse for every three-recipient protocol.
3. Retaining the exact polynomial coefficient norm and optimizing the
   terminal truncation strengthens the unrestricted finite-block fidelity
   bound. At 1,000 copies and a 4,000-GHZ-bit target, its upper bound improves
   from 0.763261 to 0.357170. The required deficit still scales as one-half
   log_2 n plus a constant.

The Bell-edge input has a flat spectrum on every cut support. All centered
cut-information vectors are therefore zero, including on every tensor
power. Cut fluctuation data alone cannot detect its remaining obstruction.
A permanent rate gap needs additional multiparty structure and a
probability-sensitive converse, or it must be refuted by a reliable protocol.

## Verification, attribution and scientific status

[VERIFICATION.md](VERIFICATION.md) records the exact formal scope, locked
toolchain, axiom audit, fresh kernel replay, numerical checks and source
hashes. The [claim registry](claims.json) distinguishes inherited results,
new deductions, Lean theorems and open questions. Complete written proofs
are included, along with a [snapshot of the baseline theorem](references/BASELINE.md)
and [its provenance](references/provenance.json).

Internal independent AI cross-reviews checked the moment sharpness family,
energy examples, interaction theorem, recovery scope, seven-site
probability bound and filter constants. No independent human review or
scientific acceptance is asserted. Close prior work already treats
likelihood tails, Bernstein comparisons and Hölder interpolation; the notes
cite it explicitly. The specific sharp constants, compatible-marginal
examples and applications require further priority assessment.

## Reproduce

From the repository root:

```sh
python3 -m pip install -r research/fluctuation-extensions/requirements.txt
python3 research/fluctuation-extensions/tools/verify.py
cd research/fluctuation-extensions/formal
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --fresh FluctuationExtensions
```

The numerical diagnostics are offline after dependencies are installed.
The first Lean build needs the pinned toolchain and Mathlib cache. Kernel
replay can take longer than compilation. The standalone library does not
change the repository's existing Extensions target.
