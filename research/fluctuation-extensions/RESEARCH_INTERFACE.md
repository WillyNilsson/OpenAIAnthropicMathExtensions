# Research interface audit: general information theory, conditional fluctuations, and thermal consequences

13 December 2026. Read-only audit by the thermal-consequences thread. The base source comparison was frozen at 22:26:42 UTC; the canonical interaction theorem below was developed afterward. Other research checkouts are active, so this report certifies its stated source snapshot and evidence scope.

## 1. Main finding

The three projects fit together, but their reference operators and variances must be kept distinct. The broad theory supplies actual-matrix spectral and canonical tools. The conditional project supplies the actual-marginal exponential reference and cut-vector interpretation. The thermal project identifies which physical interaction assumptions replace a full-state condition number.

A useful positive result emerged from the comparison:

\[
\boxed{V_{\rm can}(A:C)_\rho
\le\kappa(2\beta\operatorname{osc}W)\,I(A:C)_\rho-I(A:C)_\rho^2}
\]
for every faithful finite-dimensional Gibbs state of \(H_A+H_C+W\), with arbitrary local backgrounds and no commutation assumption. Its coefficient is sharp uniformly over dimensions. The complete proof is in [CANONICAL_INTERACTION_BOUND.md](CANONICAL_INTERACTION_BOUND.md). It combines a marginal operator-Jensen inequality with the main project's written BMV transfer.

The fixed-interaction two-qubit counterexample still disproves the corresponding **ordinary** variance bound. The useful physical separation is therefore ordinary versus canonical variance in general quantum systems; classical systems make the two coincide. Exact energy conservation gives a separate positive ordinary-variance result, including full quantum conditional information.

| Setting | Physical or mathematical assumption | Controlled quantity | Current proof status |
|---|---|---|---|
| Classical CMI | Bounded conditional cross ratios, or \(H_{AB}+H_{BC}+W\) with bounded cross-separator interaction width | Ordinary \(Q\le\kappa(2\delta)I\) | Complete written theorem; scalar foundations separately formal |
| Quantum MI | \(H_A+H_C+W\), \(\delta=\beta\operatorname{osc}W\); arbitrary local fields | Canonical \(Q_{\rm can}\le\kappa(2\delta)I\) | New complete written bridge; BMV is external and not formalized |
| CMI with classical \(B\), quantum endpoints | Blockwise product background and a uniform interaction width | Canonical \(Q_{\rm can}\le\kappa(2\delta)I\) | Complete blockwise consequence, retaining between-block mean fluctuations |
| Full quantum CMI | Product reference \(\tau\) commuting with \(\rho\); Gibbs sufficient condition \([H_A+H_B+H_C,W]=0\) | Ordinary \(Q\le\kappa(2\delta)I\), all positive Petz orders | Complete written common-sector proof, independently checked here |
| General quantum MI with ordinary variance | Fixed interaction width alone | No finite uniform \(V/I\) coefficient | Explicit faithful two-qubit counterexample; complete written asymptotics |
| Full quantum CMI without conservation | Arbitrary product backgrounds and bounded \(W\) | No canonical interaction-only theorem established in this audit | Open under the present argument |

Here \(\delta\) is the stated interaction resource, not the global log-condition number. At \(\delta=0\), the canonical theorem's product-reference hypothesis forces zero MI.

## 2. Source snapshots and evidence interpretation

The machine-readable [interface_snapshot.json](interface_snapshot.json) contains all inspected file hashes, repository status, selected exact compiled statements, and observed conditional compiled artifacts.

| Project | Source root | Snapshot revision |
|---|---|---|
| Main theory | /workspace/scratch/4ddddc2177e3/info-unification | HEAD 4cb0616db9d500020841ab89451e22ef26654725, with active working changes |
| Conditional theory | /workspace/scratch/283de2e24e81/global-information | HEAD 612f037c56b35f3f3ff63a318060444acd8fb944; the entire entropy-fluctuation-rigidity research directory is untracked |
| Thermal/extensions baseline | /workspace/scratch/7b4e8a269fef/research | HEAD 4463352f185d6167818df6046768e1d4ae4a8716; new classical-interaction Lean source untracked at snapshot |

An untracked research directory is not bound to its parent checkout's commit. Its file hashes, rather than HEAD, identify the audited mathematical content.

The main project's saved hosted receipt names **e5900af18b338b9b95fa8eee762286a640919f43**, not the latest dirty checkout. It reports strict Lean compilation, an audit of recursive axioms, fresh kernel replay, source-hash matching, and numerical checks. The compiled theorem catalogue and matching individual source hashes support the specific formal statements listed below. No new large build or replay was run for this audit.

The saved receipt's standard allowed axioms are Classical.choice, Quot.sound, and propext. Its claim-reference validation explicitly does not certify semantic equivalence, novelty, or written arguments. Its headline theorem counts do not replace checking a theorem's statement and hypotheses.

At the frozen comparison, lakefile.toml, the umbrella InformationUnification.lean, tools/check-lean.sh, and claims.json differed from the saved input receipt. Fresh modules such as LocalChannel, QuantumClassical, CapacityJensen, and FrontierDilution were not automatically covered by older evidence. Previously audited, unchanged theorem modules retain their narrower evidence.

The conditional README and manuscript abstract still describe only the initial scalar and powerset formalization. Their newer CLAIMS.json and Lean source files describe substantially more. However, the umbrella still imports only SharpScalar and ApproximateValuation; AuditAll imports that umbrella; the saved audit-smoke log concerns that initial subset. The snapshot found some later compiled modules but no compiled ConditionalTraceMass, ConditionalInformation, ConditionalVectors, or GaussianCoupling module at the observed build paths. Thus the defensible status is:

> Expanded actual-state formal source is present; matching integrated build, complete audit, and replay evidence for that expansion was not established by this read-only audit.

This is an evidence boundary, not a claim that the source cannot compile. The other thread may complete or publish further evidence after this snapshot.

## 3. A common notation contract

Use the following distinctions in shared prose and theorem registries.

| Symbol | Meaning | Important boundary |
|---|---|---|
| \(D\) | \(D(\rho\Vert\sigma)\) for normalized arbitrary states | It equals MI only when \(\sigma\) is the actual marginal product |
| \(I\) | Actual MI or CMI, explicitly specified | The task and conditioning system must be stated |
| \(Q_{\rm ord}\) | \(\operatorname{Tr}\rho K^2=V_{\rm ord}+I^2\) | The conditional and thermal notes currently call this \(Q\) |
| \(Q_{\rm can}\) | \(\int_0^1\operatorname{Tr}\rho^tK\rho^{1-t}K\,dt\) | Its centered form is canonical/BKM variance |
| \(J_{\rm skew}\) | \(V_{\rm ord}-V_{\rm can}\ge0\) | The main physical manuscript currently calls this \(Q\), causing a collision |
| \(B\) or \(b_\rho\) | \(\operatorname{osc}\log\rho\) | A global background spectral resource |
| \(\Delta\) | \(\operatorname{osc}(\log\rho-\log\sigma)\) | A two-sided contrast; it can grow despite fixed physical interaction |
| \(\delta\) | \(\operatorname{osc}(\log\rho-\log\tau_{\rm product})\) | For specified Gibbs decomposition, \(\delta=\beta\operatorname{osc}W\) |
| \(M\) | \(\lambda_{\max}(\log\rho-\log\sigma)\) | A one-sided contrast sufficient for the written canonical transfer |
| \(z\) | \(\operatorname{Tr}T\) for the actual exponential conditional reference | Generally \(0<z\le1\), not necessarily one |

All present thermal formulas use natural logarithms. A variance rescales quadratically and a mean linearly when changing the log base, so the ratio also changes scale.

## 4. Exact theorem mapping

The main project paths below are relative to its research/information-unification directory. The named compiled statements were read from evidence/theorems.json, rather than inferred from prose or theorem counts.

| Source/declaration | Actual assumptions and conclusion | Reuse and scope |
|---|---|---|
| lean/InformationUnification/Quantum.lean; Quantum.faithful_state_variance_bound | Faithful normalized \(\rho,\sigma\); \(\log\rho\in[a,a+B]\); \(\log\rho-\log\sigma\le M\mathbf1\). Gives \(V\le\kappa(B+M)D-D^2\). | Audited actual matrices. Supplies a safe ordinary-variance correction retaining background width. |
| Oscillation.faithful_state_variance_bound | Same normalized faithful pair and background interval, with actual log-contrast oscillation at most \(\Delta\). Gives \(V\le\kappa(B+\Delta)D-D^2\). | Audited. The interaction width is not automatically \(\Delta\). |
| Canonical.form_eq_spectral | Actual faithful matrix and Hermitian observable. Canonical quadratic form equals the logarithmic-mean spectral sum. | Audited. Directly yields the two-qubit decomposition in the new canonical note. |
| Canonical.relativeVariance_bounds | Faithful trace-one \(\rho\), explicit log-spectrum interval of width \(B\ge0\). Gives \(c(B)V\le V_{\rm can}\le V\), \(c(B)=2\tanh(B/2)/B\). | Audited actual covariance comparison. It does not itself control canonical variance by relative entropy. |
| QubitNoGo.complex_state_variance_ratio_unbounded | For every fixed \(a>0\) and every \(R\), actual faithful normalized complex 2-by-2 states have log-contrast spectrum \(\{-a,a\}\), \(D>0\), and \(V/D>R\). | Audited. The two states are freely selected; the second is not required to be actual marginals of the first. |
| LocalCanonical.state_local_canonical_bound | Faithful normalized pair, background width \(B\), contrast at most \(\eta\ge0\), and \(\eta e^{B+\eta}<1\). Gives \((1-\eta e^{B+\eta})(V_{\rm can}+D^2)\le2D\). | Audited perturbative result. Its smallness hypothesis cannot be omitted when local fields grow. |
| LocalEndpoint.exact_local_coefficient_nonnegative | \(B\ge0\); quantifies the best uniform small-contrast coefficient. | Audited coefficient \(2/c(B)\); local contrast limit, not a fixed-interaction thermal theorem. |
| Channel.logarithm_average_lower | Actual positive matrices, finite nonnegative normalized weights. Operator log of their mixture dominates the mixture of logs. | Audited Jensen ingredient reusable in a future formal proof of the new marginal lemma; compression Jensen is additionally needed. |
| MAIN_RESULT.md, section 4.1 | Normalized faithful pair; BMV represents the trace-exponential family. Gives \(Q_{\rm can}\le\kappa(M)D\). | Complete written argument, external Stahl dependency; not part of the inspected finite-contrast formal certification. |

The broad theory's capacity and testing results concern specified ensembles, hypothesis tests, and resource constraints. They do not automatically supply a thermal preparation protocol or a multi-recipient network coding theorem.

### Conditional source mapping

Paths are relative to research/entropy-fluctuation-rigidity/formal/EntropyFluctuation.

- ConditionalTraceMass.lean proves the actual exponential reference trace bound from faithfulness and unit trace of the original tripartite state. Its statement does **not** assume the trace bound as an unexplained premise. The proof uses actual partial traces, data processing, and unnormalized Klein.
- ConditionalInformation.lean states conditional_second_moment_spectral and conditional_variance_spectral with only the original matrix's positivity and normalization, using its actual logConditionWidth internally. It also includes positive Petz orders and the zero-width endpoint.
- ConditionalVectors.lean connects the actual marginal-log vector defect to the ordinary CMI variance. This is the key bridge by which a stronger fluctuation hypothesis would improve a cut model.
- Sharpness.lean connects the growing classical tables to actual finite quantum states and the claimed coefficient. The source sharpness mechanism is reusable for the thermal theorem; source-level formal presence must still be separated from a matching integrated audit.
- LatticeStability.lean, CovarianceTail.lean, and GaussianCoupling.lean cover distinct deterministic reconstruction, actual eigenvalue-tail, and Gaussian-coupling statements. A Gaussian approximation theorem for a physical LOCC task is a further operational claim, not implicit in these declarations.

The conditional manuscript's main inequality is
\[
Q_{\rm ord}\le\kappa(2b_\rho)(I+z-1)\le\kappa(2b_\rho)I.
\]
Its improved factor \(2b_\rho\) uses genuine marginals; treating the reference as an arbitrary unrelated operator loses that resource step.

## 5. Safe transfer between normalized and conditional references

For the actual conditional reference
\[
T=\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B),\qquad z=\operatorname{Tr}T,
\]
set \(\sigma=T/z\). Then exactly
\[
\log\rho-\log\sigma=K+\log z\,\mathbf1,\qquad
D(\rho\Vert\sigma)=I+\log z.
\]
Both centered variances and the log-contrast oscillation are unchanged. The one-sided upper eigenvalue is shifted by \(\log z\).

This permits careful use of normalized pair theorems. Replacing their \(D\) by \(I\) without tracking \(z\) is not an identity. A Gibbs reference chosen for a laboratory Hamiltonian is generally different from this actual state-dependent conditional reference. In the bipartite actual-marginal case \(z=1\).

## 6. What the thermal no-go does, and why there is no contradiction

For
\[
H_L=L(n_A+n_C)+g(|00\rangle\langle11|+|11\rangle\langle00|),
\]
with fixed \(\beta,g>0\), every Gibbs state is faithful and the direct interaction width is \(2g\). With
\(\lambda=(1-L/\sqrt{L^2+g^2})/2\),
\[
I\sim2\lambda\log(1/\lambda),\qquad
V_{\rm ord}\sim4\lambda\log^2(1/\lambda),\qquad
V_{\rm ord}/I\sim4\log L.
\]
This concerns the **actual marginal product**, so it adds a physical realization beyond the main arbitrary-pair no-go.

The main background parameter is \(B=2\beta\sqrt{L^2+g^2}\), and the actual two-sided contrast satisfies \(\Delta\sim2\beta L\). Neither remains fixed. Meanwhile the new marginal lemma bounds the *upper* spectrum of \(K\) by \(2\beta\operatorname{osc}W\), enough for the canonical BMV argument.

The exact energy-basis calculation gives
\[
V_{\rm ord}=v_{\rm diag}+v_{\rm off},\qquad
V_{\rm can}=v_{\rm diag}
+\frac{\tanh(\beta r)}{\beta r}
v_{\rm off},
\]
where \(r=\sqrt{L^2+g^2}\); the complete, typeset formula and explicit \(v_{\rm diag},v_{\rm off}\) are in the canonical note. In particular,
\[
V_{\rm can}/V_{\rm ord}\sim1/(\beta L),\qquad
V_{\rm can}/I\sim4\log L/(\beta L)\to0.
\]
Thus the example supports the canonical theorem while refuting the ordinary analogue.

Both \(I\) and \(V_{\rm ord}\) tend to zero. A diverging ratio does not contradict a thermal area bound on mean mutual information, or a fixed-dimensional absolute variance bound. Likewise, a small mean local energy in this changing-Hamiltonian family does not give a fixed-spectrum energy constraint.

## 7. Primary-source overlap and limits of the novelty search

| Source inspected | Closest established content | Implication for positioning |
|---|---|---|
| Hansen–Pedersen, *Jensen's Operator Inequality* (2003), [primary paper](https://arxiv.org/abs/math/0204049) | General operator Jensen and compression machinery | The new marginal step is a concrete specialization of established operator inequalities. |
| Stahl, *Proof of the BMV Conjecture* (2013), [primary paper](https://arxiv.org/abs/1107.4875) | Positive bounded-support representation for the matrix trace exponential | External foundation of the written canonical transfer; no claim to a new classicalization principle. |
| Ramakrishnan–Tomamichel–Berta, *Moderate deviation expansion for fully quantum tasks* (2023), [primary paper](https://arxiv.org/pdf/2112.07167), Lemma IV.2 and B.6 | Pure-state \(V(A:C)=4V(A)\); an absolute finite-dimensional MI variance bound | For binary Schmidt weight \(\lambda\), the known identity already implies \(V/I\sim2\log(1/\lambda)\). The faithful fixed-interaction Gibbs realization is the narrower statement to compare. |
| Lagmago Kamta–Starace, *Anisotropy and Magnetic Field Effects on the Entanglement of a Two Qubit Heisenberg XY Chain* (2002), [author-hosted abstract](https://digitalcommons.unl.edu/physicsstarace/83/) | Thermal entanglement at arbitrary finite temperature by adjusting a field in an anisotropic two-qubit model | Strong-field thermal entanglement is established. Only its abstract was independently inspected; no claim about exact theorem overlap from the inaccessible full text. |
| Wolf–Verstraete–Hastings–Cirac, *Area laws in quantum systems: mutual information and correlations* (2008), [primary paper](https://arxiv.org/abs/0704.3906), equation (3) | Mean MI bounded by boundary interaction energy through free-energy minimization | Different from a bound on information fluctuations divided by MI; consistent with the counterexample. |
| Lambert–Sørensen, *From Classical to Quantum Information Geometry* (2023), [primary paper](https://arxiv.org/pdf/2302.13515), Appendix B.1 | Explicit qubit ordinary and thermal/canonical variance formulas | The transverse \(\tanh x/x\) suppression and coherence interpretation are established. |
| Scandi–Miller–Anders–Perarnau-Llobet, *Quantum work statistics close to equilibrium* (2020), [primary abstract](https://arxiv.org/abs/1911.04306) | Coherent/noncoherent fluctuation corrections and work statistics | The existence of quantum coherence corrections is not the proposed new content. |
| Rey-Bellet, *Quantum Robustness via Sandwiched Rényi Divergences* (Nov. 2026), [primary indexed abstract](https://arxiv.org/abs/2611.12738) | BMV classicalization at order one and reduced canonical variance in quantum robustness | Especially close toolkit. This audit independently retrieved the indexed primary abstract; full-paper proposition numbers are recorded in the main project's PRIOR_ART_UPDATE.md and were not independently reopened here. |

Focused searches combined “canonical variance,” “Kubo–Mori,” “mutual information,” “Gibbs,” and “interaction,” and separately inspected the primary sources above. They did not establish an existing exact sharp interaction-only actual-marginal canonical bound. That outcome is **not evidence of priority**. A human literature review should check the marginal logarithm inequality, information-geometric variance bounds, and thermal Hamiltonians of mean force before making a novelty claim.

## 8. Concrete integration recommendations

1. **Use the canonical interaction theorem as the positive physical statement.** Place its one-sided marginal lemma before the BMV transfer. State the two-qubit ordinary-variance obstruction beside it, with the exact canonical decomposition. This yields a coherent theorem/counterexample pair.
2. **Keep the energy-conserving CMI theorem separate.** Its NS sector argument proves an ordinary second-moment bound and positive Petz orders for full quantum \(B\). The canonical theorem has weaker commutation assumptions but currently covers MI and classical conditioning. Neither subsumes the other's full scope.
3. **Reuse the broad theory's actual-matrix modules.** Canonical, Channel, and normalized spectral-pair theorems are concrete dependencies. The standalone new physical theorem should list BMV as a written external dependency; a generic statement that “the theory is Lean verified” would overstate this.
4. **Give the conditional project the new hypotheses as plug-in estimates.** Classical cross-ratio control, exact-conservation NS support, and positive NS-moment assumptions can replace its global spectral coefficient when their own assumptions hold. Canonical covariance alone does not bound its ordinary vector defect without a coherence/background correction.
5. **Use a shared symbol table and assumption registry.** In particular distinguish raw \(Q_{\rm ord}\) from skew deficit \(J_{\rm skew}\), normalized \(\sigma\) from subnormalized \(T\), MI from full CMI, ordinary from canonical variance, and log-contrast width from physical interaction width.
6. **Tie formal status to artifacts.** Import each claimed new module in the audited umbrella and collect compiled statements, recursive axioms, and a source-hashed replay receipt before upgrading a source-present claim. Do not copy the main project's aggregate statement count as the thermal theorem's verification status.
7. **Keep the operational boundaries.** These inequalities are mathematical statements about equilibrium information observables. They do not by themselves prove a coding theorem, thermal preparation cost, or a permanent unrestricted seven-site network rate gap.

The main theory can reuse the new actual-marginal Jensen bound and the faithful thermal realization in its physical resource discussion. The conditional project can reuse the exact-conservation result and the classical-conditioning canonical corollary. The thermal project can reuse the verified spectral/canonical matrix foundation and its documented prior-art limits.

## 9. Selected source hashes

Full records, including selected compiled statements and all observed working-tree statuses, are in interface_snapshot.json. The following SHA-256 values bind the principal texts and reusable foundations at the frozen comparison.

### Main

- research/information-unification/MAIN_RESULT.md
  SHA-256: 8be0fdc16ff4043be32c95e9787c8d8bb5bde9a9e44933bb101e30b9c204d7a3.

- research/information-unification/lean/InformationUnification/Quantum.lean
  SHA-256: fc16feed5a35028e2c01e7023864595d9245555ca05c96d3930d76efe5b4c936.

- research/information-unification/lean/InformationUnification/Canonical.lean
  SHA-256: df85bcabbed43ef376805cad8041c5ec9c249c40975b94fd046e4f69230ed4d8.

- research/information-unification/lean/InformationUnification/QubitNoGo.lean
  SHA-256: 99b804d3b30b5381dce54edcfc680ecf36e1877cf5537f5eb208d233bc7e5af4.

- research/information-unification/lean/InformationUnification/LocalCanonical.lean
  SHA-256: fa54ccd77e76acc9c84ee0554eabb31544e6da121bd4fc20c466165dfbf3795e.

- research/information-unification/evidence/hosted-ci-receipt.json
  SHA-256: ef93eed0684ad3b3fa209104b388f31892f5810c094835d32db69fa16b24b991.

- research/information-unification/evidence/theorems.json
  SHA-256: b9494133fdaeadee5552d332e167aaf1ac4d65855f3775ab2b25de88494ceaad.

### Conditional

- research/entropy-fluctuation-rigidity/MANUSCRIPT.md
  SHA-256: 58830f784cc457d087145a44396b006ded7ff498b889b34749195402932278a3.

- research/entropy-fluctuation-rigidity/formal/CLAIMS.json
  SHA-256: 9141e279361a3cdab7de444884b4288e8d426076a7bab549e411a7509e5bed82.

- research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/ConditionalTraceMass.lean
  SHA-256: b8b6ec3d0e9e27e9ab9c58d7f6d89f55585f605f691497d7090a4e1cb314a026.

- research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/ConditionalInformation.lean
  SHA-256: 7ce953dd026ce01ed5faf511db844bb15f21ecc69fa9d6ceb2603702d1345e59.

- research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/ConditionalVectors.lean
  SHA-256: f55f5f934d1bceb9d9dd96d3126a47868c336160fff0d0a20d2f0982062bf9a8.

### Extension

- research/fluctuation-extensions/LARGE_SYSTEMS_AND_LOCAL_INTERACTIONS.md
  SHA-256: a1a3b610d7bab4983a2ecb909ce8f1efc5e07df398e33ae1baccc7e375d7a5a0.

- research/fluctuation-extensions/SPECTRAL_FREE_EXTENSION.md
  SHA-256: f238abb8bab43e4d4f7ee91bc5355e8b33e1b6b6dc7b67263df8314351cbfa4a.

- research/fluctuation-extensions/VERIFICATION.md
  SHA-256: cea35aafba8d09b9fbf4ad73dac80be0f53ad544b0ec6dbc567f597ba176da99.

- research/fluctuation-extensions/formal/FluctuationExtensions/Tails.lean
  SHA-256: 684ce510b056531a75d4ce903cf897c6110c108c3a311c20d2690dff3c862cc0.

## 10. Scope of this audit

No files in the main or conditional research checkout were modified. No large build was rerun, no remote repository was changed, and no authentication material was used. Saved evidence and actual source statements were inspected; selected literature was retrieved from primary sources. The new canonical proof was cross-reviewed by the parent and large-systems analyses. New work after this frozen snapshot requires its own source and evidence update.
