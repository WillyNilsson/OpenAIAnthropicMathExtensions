# Bell tensor-power interface

Willy Nilsson directed this continuation. ChatGPT implemented and checked the mathematical definitions and proofs in `Extensions/BellTensorPower.lean`. This component starts from the public reservation `18dfcd42d5cb0f91d569866c47cbf6f1f5ac98f0`, whose finite operational foundation is the verified PR21 source. The root integration receipt supplies the eventual exact combined source identity.

## Completed scope

The actual one-copy state is defined as `p • bitBell false + (1-p) • bitBell true`. Each `bitBell` is the literal half-scaled outer product of `|00⟩ ± |11⟩`; positivity and trace one are proved. The independent tensor construction takes products of the one-copy matrix entries on `Fin n → Bool × Bool`. Its zero-copy identity and explicit Kronecker recursion are proved. An explicit equivalence then regroups those indices into the Alice and Bob words.

`groupedTensor_eq_mixture` proves that this independently defined physical tensor is exactly the Bell-sign mixture of `productLaw p n`. It does not define the tensor as the desired mixture or assume the regrouping identity. The algebraic identity holds for all real `p` and all `n`; the physical positivity statements require `0 ≤ p ≤ 1`.

The product law uses `false` for plus and `true` for minus. It is nonnegative on the physical parameter interval, normalized, and exchangeable. Its plus-count distribution is exactly

\[
\binom nj p^j(1-p)^{n-j},
\]

including `p=0`, `p=1` and the zero-copy algebraic boundary. The exact Fourier budget is `(1 + |2p-1|)^n`.

The actual tensor target is now connected to the existing arbitrary-channel finite theorem by:

- `tensor_operational_error_iff`: exact feasibility at every specified trace-distance error;
- `tensor_operational_optimum`: attained classical and quantum minima, with a converse against every actual allowed channel;
- `tensor_operational_count_error_iff`: the explicit `n+1`-variable Krawtchouk program with the actual binomial target;
- `tensor_operational_zero_error_iff` and `coherence_operational_zero_error_iff`: the known exact-preparation threshold, with the manuscript's coherence parametrization included.

These operational statements require `n ≥ 1` and integer `M ≥ 1`, including the rank-one resource. They quantify over actual complex-linear CP/TP maps whose partial-transpose conjugates are completely positive. The distance is the existing literal Schatten trace distance. The finite objective retains off-support mass.

## Verification

The 27 public theorem statements passed `lake env lean -DwarningAsError=true Extensions/BellTensorPower.lean` and `lake build Extensions.BellTensorPower`. A separate generated audit imported the compiled module, printed all 27 types and checked their transitive axioms. Every audited declaration uses only `propext`, `Classical.choice` and `Quot.sound`. No placeholders, custom axioms or disabled proof checks were added.

The focused records are in the scratch verification directory `/workspace/scratch/f8e3ea10ccef/work/bell_tensor_checks/`: `TensorAudit.lean`, `type-axiom-audit.txt`, `source.json` and `verification.json`. The source SHA256 is `1830667eff8918be9966e8b343be95146e023244c18e349392f0a2869fa1e944`. The root must copy the selected actual records into the final evidence package and perform the combined fresh replay after integration; this focused component record does not claim that replay.

## Boundary

The former i.i.d. target-identification gap is closed. This component does not prove the normalized-law asymptotic rate equivalence, filtering limit, potential-theory curve, half-pair asymptotic identity or general strong converse. The rate specialist separately composes the actual tensor identity with its general rate theorem. The zero-error formula is established prior mathematics and is retained as a normalization benchmark.

No root import, registry, manuscript, publication record or specialist branch was edited by this component task. The subsequently assigned binomial smoothing dependency is recorded below.

## Binomial smoothing dependency

At the root coordinator's request, this component also implemented
`Extensions/BellMeanConstraint.lean`. Its `binomialHistogram p n` is
literally `BellCountCoupling.histogram (BellTensorPower.binomialMass p n)`
under the integer count embedding. Nonnegativity and mass one are proved,
together with the exact finite mean `n*p` and centered second moment
`n*p*(1-p)`.

The main new estimate is valid for every natural `n`, including zero,
and every `0 < p < 1`:

\[
 \operatorname{TV}(\operatorname{shift}_1\operatorname{Bin}(n,p),
                    \operatorname{Bin}(n,p))
 \le \frac{1}{2\sqrt{(n+1)p(1-p)}}.
\]

It is `Extensions.BellMeanConstraint.binomialHistogram_adjacentVariation_le`.
The proof uses the exact discrete derivative

\[
 (n+1)p(1-p)\,[b_n(k-1)-b_n(k)]
  = [k-(n+1)p]b_{n+1}(k),
\]

followed by weighted Cauchy--Schwarz and the proved binomial variance.
It requires neither a supplied total-variation bound nor Stirling or a
local-limit theorem. Integer-shift and window-radius corollaries are
included. The optional mode/largest-atom identification was deliberately
left outside the scope after this direct bound discharged the required
smoothing input.

All 27 public theorems in the new module passed strict compilation,
`lake build Extensions.BellMeanConstraint`, and a separate type/transitive
axiom audit. Only `propext`, `Classical.choice` and `Quot.sound` occur.
The source SHA256 is
`edf3265652c234e4ae401de5927d1194f08ab2c5708a46ded44f93fd4633a9ea`;
the actual audit SHA256 is
`88fb6cdd89beb92108a00245d55c4fad827e00661e5eedaca8c28401329b10d9`.
The focused records are in
`/workspace/scratch/f8e3ea10ccef/work/bell_mean_checks/`:
`MeanAudit.lean`, `type-axiom-audit.txt`, `source.json`, and
`verification.json`. The root integration still owns the combined fresh
replay and registration. The finite estimate does not by itself prove
the all-length filtering schedule or the equality of asymptotic costs.

## All-length forward mean constraint

The root subsequently assigned `Extensions/BellMeanSufficiency.lean`.
Its endpoint `mean_block_sufficient` proves the forward rate inequality
for every actual normalized nonnegative law `μ` on `m ≥ 1` signs with
exact plus-count mean `m*p`, where `0 < p < 1`:

\[
 \operatorname{fourierCost}(P_p^{\otimes N})
 \le \frac{\log B(\mu)}{m}.
\]

The target sequence is all lengths `N=n+1`. The left side is the actual
extended-real infimum of limsup rates of normalized laws whose total
variation from the product target tends to zero. No vanishing-error,
rate-overhead, or limit hypothesis is supplied to the endpoint.

The proof uses a qualitative schedule that is simpler than the separate
quantitative schedules in the manuscript. Fix an integer `a ≥ 2`, set
`q=N/a+1` using natural division, repeat the block
`k=(N-q)/m` times, and reserve `l=N-k*m` sites. Then
`q ≤ l < q+m`. Use filter power eight and window `W=√√N`.
The exact concentration theorem supplies a count atom within
`N*min(p,1-p)/(4a)` of the block mean, with mass at least
`1/(2(km+1))`. The actual finite filtering protocol supplies the law,
and the binomial smoothing estimate above controls its error.

All rounding, clipping margins, and limits are proved. The error is
bounded by the explicit function `errorEnvelope a p N`, which tends to
zero. The logarithmic Fourier rate is at most

\[
 \frac{\log B(\mu)}m + \frac{\log 2+2\pi}{a}
 +\frac{(m+1)\log2+2\pi+\log(2(N+1))}{N}.
\]

The last term tends to zero. Taking `a` to infinity in the cost inequality
removes the fixed accuracy overhead directly. This proves an all-length
infimum inequality without requiring a separate diagonal-sequence lemma.
The reverse mean correction, endpoint probabilities, and the final
cost equality remain owned by the root integration.

The module strictly compiles and builds. Its 27 public theorem types and
transitive axioms are recorded in
`/workspace/scratch/f8e3ea10ccef/work/bell_sufficiency_checks/` as
`SufficiencyAudit.lean`, `type-axiom-audit.txt`, `source.json`, and
`verification.json`. The source SHA256 is
`ae9ae5f9ab48326d520c8c342d4a52430c6ce3b8641832fa0f207140e4d91749`.
Every theorem's axiom set is a subset of
`{propext, Classical.choice, Quot.sound}`. The combined fresh replay is
still a root integration responsibility.

## Attainment and the manuscript's minimum notation

The final narrow dependency assigned to this component was
`Extensions/BellMeanAttainment.lean`. It proves that the exact-mean
probability fiber at every finite length is compact and nonempty for
`0 ≤ p ≤ 1`. The product sign law supplies a member, including at the
endpoint probabilities. The fiber is closed by continuity of mass and
the finite count observable, and is contained in the finite cube
`[0,1]^(Word m)`.

`exists_budget_minimizer` proves the literal Fourier minimum is attained:
there is an actual normalized law of mean `m*p` whose budget is no larger
than that of any other such law. `minimumBudget p m` is the real infimum
of these actual budgets, and `exists_minimumBudget` proves a law attains
it. `minimumBudget_ge_one` justifies applying the logarithm.

The semantic identities `meanCost_eq_iInf_minimumRate` and
`meanCost_eq_iInf_successor_minimumRate` prove that the root's flattened
`MeanBlock` infimum is exactly the infimum over positive finite lengths
of `log(minimumBudget p m)/m`. Thus the manuscript's `log(min B)`
expression and the formal `meanCost` have the same meaning, with actual
finite minimizers rather than a merely named infimum.

The top-level theorem `iid_quantumCost_eq_iInf_finite_minimum` composes
the full closed-interval operational mean-cost identity with this
attainment result. Its statement directly equates the actual
CP/TP/PPT channel cost for the literal tensor targets to the infimum of
`log(minimumBudget p (n+1))/(n+1)`, including `p=0,1`.

All 14 public theorems strictly compile, build, and pass their separate
type/transitive-axiom audit. Only the standard axioms occur. The source
SHA256 is
`3daec1adef6e402d11f8c221bd99dd7fd23a5a816c3152d4065fae159fe9b7da`.
The records are in
`/workspace/scratch/f8e3ea10ccef/work/bell_attainment_checks/` as
`AttainmentAudit.lean`, `type-axiom-audit.txt`, `source.json`, and
`verification.json`. No frozen predecessor module was changed.
