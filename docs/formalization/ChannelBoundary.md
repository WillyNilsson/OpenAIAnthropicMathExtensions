# General finite-channel optimality

Source: `Extensions/ChannelBoundary.lean`.

Research direction and orchestration: Willy Nilsson. Mathematical formalization: OpenAI ChatGPT. These are formalizations of standard finite-channel facts and the missing support interface in the existing manuscripts.

## Exact results

- `Extensions.ChannelBoundary.optimal_output_support`: at an actual maximizing prior, an output coordinate has positive mass if and only if some channel row charges it.
- `Extensions.ChannelBoundary.optimality`: for an arbitrary finite stochastic channel, every row divergence from the maximizing output is at most actual capacity. A prior is optimal exactly when it gives that output and uses only equality rows.
- `Extensions.ChannelBoundary.channel_certificate`: existence and uniqueness of the output law with this complete certificate. Existence of an input maximum is imported from `CapacityZero.capacity_attained` and applied to the actual finite-channel definitions.

Input and output alphabets are finite; the existence theorem assumes both are nonempty. Every row is an actual probability distribution. Transition entries may vanish, maximizing priors may have zero coordinates, and output columns may be identically unused. Input uniqueness is neither assumed nor concluded. Information uses natural logarithms.

## Why a reachable column cannot be missed

Let `p` be optimal, `q=pW`, and suppose `q(y)=0` while one row has `v=W(x,y)>0`. The row is stochastic, so `v≤1`; actual capacity `C` is nonnegative. Put

\[
 t=\exp(-(C+2)/v),\qquad p_t=(1-t)p+t\delta_x,\qquad q_t=p_tW.
\]

Both coefficients are positive and `p_t` is an actual probability prior. At the selected coordinate, `q_t(y)=tv`. The coordinatewise nonnegative KL correction gives

\[
 D(W_x\Vert q_t)\ge v\log(1/t)-v+tv=C+2-v+tv>C.
\]

The supported change-of-output identity gives

\[
 I(p_t,W)=(1-t)C+(1-t)D(q\Vert q_t)+tD(W_x\Vert q_t)>C,
\]

contradicting the definition of actual capacity. All required support containments are proved; no derivative at a zero mass or asymptotic remainder is assumed.

The remaining argument restricts to the finite subtype of reachable columns. It proves preservation of row normalization, information, capacity and row divergences, applies `ChannelOptimality.optimality_of_positive_output`, and transports the result back to the original alphabet. Unused columns have value zero for every output prior.

## Manuscript correspondence and remaining scope

This completes the general finite-channel analytic lemma in `notes/laws.tex` (the output at capacity), beyond the earlier strictly positive subclass. It supplies the common-output/active-row interface needed for the likelihood-polytope converse. It does not assert rationality of the optimal output of every rational channel, construct arbitrary number fields, or prove a coding theorem.

## Related portfolio formalization

The independent `information-fluctuations` development at `aa820a64142e3d80ebd78b2cdcfc0de102afa67a` contains [CapacitySupport.lean](https://github.com/WillyNilsson/information-fluctuations/blob/aa820a64142e3d80ebd78b2cdcfc0de102afa67a/research/information-unification/lean/InformationUnification/CapacitySupport.lean) and [CapacityOptimality.lean](https://github.com/WillyNilsson/information-fluctuations/blob/aa820a64142e3d80ebd78b2cdcfc0de102afa67a/research/information-unification/lean/InformationUnification/CapacityOptimality.lean). Those sources transport actual optimality to active inputs and currently used outputs and derive equal divergences on that restriction. They were read during this pass. The present module independently proves positivity on every reachable column, including columns an optimal prior might initially appear to miss, and bounds inactive rows as well. The shared restriction method is standard finite-channel reasoning; no novelty claim is attached to these foundations. No build from the other repository is silently imported or counted as local evidence.

## Validation

Both modules passed strict compilation with `warningAsError=true` and emitted their actual compiled objects. The compiled audit inspected every private and public declaration in the two modules and exported six public theorem statements; their only axioms are `Classical.choice`, `Quot.sound` and `propext`. [ChannelEvidence.json](ChannelEvidence.json) preserves the isolated source hashes and compiled types.

At the public combined source checkpoint [32e93bcae72fdab084ef06f350fa7a2df32af3c2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/32e93bcae72fdab084ef06f350fa7a2df32af3c2), the root project passed strict compilation, the compiled type/axiom audit covering 650 registered public theorem statements, and the fresh combined replay; all three exited 0. These combined checks include the two channel modules and preserve the standard-only axiom boundary. Separate AI conceptual review found no gap in the stated scope. Machine verification and AI review remain distinct; no independent human expert review is claimed.
