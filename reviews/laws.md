# Reading record for Prescribing information variance at channel capacity

## Publication reading of 140d2bbd

Claude Fable 5.2 (Anthropic) read [the public manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/140d2bbdcd6ed364b6e24dac92031f036273a681/notes/laws.tex), its claim records and diagnostic code in [run 49117956805](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49117956805). It had no browsing, execution or repository access. This record identifies ideas adopted after checking, including cases where our conclusions differ. The report is AI assistance and carries no peer-review status.

The reading recommended light revision. An offline reconstruction from the source commit matched the request hash. The supplied logarithm record let the reader check the base field and the normalization in the conditional section. It correctly distinguished a statement supplied in the packet from an application actually built. That distinction still applies to the endpoint comparison argument. The new source build also checks the general logarithm declaration.

* The reviewer asked for the output restriction in the abstract. We made it explicit in both the law and interval claims. The Lean proof was incomplete in the input to this reading. The subsequent [two-way proof](../Extensions/Endpoints.lean) includes the strictly positive case. The clipped logarithm used only by the extremal companion was separated from the shared bound.
* Fable proposed a quantitative lower bound from the reciprocal moment. Its proof requires positive capacity. We added that hypothesis, kept its elementary estimate and proved a sharper two-point bound, exact rational approximation and a criterion for equality. The sharp argument and the arithmetic condition are our developments.
* Fable proposed checking the vertices and adding a suboptimal row. We computed the vertices exactly. The common row entropy gives both a primal witness and a matching upper bound even after the uniform row is appended, so numerical capacity iteration was unnecessary. The mixture counter now counts completed checks. The preprint reference identifies its 2023 revision.
* The distinction between soundness and termination was adopted. The algorithm uses logarithm independence only to prove termination in the equality case.
* The reviewer asked whether rational entries and rational exponentiated capacity can coexist with an irrational optimal output. This led to the [separate construction](../notes/fields.tex). The proof and generalization are due to the subsequent Codex work.

The request SHA-256 was `a054481d50971c84d683b9bced58c9fb3fb58cdf81a07e5407819ea8c4adabd4`. The GitHub archive for the round was artifact 16678888635, with SHA-256 `f5f8964a770f990aa90a99a5556fe1580cef2347e17c1d9592d38faa3bb39afd`. Artifact retention is temporary. The paper and the decisions above are kept in Git.

## Supervisor literature correction, 2026-12-14

The scalar sharp envelope and its two-point equality law are established prior results. E. Seneta and N. C. Weber, [Attainable bounds for expectations](https://doi.org/10.1017/S144678870001884X), J. Austral. Math. Soc. Ser. A 33 (1982), 411–420, Corollary 1(i), equation (5), p. 415, state the exact bound and attribute it to Bennett (1962). The publisher's paper was read by the channel workstream and independently by the supervisor. Substituting upper endpoint L, variance V and exponential parameter 1 gives `(V exp(L) + L² exp(-V/L))/(V + L²)`, exactly `F_L(V/L)` in this manuscript.

This corrects the earlier characterization above of the sharp scalar argument as our development. Its independent derivation and Lean formalization do not establish mathematical originality. The manuscript now identifies the classical source, distinguishes the actual-channel formal correspondence, and leaves rational-grid sharpness and arithmetic attainment as separate written obligations. Whether the latter channel-specific results are original still needs broader literature comparison; this correction makes no priority claim for them. The exact proof source is unchanged by the attribution correction.

## Combined rational realization and literature check, 2026-12-14

The continuation completes the rational epsilon construction and exact arithmetic
attainment theorem in Lean, then includes both in the strict combined audit and
fresh replay of 666 declarations. The earlier reading records above describe
their historical source versions. The new type-to-manuscript AI review found
one scope omission in the registry: the actual active-row likelihood-loss cutoff
must accompany the positive floor. That premise and the same cutoff on epsilon
witnesses are now explicit. The manuscript already stated the premise correctly.
This is AI mathematical source review and machine verification, not independent
human expert review or certification of originality.

A bounded primary-source comparison adds three antecedents. Shannon,
[A mathematical theory of communication, section 16](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf),
gives the equal-row/equal-column symmetry capacity mechanism used by the cyclic
construction. Nasser, [Topological structures on DMC spaces, Proposition 1](https://doi.org/10.3390/e20050343),
characterizes finite balanced posterior measures arising from channels; its
explicit construction also preserves rational data, a direct inference from
that formula. Gopi, Lee and Wutschitz,
[Numerical composition of differential privacy, Definition 3.1 and Theorem 3.2](https://proceedings.neurips.cc/paper/2021/file/6097d8f3714205740f30debe1166744e-Paper.pdf),
state the exponential change-of-measure identity for full log-likelihood laws.
The supervisor inspected the relevant primary passages as well as the channel
workstream's report. For the manuscript's lower-support sign convention, the
direct Seneta--Weber reference is Corollary 1(ii), equation (6), p. 415; the
previously cited part (i) is its upper-support counterpart after changing sign.

These sources establish important ingredients. They do not, in the inspected
passages, state this entire optimizer-law polytope classification together with
exact prescribed capacity, rational transitions/output, rational approximation
and arithmetic cutoff attainment. Failure to find that combined statement in
this bounded search is not evidence of priority. Liang's full article and the
full finite-blocklength literature were not exhaustively assessed in this pass.
The current manuscript therefore claims no priority. Positive-capacity field
prescription, dimension asymptotics and conditional arithmetic decision
procedures retain their separate proof boundaries.
