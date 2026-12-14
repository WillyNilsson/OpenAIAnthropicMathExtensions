# Independent bounded review of the written repetition theorem

**Verdict:** no concrete defect or counterexample was found in the central positive-operator tensor proof or its stated unmodified-repetition deductions. I rederived the vulnerable selection, covariance, contraction, limit and operational steps below. This is an internal AI mathematical review of a specified part of the manuscript, not human peer review, a full-paper correctness certificate, or end-to-end formal verification.

## Exact source and scope

The reviewed current manuscript is `notes/repetition.tex` at central repository commit `32401309e2dfdc62d25174eb36eebfeca770ce52`, SHA256 `d2e867de0105aac6fa00c81c4ea64ef4dd1313568bc4aaf3ba75bfa3bd577cc6`. The original PR20 source is `0390327574efb1f195697fbd25cd99575638d0a0`, whose manuscript SHA256 is `9a2d6ebcc08bd4702d0e5b05c209a0d7254649c31a0901f17836ea7ee90ab768`.

The intervening manuscript diff updates the abstract and formal-coverage discussion. The mathematical text reviewed here is unchanged: the positive tensor section, two-copy control, half-exponent tail, channel corollary and nonidentical measurement bound, through the start of the sharpness subsection. The source snapshot, comparison patch and exact section digest are included in this packet.

The principal objects are finite-dimensional **complex** local Hilbert spaces, a globally positive operator that need not be separable, and the local Hilbert–Schmidt norm. Operational inputs are fully separable between laboratories, with arbitrary entanglement among repetitions inside each laboratory. Fixed finite dimensions are used before the copy-number limits. The resulting bound has a dimension-independent exponent; the selection threshold is not claimed to be dimension-independent or practical.

I read the current written proof and rederived its vulnerable steps, then consulted the earlier internal audit and formal-interface review for scope. I did not treat those reports or passing CI as proof of the written argument. No Lean compilation or previous optimizer search was rerun.

## 1. Common-subset selection and genuine quantum mixtures

The selection lemma has the needed quantifier order:

\[
\forall(d_i),r,\eta>0\quad\exists N\quad
\forall n\ge N\quad\forall(\rho_i)\quad\exists S,\ (\mu_i).
\]

The selected positions are common to the finite list of states. The mixture may vary with the state, and the states need not be exchangeable. A state-dependent threshold would be inadequate for the later optimizing sequence; the manuscript does not make that substitution.

Here is an explicit way to order its finite choices. Put
\(A=\max_i 2r\kappa_i^r\sqrt{q_i}\). Choose an integer
\(\ell\ge\max\{2,16A^2/\eta^2\}\), followed by
\(0<\delta\le\min\{\eta/2,\eta^2/(32A^2)\}\).
Then the stated approximation error satisfies

\[
\delta+A\sqrt{2/\ell+4\delta}\le\eta.
\]

Let \(c_r,c_2\) be the numbers of tuple colors from the finite nets for all laboratories. One sufficient threshold is the nested hypergraph Ramsey number
\(R_r(R_2(r\ell;c_2);c_r)\): first choose an \(r\)-homogeneous set, then a pair-homogeneous subset of the required size. This makes the dependence on fixed dimensions and error parameters explicit and leaves no dependence on the eventual optimizing matrices.

I checked the apparent symmetry gap. For an informationally complete POVM, the event of equal outcomes is represented by
\(Q=\sum_a E_a\otimes E_a\), which is invariant under swapping its factors. Thus ordered-pair homogeneity is sufficient. If \(p\) is one reference equal-outcome probability, expanding the empirical frequencies gives

\[
\mathbb E\|V_j-V_1\|_2^2
\le {2(1-p)\over\ell}+
\left(4-{2\over\ell}\right)\delta
\le {2\over\ell}+4\delta.
\]

No symmetry of the entire two-site density is used here.

The other delicate step is positivity of the proposed mixture. For a first-block frequency \(f\), let \(E_f\) be its coarse-grained positive POVM effect. The unmeasured second block has a positive conditional density obtained by applying \(\sqrt{E_f}\) to the first block and tracing it out. Average the one-site marginals of this conditional density to obtain a genuine density \(\sigma_f\). Its POVM probabilities are exactly
\(W(f)=\mathbb E[V_2\mid V_1=f]\). Zero-probability frequencies may be assigned any density. This avoids the invalid inference that an arbitrary classical probability vector has a positive informationally complete inverse image.

Jensen gives \(\mathbb E\|W-V_1\|_2^2\le e\), where \(e=2/\ell+4\delta\); the squared triangle inequality then gives \(\mathbb E\|V_j-W\|_2^2\le4e\). Telescoping products of probability vectors and the reconstruction norm \(\kappa_i^r\) yield the claimed error. Selecting a uniform site independently from each successive block gives the required average of ordered quantum marginals. Homogeneity places every such marginal within \(\delta\) of that average. All these choices work simultaneously after tuple coloring.

## 2. Covariance construction and the square-root comparison

The universal density is built on physical dimension \(d\), while the selection lemma is later applied to paired row/column sites of dimension \(d^2\). These dimensions must not be conflated.

For \(C=\binom{k+d^2-1}{d^2-1}\), a purification of every one-site density lies in the symmetric subspace after taking \(k\) tensor powers. Partial tracing \([u]^{\otimes k}\preceq\Pi_{\rm sym}\) proves \(\sigma^{\otimes k}\preceq CD\). Setting \(\sigma=I/d\) proves strict positivity of \(D\). The Haar moment identity gives both its trace-one normalization and \(D=\int\sigma^{\otimes k}\,d\nu\).

The permutation formula makes \(D\) real symmetric and commuting with every \(A=\sigma^{\otimes k}\), even when \(\sigma\) has genuinely complex entries. The required square-root inequality is therefore a commuting spectral calculation:

\[
A\preceq CD\quad\Longrightarrow\quad
A^{1/2}\succeq C^{-1/2}AD^{-1/2}.
\]

At a joint eigenvalue, this is \(\sqrt a\ge a/\sqrt{Cd}\), including \(a=0\); \(d>0\) follows from the strict positivity already proved. Integrating gives the square-root comparison in the manuscript. It is not a reversed use of operator Jensen. Tensoring these positive inequalities and evaluating against \(\Omega^{\otimes k}\) produces the prefactor \(b(\Omega)^k\prod_i\sqrt{C_i}\).

The symmetric-projector identity agrees with the primary presentation in [Lancien–Winter, section 2.1](https://arxiv.org/pdf/1605.09013v2). The domination, commutation and square-root deductions above were checked directly for the manuscript's normalization.

## 3. The disjoint-block Gram estimate

For positive local optimizers \(X_i\), the vectorized states are normalized by their actual Hilbert–Schmidt norms. Every insertion map \(V_S\) sends the same block purification to the same full vector. The weighted estimate is ordinary Hilbert–Schmidt domination of the operator norm, applied to
\(\overline V(J')^{1/2}\). It does not assume that the maps for different selected blocks are independent.

I independently followed the index contraction. With selected-block physical indices \(a,b\) and complement index \(u\), the trace contains

\[
J_{b'a}(\Omega^{\otimes k})_{a'b}
(\Omega^{\otimes(n-2k)})_{u'u}
X_{abu,a'b'u'}.
\]

Contracting \(a,b'\) leaves precisely
\(\operatorname{Tr}(\Omega^{\otimes(n-k)}Z)\). It does not produce a partial transpose of \(\Omega\). Since both \(X\) and \(J\) factor by laboratory, \(Z\) has the required local factorization. Its factors can be non-Hermitian, which is why the positive/unrestricted norm equivalence is necessary here.

That equivalence is valid: polar decomposition and weighted Cauchy–Schwarz give
\(|\operatorname{Tr}\Omega X|^2\le
\operatorname{Tr}(\Omega|X|)\operatorname{Tr}(\Omega|X^*|)\).
The local absolute values retain Hilbert–Schmidt norms. Zero residual factors can be handled separately before normalizing.

For distinct blocks, retained rows and columns come from **different paired sites**. Applying partial trace to the selected iid-mixture approximation gives a mixture of
\(\sigma_{\rm row}^{\otimes k}\otimes\sigma_{\rm col}^{\otimes k}\). No assertion of independence inside a paired site is needed. This would be an invalid step for coincident blocks; the manuscript handles those separately.

The rank-one contraction test has operator norm \(\|J_i\|_2^2\). Hence the trace-norm perturbation contributes exactly \(\eta\|J_i\|_2^2\) to the **squared local residual norm**. Real symmetry gives

\[
\langle\operatorname{vec}J_i,(D_i\otimes D_i)\operatorname{vec}J_i\rangle
=\operatorname{Tr}(J_iD_iJ_iD_i)=\operatorname{Tr}D_i=1.
\]

Thus the off-diagonal bound has the stated product of
\(\sqrt{C_i^2+\eta\|J_i\|_2^2}\), multiplied by \(a_{n-k}\). The diagonal auxiliary trace contributes \((\dim R)^k\), and its physical contraction costs \(\prod_i\|J_i\|_2\). Counting ordered off-diagonal pairs and diagonal pairs gives exactly \(1-1/L\) and \(1/L\).

This is the decisive error-scale check: no fixed additive trace-norm error is divided by an exponentially small \(a_n\).

## 4. Uniformity, limits and mixed inputs

For each fixed \(k,L,\eta\), the selection threshold works for **all** sufficiently large \(n\) and every optimizer. Taking the limsup in \(n\), then arbitrarily small \(\eta\), gives a bound for each fixed \(L\). Taking the infimum as \(L\to\infty\) eliminates the diagonal term while \(k\), the purifier dimension and \(J_i\) remain fixed. Only afterwards is \(k\) increased. The proof does not require their possibly exponential growth in \(k\) to be polynomial.

The resulting ratio bound is
\(\limsup_n a_n/a_{n-k}\le B_k=b(\Omega)^k\prod_iC_i^{3/2}\).
For every \(q>B_k\), it gives an eventual recurrence in all \(k\) residue classes. Iteration proves
\(\limsup_n n^{-1}\log a_n\le k^{-1}\log q\).
Sending \(q\downarrow B_k\) and then \(k\to\infty\) removes the polynomial factors. Nonzero positivity ensures every logarithm and ratio is legitimate. Any exceptional finite power would replicate by supermultiplicativity and contradict that asymptotic bound. This supplies equality for every finite power, rather than merely a subsequence.

The mixed-input step also survives direct expansion. In local Schmidt decompositions the weights \(\lambda_{ij}\) satisfy \(\sum_j\lambda_{ij}^2=1\). Weighted Cauchy–Schwarz uses weights \(\prod_i\lambda_{ij_i}\); the doubled local vector uses \(\lambda_{ij}\), not its square root, and has norm one. A local Hermitian orthonormal operator basis gives real coefficients for Hermitian \(\Omega,\Psi\). This is a basis change for the unrestricted Hilbert tensor norm; it need not preserve the cone of positive matrices in coordinate form. The already proved identical-square result then gives full mixed-input multiplicativity.

## 5. Actual repeated quantum tests

Assigning the purifier to an additional laboratory proves \(h(Y)=\epsilon(T)^2\), with all physical laboratories and their full within-laboratory copy spaces intact. Vectorizing \([T]\) gives \(T\otimes\overline T\). The tensor theorem therefore proves the stated conjugate-pair bound for every finite \(n\).

The upper bound \(g(Y)^2\le h(Y^2)\) follows from the positive square of the commuting operators \(Y\otimes I\) and \(I\otimes\overline Y\). A marginal of a grouped separable input remains separable between laboratories. For real \(Y\), even-power equality can also be checked without another purification calculation: the upper bound is \(h(Y^{\otimes2})^n\), and repeating an optimal two-copy strategy achieves that lower bound. No equality for arbitrary odd lengths or complex effects is inferred.

For a fixed effect \(0\preceq M\preceq I\), actual product measurement across columns has moment observable
\([I+(e^u-1)M]^{\otimes n}\), even when a laboratory's registers are entangled across those columns. Functional calculus gives
\([I+(e^u-1)M]^2\preceq I+(e^{2u}-1)M\).
The previous bounds and exponential Markov therefore give
\(\exp[-nD_{\rm bin}(t\Vert s)/2]\), with
\(e^{2u}=t(1-s)/(s(1-t))\) in the interior. The endpoint \(t=1\) is a limit, and \(s=0\) forces \(M=0\). The channel corollary uses the Stinespring range **projection**, so the effect normalization is correct. The nonidentical finite-outcome version uses the measurement-isometry compression inequality; noncommuting effects within one measurement do not invalidate it.

These conclusions concern a fixed joint measurement on an initially laboratory-separable submitted state. They do not prove a repetition theorem for arbitrary interactive strategies, shared entanglement between laboratories, or changing adversarial operations between measurement rounds.

## 6. Adversarial boundary checks and primary context

I challenged the selection with three strongly correlated families analytically. A proper marginal of a GHZ state is already an iid mixture. For a single-excitation W state, the \(r\)-site marginal is within trace norm \(2r/n\) of the vacuum tensor power. For a product of Bell pairs, selecting at most one endpoint from each pair produces an exact product marginal. None is a counterexample to fixed-\(r\) common-subset selection. They also illustrate why no claim about selecting \(r\) proportional to \(n\) is warranted.

I checked the real-input trap: in the appendix's tensor \(T=\operatorname{Re}(1,i)^{\otimes3}\), the complex rank-one local test onto \((1,i)/\sqrt2\) already gives one-copy value 2. The displayed real two-copy witness has value \(2\sqrt2<2^2\); it therefore does not contradict the complex theorem. Restricting inputs to real matrices would change the theorem.

The primary-source comparison was bounded:

- [Montanaro, arXiv:1112.5271](https://arxiv.org/pdf/1112.5271), section 1.1, explicitly discusses the universal half-exponent possibility and proves random-channel bounds. This supports the manuscript's distinction between that prior result and its proposed universal conclusion.
- [Lancien–Winter, arXiv:1605.09013v2](https://arxiv.org/pdf/1605.09013v2), section 2.1, supplies the normalized symmetric-projector identity. Its Remark 4.7 concerns the separate CEMI question; this review does not close the memory argument.
- [Dilley–Chang–Larson–Chitambar, arXiv:2503.23247v3](https://arxiv.org/html/2503.23247v3), definitions (1)–(2) and section III, study product-state overlap and a real-product restriction. Those are relevant counterexample benchmarks but do not identify the manuscript's complex positive-matrix Hilbert–Schmidt norm with ordinary one-copy product overlap.
- [Wang's tagged qutrit manuscript](https://github.com/vexpaer/justsomepaper/blob/qutrit-werner-holevo-all-tensor-powers-v1.0.0/papers/qutrit-werner-holevo-all-tensor-powers/paper.tex), blob `3b05699c7c1e669170e39f49ad093f1e156c964d`, contains the acknowledged common-reference marginal argument. It addresses a specific qutrit problem; citing it does not independently verify the general present theorem.

This search does not establish novelty or priority.

## Remaining scope and recommendation

No manuscript correction is required by this bounded review. The written central chain is coherent under the stated hypotheses. Preserve its present distinction between written proof and the narrower compiled components.

The review does **not** cover the independent memory/resolvent theorem, its CEMI and unrestricted relative-entropy consequences, the constructive type theorem and bounded remainder, the full Werner relative-entropy curve, the uniform sharpness construction, or the second-order appendices. It does not verify all outside literature or repeat the entire manuscript's earlier numerical work. A decision about the full article must account for those separate arguments.

The most valuable remaining formal work is exactly the missing existence-and-assembly chain: universal covariance construction and mixture representation, state-uniform common-subset selection, and the tensor-power instantiation of the finite matrix bounds. The current integration text states these limits accurately. This review adds mathematical scrutiny of those written steps without upgrading their Lean status.
