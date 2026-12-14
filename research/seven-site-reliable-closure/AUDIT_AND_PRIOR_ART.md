# Independent audit of the reliable seven-site capacity problem

14 December 2026. Research directed by Willy Nilsson; analysis and diagnostics by ChatGPT. This is a written adversarial audit and a record of routes tested, not a proof of the unrestricted capacity. All logarithms in this note are base two.

## Result and precise scope

The checked results leave the unrestricted reliable three-recipient GHZ capacity in

\[
                    23/6\le C_{\rm GHZ}^{\rm LOCC}\le4.
\]

I found no invalid step in the source manuscript's exact full-size obstruction or its unrestricted **GHZ** finite-block filter proof. The latter genuinely controls unconditional fidelity under arbitrary adaptive LOCC; it does not merely bound a selected successful branch. Its logarithmic loss cannot establish a permanent rate gap. This audit does not independently reprove the manuscript's approximate private-key-to-GHZ conversion or the complete stabilizer achievability theorem.

The new conclusions of this investigation are methodological and explicit:

1. An exact evaluation of the currently computable free-support spectral family gives only four for this graph, even after grouping sites. Smoothing that family also gives only cut-entropy bounds.
2. Sublinear quantum communication can be simulated at sublinear graph-copy cost. Thus the abstract continuous-monotone characterization of LOCC with sublinear quantum assistance applies to the actual unassisted rate here. It is an implicit characterization, not a computed answer.
3. An exactly certified entropy-cone relaxation permits all three disjoint helper-pair entropies to equal their rank ceiling while the crossed-cut entropy is only half the desired value. Consequently SSA, purity, flat terminal marginals, and basic separable conditional-entropy inequalities do not prove the contemplated entropy rigidity.
4. The sharp coherent entropy inequality is proved for a controlled product-basis subclass, while the general zero-deficit endpoint and an absolute-small-deficit continuity statement are proved for arbitrary bases. The general rate-scale bridge remains open. Searches in port dimensions 2, 3 and 4 found no violation; these searches are not proofs.
5. A generic Schatten resolvent estimate is false within the admissible orthonormal-family class. A separate compatible-vector multiplier bound holds for those same maps. A different, explicit compatible family now also disproves the proposed uniform polynomial rational-filter estimate for every fixed Schatten exponent p>2 and every finite polynomial loss in the filter parameter. This analytic no-go leaves the capacity interval unchanged.

The resource is fixed: recipients A, B, C; four separate trusted helpers r, s, p, q; two Bell pairs on Ar, As, Bs, Bq, Cp, Cr and pq, and one on ps, qr and rs. There are 17 Bell pairs per copy. Local quantum operations and memory are unrestricted; classical communication is public. Reliability refers to the unconditional output approaching GHZ on A, B, C only. Helpers do not start with free joint quantum operations or auxiliary entanglement.

## 1. Audit of the finite-block foundation

### 1.1 What the exact proof establishes

In the crossed family, each outer bundle has multiplicity 2b, the pq bundle has multiplicity w, and ps, qr, rs have multiplicity b. Set

\[
 D=2^{2b},\qquad M=D^2,\qquad \Delta=3b-w,\qquad \chi=2^{b+w}.
\]

Number the six recipient-side ports

\[
 (0,1,2,3,4,5)=(A_r,A_s,B_s,B_q,C_p,C_r).
\]

Three disjoint pair cuts are

\[
 U=(0,5),\qquad V=(1,2),\qquad W=(3,4).
\]

The crossed bipartition is L=(0,3,5) and R=(1,2,4). Contracting a fixed helper branch yields a six-port vector whose Schmidt ranks across U, V and W are each at most D, and whose rank across L is at most χ. The four constraints arise from actual cuts in the internal helper square.

For an exact GHZ target of local dimension M, the terminal maps must be invertible. Therefore the helper vector can be written as a diagonal tensor in three full bases, one basis on each recipient's two ports. The source's product-support argument is valid: contracting the middle basis by its dual isolates the product of the relevant one-port supports. A rank-D image containing product vectors whose two collections of factors both span D-dimensional spaces must be the span of D matching product directions. Selecting D vectors with independent first factors forces the second factors to be independent as well. In these bases the image is a diagonal matrix space, and its only nonzero rank-one directions are the matching coordinate lines.

Applying this argument at **all three** U, V and W cuts produces three labels with the Latin-pair bijections used in the source. Distinct target labels then occupy distinct rows and columns at L|R, giving rank D². This contradicts χ<D² when w<3b. No normalization or success-probability lower bound is supplied or needed for this exact obstruction.

This all-three-cuts dependence matters: the subsequent quantitative filter deliberately uses only W and L. The other two pair constraints are available for a stronger quantitative argument; they have not been exhausted by the existing filter.

### 1.2 Why the finite-block filter is unconditional

For an isometrically encoded GHZ_K vector Γ, write

\[
 \mathcal M(\Gamma)=K^{-1/2}\sum_i A_i\otimes B_i\otimes C_i,
\]

where each matrix family is Hilbert–Schmidt orthonormal. With P_i=B_iB_i* and Q_i=C_i*C_i, orthonormal-family completeness implies

\[
 P_i,Q_i\ge0,\quad \operatorname{Tr}P_i=\operatorname{Tr}Q_i=1,
 \quad \sum_iP_i,\sum_iQ_i\le D I.
\]

The reduced-state filter is T=(K/D)ρ_W=D^{-1}Σ_iP_i⊗Q_i^T, so 0≤T≤I. Its flattened action contracts operator norm. The source's first-use block factorization also checks: summing U_ij U_ij* and V_ij* V_ij separately gives at most D I. Hence

\[
            \|\mathcal M(T^j\Gamma)\|_\infty\le K^{-1/2}
            \qquad(j\ge1).
\]

The polynomial has constant term one, the stated absolute coefficient bound, and the sine representation giving its weighted supremum estimate. Its complementary part has no constant term, which is essential when the crossed-cut rank bound is applied. I found no missing factor of D in this step.

The significant normalization step occurs after arbitrary terminal operations. Refine the protocol into pure product branches and run the same completed adaptive protocol on the auxiliary input in which the outer Bell pairs are replaced by independent maximally mixed halves. For every branch d the source writes

\[
 \psi_d=\sqrt{u_d}(G_A\otimes G_B\otimes G_C)\phi_d,
 \quad \|G_i\|_{\rm HS}^2=M,
 \quad \sum_d\|\psi_d\|^2=\sum_du_d=1.
\]

This is valid. For a fixed transcript the operators at different sites commute, even though their choices depended on earlier messages. Helper bras can consequently be contracted first algebraically. Their norm supplies the helper weight of the auxiliary input; the terminal Hilbert–Schmidt normalizations supply the independent terminal factors. The protocol must be completed on unreachable histories. Branches with zero actual probability but positive auxiliary weight must be retained, and the source explicitly retains them.

Truncating terminal singular values above α√ξ, where ξ=M/K, discards at most K/α² target directions per recipient. Uniform target marginals bound the discarded GHZ amplitude by √3/α. A Euclidean triangle inequality over the complete branch ensemble then gives

\[
 \sqrt F\le\frac{\sqrt3}{\alpha}
       +\frac{2\alpha^3\xi^2}{2t+1},\qquad t=\lfloor\Delta/6\rfloor.
\]

Both sums equal one before this inequality is taken. There is no replacement of unconditional fidelity by fidelity conditioned on success. Private histories can be refined for this GHZ argument; discarding them at the end preserves the averaged overlap. Finite-dimensional limits of finite-round protocols obey the same bound by continuity.

The refined coefficient calculation in `../fluctuation-extensions/SEVEN_SITE_ASYMPTOTIC_BOUNDARY.md` preserves this normalization. It improves constants, not the asymptotic order of the deficit.

### 1.3 What cannot be inferred from that proof

For b=n and w=2n, the resulting requirement is

\[
                  4n-\ell_n\ge\tfrac12\log n-O(1)
\]

at fixed nonzero fidelity. A target with ℓ_n=4n−√n satisfies this requirement and still has rate tending to four. The finite-block conclusion therefore does not exclude capacity four.

Near-maximal entropy also does not restore the full-basis hypothesis of the exact proof. A state of rank K_n=2^{4n−√n} has entropy 4n−√n, but K_n/M_n=2^{-√n} tends to zero. A vanishing *per-copy* entropy deficit allows an overwhelming fraction of the full terminal basis to be absent.

Moreover, Vrana and Christandl's graph-GHZ theorem already gives asymptotic exact **nonzero-success** yield four for this resource. Thus any argument remaining valid under arbitrary nonzero-probability tensor restrictions cannot prove a strict asymptotic upper bound below four. A valid reliable converse must retain probabilities, normalized ensemble weights, control of terminal maps, or another feature erased by unrestricted postselection. This is a limitation of a method, not a proof that reliable capacity equals four.

## 2. Entropy rigidity: exact relaxation and actual state search

### 2.1 The candidate and the missing inference

A natural candidate for a full-size locally unitary encoding of GHZ_{D²} is

\[
               S(L)+2S(W)\stackrel{?}{\ge}4\log D. \tag{E}
\]

If S(W) is near log D, this would force S(L) near 2log D. Such a theorem would go beyond the currently used Shannon-type consequences of the marginals.

The two-recipient reductions of Γ are separable mixtures indexed by the common GHZ label. Low conditional entropy in one of these mixtures may constrain the **classical label ensemble**, but Γ is a specific coherent superposition of that ensemble. One cannot replace the entropy of Γ by an ensemble average or by an arbitrary dephased version without a separate argument. Phase interference is exactly the missing issue in that approach. A bound about recoverability of the classical label is not automatically a lower bound on the crossed entanglement of its coherent superposition.

There is a sharp elementary warning against such an inference for general orthogonal codewords. On two (K+1)-dimensional spaces define

\[
 |\psi_i\rangle=K^{-1/2}|00\rangle+
       \sum_{j=1}^K(\delta_{ij}-1/K)|jj\rangle,
       \qquad i=1,\ldots,K.
\]

Their Gram matrix is the identity: the shared |00⟩ contribution is 1/K, while the other-coordinate inner product is δ_ii'−1/K. Nevertheless,

\[
                 K^{-1/2}\sum_i|\psi_i\rangle=|00\rangle.
\]

For uniformly random i, either side can guess i by a computational-basis measurement with error at most 2/K. Indeed the correct nonzero outcome has probability (1−1/K)². Thus Fano's inequality gives H(X|L),H(X|R)=O(log K/K), while the designated coherent superposition has zero entanglement. More explicitly, either conditional entropy equals

\[
 \frac{\log K}{K}+
 (1-1/K)\left[h_2(1/K)+\frac{\log(K-1)}K\right].
\]

These codewords do **not** satisfy the required decomposition into three product factors, each from an orthonormal recipient basis. They are therefore not a counterexample to (E). They prove that a transfer based solely on the two small cq conditional entropies is false, and specify which additional GHZ structure the proof must use.

### 2.2 An exact entropy-cone limitation, including all three pairs

`audit_entropy_routes.py` optimizes 63 nonempty-subset entropies on six ports, in units where log D=1. It imposes purity, nonnegative entropy, all elementary strong-subadditivity inequalities, single-port entropy one, and recipient-pair entropy two. A second relaxation adds every nonnegative conditional entropy inherited from separability across any two different recipients, including arbitrary nonempty subcollections of each recipient's ports. The third additionally sets

\[
                         S(U)=S(V)=S(W)=1.
\]

For the latter condition, equality is appropriate at the conjectured full-size saturation: separability and the single-port marginals already imply each pair entropy is at least one, while rank≤D would give at most one.

| Relaxation | Objective | Exact optimum |
|---|---|---:|
| Purity, flat marginals, positivity and SSA | S(L)+2S(W) | 1 |
| Also basic two-recipient separable conditional entropies | S(L)+2S(W) | 3 |
| Also all three disjoint pair ceilings | S(L) | 1 |

Each optimum has an exact rational primal **and dual** certificate. The program rationalizes the optimizer and independently checks every equality, inequality, sign, dual stationarity equation and equality of objective values using `fractions.Fraction`. The reported values are not accepted solely on a floating-point solver status.

The latter two feasible vectors have S(U)=S(V)=S(W)=S(L)=1. Consequently (E), or the desired S(L)≥2 at simultaneous pair saturation, is not a consequence of this entropy relaxation.

**This is not a physical counterexample.** The entropy vector is an outer-cone point. No density operator, let alone a locally encoded GHZ state, is claimed to realize it. The conclusion is precisely that more state structure is required than these linear entropy inequalities express. Adding the missing pair entropy constraints alone does not close this particular LP route.

### 2.3 Numerical search over genuine coherent GHZ states

`audit_coherent_entropy_search.py` searches actual states

\[
 |\Gamma\rangle=D^{-1}\sum_{j=1}^{D^2}
 U_A|j\rangle\otimes U_B|j\rangle\otimes U_C|j\rangle,
\]

with each U a D²-dimensional unitary and each recipient split into two D-dimensional ports. It minimizes S(L)+2S(W) by unitary-manifold descent. Entropy gradients are checked by a finite difference before optimization. Initial states include Haar unitaries and perturbations of two equality families. There are at most 500 iterations per start, and the random seed is recorded.

| Port dimension D | Starts | Best S(L)+2S(W) | Candidate 4log D | Difference |
|---:|---:|---:|---:|---:|
| 2 | 18 | 3.9999999999999885 | 4 | −1.2×10^−14 |
| 3 | 12 | 6.339850002884623 | 6.339850002884624 | −8.9×10^−16 |
| 4 | 12 | 8 | 8 | 0 |

The tiny negative values are ordinary floating-point roundoff. No violation was found. Multiple nonoptimal stationary points were found as well, so these runs cannot certify global minima. Saved unitaries and all run summaries permit independent recomputation.

The two analytic equality families explain why testing only one end of the tradeoff would miss relevant behavior. A classical Latin-square encoding has S(W)=log D and S(L)=2log D. An encoding that factors into one GHZ_D supported entirely on L and another entirely on R has S(W)=2log D and S(L)=0. Both saturate (E).

Even proving (E) for K=D² would leave a further problem: reliable rate four allows K/D² to be exponentially small in a sublinear function of n. A usable converse would require an appropriate smaller-K version and a quantitative transfer through the possibly badly conditioned terminal operations. The present numerical search does not supply either step.

## 3. Primary literature: statements that do and do not apply

### 3.1 All-party network capacity is a different target

Two recent primary papers deserve special care because their titles and all-party conclusions could appear to settle this example.

* Shekhar and Elkouss, *An Entanglement Monotone for GHZ Distillation*, [arXiv:2611.37558](https://arxiv.org/abs/2611.37558), Theorems 2.1 and 2.2, solve the independent pure-edge **all-party** problem by a partition functional, with a corresponding fidelity converse. Their target includes every vertex. Applied literally here, the capacity is 17/6, not the ABC-only capacity. [Readable primary-paper PDF](https://zga-arxiv.unionpdf.com/pdf/2611.37558).
* Ishihara, Roga and Takeoka, *Fundamental limits of multipartite entanglement and common key distribution in quantum networks*, [arXiv:2611.38674](https://arxiv.org/abs/2611.38674), Theorem 5 and equation (12), also state a **partial-target upper bound**. Its partitions must put at least one intended recipient in every block. Here that bound is four. Their all-party exact theorem cannot be substituted for an exact theorem with four separate helpers. [Readable primary-paper PDF](https://zga-arxiv.unionpdf.com/pdf/2611.38674).

The independent enumeration in `audit_entropy_routes.json` checks all 876 nontrivial set partitions. Exactly 129 satisfy the recipient-containing-block condition. The smallest crossing-weight/(number-of-blocks−1) is four among these 129; among all partitions it is 17/6, attained by the seven singleton blocks. Grouping helpers with recipients therefore does not obtain a strict upper bound.

### 3.2 Positive-probability asymptotics versus reliability

Vrana and Christandl, *Entanglement distillation from Greenberger–Horne–Zeilinger shares*, [arXiv:1603.03964](https://arxiv.org/html/1603.03964v2), Theorem 1, proves the graph/hypergraph SLOCC yield formula. This is the established theorem giving four here; it does not promise success probability tending to one.

Jensen and Vrana, *The asymptotic spectrum of LOCC transformations*, [arXiv:1807.05130](https://arxiv.org/pdf/1807.05130), characterizes exact probabilistic transformations with a specified success exponent. Setting the exponent to zero permits subexponentially vanishing success; it must not be identified with unconditional vanishing error for three or more parties without a separate result.

Bugár and Vrana, *Error exponents for entanglement transformations from degenerations*, [arXiv:2409.01130](https://arxiv.org/abs/2409.01130), gives useful quantitative success control from degenerations. It does not turn a degeneration into a probability-one protocol at the same rate.

For contrast, Vrana and Christandl, *Distillation of Greenberger–Horne–Zeilinger states by combinatorial methods*, [arXiv:1805.09096](https://arxiv.org/html/1805.09096v2), Theorem 1.1, really is a vanishing-error GHZ protocol based on entropy constraints of a measured basis distribution. Applying its natural graph-edge basis gives an all-party classical-omniscience-type rate. No specialization found here gives ABC-only reliable rate four. Joint helper processing cannot be assumed merely to apply a multipartite theorem.

### 3.3 Bipartite assistance and linear network coding

The asymptotic entanglement-of-assistance/min-cut results, including the state-merging treatment by Horodecki, Oppenheim and Winter, [arXiv:quant-ph/0512247](https://arxiv.org/pdf/quant-ph/0512247), concern maximally entangled output between **two** selected recipients. They are not a theorem about three-party GHZ at the same minimum cut.

De Beaudrap and Herbert, *Quantum linear network coding as one-way quantum computation*, Quantum 4, 356 (2020), [primary PDF](https://quantum-journal.org/papers/q-2020-11-01-356/pdf/), gives constructive stabilizer-based network-coding schemes. A binary scheme implemented using exactly this Bell inventory is subject to the source stabilizer converse. A graph description allowing repeatable edge gates is not automatically equivalent to a fixed stock of Bell pairs.

The odd-prime and finite-field prime-power versions require a signed symplectic check rather than a blanket appeal to the binary proof. I independently checked the extension in `ACHIEVABILITY.md`, Section 1. Orient Bell edges so their endpoint forms are opposite; internal helper-edge contributions then cancel in every characteristic. Use the GHZ phase relation y_A+y_B+y_C=0. The comparison of W-supported checks with L- or R-supported checks cancels the identical lift and gives the same injections into the terminal ancilla spaces.

The joint logical maps remain injective after quotienting local isotropic ancillas: if every physical port map vanishes, all local logical pairings vanish, so every logical component vanishes. A completed local ancilla space cannot meet an individual port because it is orthogonal to the full terminal image, which projects onto that port. Alternating-form rank is even and radical quotients are symplectic in odd as well as even characteristic. Thus the rank-counting, shortening and projector-overlap arguments extend. In the converse preparation construction, the target Pauli on the unretained fresh Bell half must be conjugated to give the opposite local pairing.

This review found no remaining characteristic-two obstruction to the 23/6 ceiling for prime-dimensional Clifford processing into prime-dimensional GHZ, or for finite-field prime-power Clifford processing represented over its underlying prime field. Cyclic prime-power Pauli modules are not included in that reduction. Ordinary conversion of the resulting GHZ alphabet to bits preserves the rate. Arbitrary non-Clifford distillation of a different intermediate output is outside that claim.

## 4. A computable spectral family gives exactly the cut bound

The free-support theorem of Bugár and Vrana, *Explicit error bounds for entanglement transformations between sparse multipartite states*, [arXiv:2309.11429](https://arxiv.org/pdf/2309.11429), Theorem 4.6, allows an exact evaluation useful here. For 0<α<1, a probability vector θ on parties, and an appropriate free-support state with basis distribution P, its logarithmic spectral functional is

\[
 E^{\alpha,\theta}(\psi)=
 \max_Q\left\{\sum_v\theta_vH(Q_v)
             -\frac{\alpha}{1-\alpha}D(Q\|P)\right\}. \tag{S}
\]

A support is free when two distinct support entries differ at two or more local coordinates. The Bell graph's computational-basis support is free: changing any edge bit changes its labels at both endpoints. P is uniform over all edge bits. At vertex v the local alphabet has size 2^{deg(v)}, and its P-marginal is uniform.

**Proposition.** For this Bell resource Ψ_G,

\[
                  E^{\alpha,\theta}(\Psi_G)=\sum_v\theta_v\deg(v).
\]

**Proof.** Each term H(Q_v) is at most deg(v), and the relative-entropy penalty is nonnegative. This bounds (S) above by the displayed value. Q=P simultaneously attains every local entropy maximum and makes the penalty zero. □

For the target γ=GHZ_2 on A, B, C tensored with pure helper states, the same computation gives

\[
 E^{\alpha,\theta}(\gamma)=\theta_A+\theta_B+\theta_C.
\]

The input degrees are 4,4,4,6,6,5,5. Whenever the denominator is nonzero,

\[
 \frac{E^{\alpha,\theta}(\Psi_G)}{E^{\alpha,\theta}(\gamma)}\ge4,
\]

with equality for any θ supported only on recipients. Thus this explicit spectral family cannot produce the requested strict upper bound. This claim concerns this family; it is not an assertion that the whole multipartite spectrum is known.

The conclusion survives grouping vertices. Internal Bell pairs become local pure factors and can be removed locally. The remaining grouped Bell support is again free, with local alphabet size determined by the cut at each block. A block which contains some but not all intended recipients has target entropy one and input cut at least four. Blocks inactive for the target have target entropy zero and nonnegative input value. The same weighted-ratio argument yields at least four. A grouping with all targets in one block gives no nontrivial denominator at all.

Bugár's *Asymptotic equipartition property of subadditive multipartite entanglement measures on pure states*, [arXiv:2509.22152](https://arxiv.org/pdf/2509.22152), Corollary 4.7 and Remark 4.8, gives a further boundary: the smoothed regularized versions of the known α,θ family reduce to convex combinations of von Neumann cut entropies. On this Bell graph those cut entropies again give at least four per target GHZ bit. Smoothing this known family therefore does not supply the missing new monotone.

## 5. Removing sublinear quantum assistance costs no rate here

Vrana, *Asymptotic continuity of additive entanglement measures*, [arXiv:2107.08537](https://arxiv.org/pdf/2107.08537), characterizes vanishing-error pure-state transformations under LOCC supplemented by sublinear quantum communication. Its rate is an infimum of ratios over fully additive, asymptotically continuous pure-state entanglement measures monotone on average under LOCC (normalized on a full-party GHZ bit).

For the present connected Bell graph, that apparently more permissive operational model has the same rate as unassisted LOCC.

**Proposition.** Let Ψ_G be a fixed connected graph of Bell pairs with at least one pair on every edge of a connected spanning subgraph. If a sequence using n copies of Ψ_G and q_n=o(n) qubits of additional quantum communication attains m_n copies of a target pure multipartite state with error tending to zero, then unassisted LOCC attains the same limiting rate m_n/n.

**Proof.** Reserve q_n additional graph copies. To simulate one transmitted qubit between any two sites, select a path in one fresh copy, entanglement-swap along that path, and use the resulting Bell pair for teleportation. All these operations use LOCC and public classical communication. The other edges in that copy can be discarded. This consumes at most one fresh graph copy per transmitted qubit, regardless of path length. Adaptive selection of communicating sites is allowed: the next untouched copy remains available when the selected sites become known. A quantum message of several qubits is handled one qubit at a time.

The simulated protocol is exact and uses n+q_n graph copies. It produces the same output state, so it has the same vanishing error. Since q_n/n→0, m_n/(n+q_n) has the same limiting rate as m_n/n. The reverse inequality is immediate because unassisted LOCC is a special case. □

For a formulation where the sublinear assistance is supplied as entangled pairs or GHZ units rather than explicit messages, the same conclusion follows by distributing each assisted unit along a fixed finite spanning tree, at a constant number of graph copies per unit. The number of parties is fixed at seven.

Resetting helper outputs locally to pure states identifies the desired target with γ=GHZ_ABC⊗|0⟩_helpers. The cited characterization therefore gives the exact, but implicit, formula

\[
 C_{\rm GHZ}^{\rm LOCC}(\Psi_G)
 =\inf_{E\in\mathcal F_7,\ E(\gamma)>0}
                   \frac{E(\Psi_G)}{E(\gamma)}.
\]

This clarifies the mathematical target. A permanent gap requires an asymptotically continuous additive average-LOCC monotone with a ratio below four, or an equivalent operational obstruction. The explicitly evaluated family in Section 4 does not provide it. Conversely, an implicit infimum over unknown monotones is not an explicit capacity evaluation or an achievability construction.

## 6. Two analytic routes now have sharper boundaries

### The actual cq-to-coherent bridge

`CQ_ENTROPY_BRIDGE.md` supplies the exact all-K cq conditional-entropy identities and distinguishes their coherent use from the general cancellation example above. It proves three limited positive results: the full-size zero-deficit endpoint for arbitrary bases; continuity when the absolute cq deficits tend to zero; and the sharp full-size inequality (E) for a controlled product-basis subclass at B and C, with an arbitrary orthonormal basis at A. The general coherent transfer remains unproved. An explicit actual smaller-K encoding also disproves the uncorrected extension with right side 2log K and forces a correction at least log(D²/K) in that family.

### Generic resolvent estimates fail, but compatible vectors retain structure

The complete proof in `RESOLVENT_OBSTRUCTION.md`, independently cross-reviewed here, constructs admissible complete orthonormal terminal families whose crossed map is a mixture of three Fourier dephasings. For fixed p>2 and a fixed positive epsilon, its arbitrary-input inverse norm grows as a positive power of D. The construction respects D=2^(2b), trace-one coefficients, frame sums DI and K=D². Thus a generic dimension-free, or uniformly subpolynomial-in-D, inverse estimate is false within the required family.

An exact rational instance at p=4 uses epsilon=1/54 and the radial function

\[
 f_r=\frac{10}{21}(-3/8)^r+\frac{11}{21}(-2/3)^r
\]

on the tree of triangles. It solves the root and interior equations for eigenvalue −epsilon. Its infinite fourth-power norm is 866729/432837. Truncation at radius R leaves a residual of order (64/81)^(R/4), whereas the norm stays bounded away from zero. At D proportional to 4^R, the inverse grows at least as D^(log_4(3/2)−1/4), with exponent about 0.04248125. `audit_resolvent_radial.py` verifies the rational recurrences and finite-cutoff norms independently, without constructing exponentially large matrices.

This bad inverse vector is not automatically a compatible GHZ flattening. In fact `COMPATIBLE_DEPHASING_BOUND.md` proves a positive result for the **same** maps using the singleton boundary closure: any bounded spectral multiplier, applied to any compatible GHZ vector with those B/C families and arbitrary orthonormal A family, has Schatten-p norm at most 3^(1−2/p)K^(−1/2+1/p). I independently checked its diagonal/offdiagonal decomposition, row-norm estimate, amplification and interpolation. At the identity multiplier this subclass already has crossed operator norm at most 1/D and crossed entropy at least 2log D. It does not contain the rank-one crossed-factor encoding.

### Status addendum: the uniform compatible rational-filter estimate is false

The completed proof in `RATIONAL_FILTER_NO_GO.md`, with the independent Mellin derivation in `MELLIN_NECESSARY_CONDITION.md`, supersedes the earlier open status of the hypothesis in `COMPATIBLE_FILTER_TARGET.md`. For every fixed 2<p≤infinity, no constants C>0 and finite s≥0 can make

\[
 \|\mathcal M[f_\varepsilon(T)\Gamma]\|_p
 \le C\varepsilon^{-s}K^{-(1/2-1/p)},
 \qquad f_\varepsilon(t)=\frac{t}{t+\varepsilon},
 \quad 0<\varepsilon\le1,
\]

hold uniformly over compatible embeddings, even when D=4^n and K=D². The earlier conditional reduction from this estimate to a rate gap remains a valid implication, but its uniform premise is false.

The obstruction uses an exact one-parameter controlled product-basis family with D=4 and K=16. Its high spectral cluster is I−theta²G+O(theta³). Complex powers with exponent sigma+i beta/theta² converge to a unitary phase on the Latin embedding. At beta=1/512 the limiting crossed flattening has Hilbert–Schmidt norm one, at most sixteen singular values, and a certified nonflat spectrum. Therefore its normalized Schatten-p norm is strictly greater than one for every p>2. A hypothetical rational-filter estimate would, by a renormalized Mellin integral and tensorization, force that same norm to be at most one for every fixed complex exponent with real part greater than s. The exponent is fixed before taking tensor powers; no uniform bound in its imaginary part is assumed.

I independently checked the Mellin tail subtraction, the graph-subspace compression and its second-order sign, the exact generator coefficients, the sixteen-singular-value formula, the phase probability deficit of at least 7/32768, and the quantifier order. `verify_rotation_limit.py` and `rotation-limit-certificate-check.json` supply the exact finite-arithmetic certificate. The Mellin, perturbation, and tensor arguments are written proofs, not Lean certification.

This family lies in the controlled product-basis subclass where `CQ_ENTROPY_BRIDGE.md` proves the sharp entropy inequality S(L)+2S(W)≥4log D. Thus the failed analytic criterion is stronger than that entropy statement and stronger than what a capacity converse would need. It does not construct an improved reliable protocol, identify a realizable helper transcript, or settle the unrestricted capacity.

## 7. What remains live

The exact proof uses three pair constraints, while its quantitative successor uses one. A joint argument applying commuting filters on U, V and W could retain information that the current filter discards. Because these three pairs partition the six ports, their operators commute as operators on the original tensor space. Their flattened actions need separate analysis; commutation before flattening is not by itself a strong crossed-norm estimate.

A robust coherent version of the Latin-pair structure is also still possible. The entropy relaxation and the actual-state search distinguish the issue sharply: standard linear constraints are insufficient, but no genuine coherent counterexample was found. To turn that possibility into a rate converse, the proof must accommodate smaller K, vanishing per-copy deficits, and arbitrary normalized adaptive terminal processing.

The current work does not resolve whether a non-stabilizer reliable protocol beats 23/6 or reaches four. It also does not justify announcing a strict unrestricted capacity ceiling. The completed checks identify which shortcuts fail and where a new theorem would have to enter.

## Reproducibility and provenance

Read-only source snapshots audited:

* `notes/advantage.tex`, SHA-256 `c367f680795e32923edb85fb6388b7b38add74c07cb9ecbadbbddf5097d47746`.
* `research/fluctuation-extensions/SEVEN_SITE_ASYMPTOTIC_BOUNDARY.md`, SHA-256 `5dd26337143ccc80650ca4860b3e5dbd73977464a36d48bc8e85845dc9e1bf61`.
* The checkout HEAD observed after the audit was `23259370b638e91b1f21515dbae21b98da8a0480`. Source hashes, rather than a mutable branch name, specify the files read.

All diagnostic artifacts owned by this audit have an `audit_` prefix. Its two written notes are this file and `CQ_ENTROPY_BRIDGE.md`. Other files in the same research directory belong to parallel investigations and are not represented as checked by these scripts. The rational-filter addendum separately identifies the written arguments independently reviewed and the exact-arithmetic certificate supplied by the parallel investigation; their observed hashes are recorded as addendum inputs in `audit_provenance.json`.

Commands run from the repository root:

```sh
python3 research/seven-site-reliable-closure/audit_entropy_routes.py
python3 research/seven-site-reliable-closure/audit_coherent_entropy_search.py --D 2 --starts 18 --iterations 500
python3 research/seven-site-reliable-closure/audit_coherent_entropy_search.py --D 3 --starts 12 --iterations 500
python3 research/seven-site-reliable-closure/audit_coherent_entropy_search.py --D 4 --starts 12 --iterations 500
python3 research/seven-site-reliable-closure/audit_resolvent_radial.py
python3 research/seven-site-reliable-closure/verify_rotation_limit.py
```

All six listed executions completed successfully. The entropy program produces `audit_entropy_routes.json` with the exact primal/dual checks and graph-partition enumeration. Each state search produces `audit_coherent_entropy_search_D*.json` plus `audit_coherent_entropy_best_D*.npz`. The radial check produces `audit_resolvent_radial.json` using exact rational arithmetic for the recurrences and moment expressions. The final command independently reran the parallel investigation's standard-library rotation checker and printed its successful result without overwriting its saved certificate. NumPy and SciPy are required for the LP and unitary searches. `audit_provenance.json` records the source and artifact hashes. No Lean formalization or hosted verification is claimed for these new research results. A numerical nonviolation is not a proof, and an entropy outer-cone witness is not a state construction.
