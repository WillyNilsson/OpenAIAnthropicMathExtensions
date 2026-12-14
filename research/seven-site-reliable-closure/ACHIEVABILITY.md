# Reliable seven-site GHZ achievability: constructive audit

Working date: 2026-12-14 (Europe/Stockholm). This note concerns the crossed seven-site Bell network, not the two-terminal assisted-distillation problem.

## Status and model

The terminals are A, B, C; the separate trusted helpers are r, s, p, q. The six outer bundles Ar, As, Bs, Bq, Cp, Cr each contain 2b Bell pairs. The inner bundles ps, qr, rs contain b each, and pq contains w. For n copies of the specified network, b=n and w=2n. A reliable protocol has fixed-size GHZ output and unconditional squared fidelity tending to one under arbitrary adaptive LOCC.

The source manuscript `notes/advantage.tex`, Theorem `firstfail` and the following two subsections, supplies the currently achieved rate 23/6, the unrestricted cut upper bound 4, and impossibility of exact full-size 4b output even on a positive-probability branch when w<3b. The accompanying `research/fluctuation-extensions/SEVEN_SITE_ASYMPTOTIC_BOUNDARY.md` explains why nonzero-success asymptotic tensor restriction does not close this interval.

**This constructive investigation has not yet supplied a reliable rate above 23/6 or a proof that 4 is achievable.** The new proved conclusions below rule out several apparent shortcuts. They do not constitute an unrestricted converse.

## 1. Prime-dimensional and finite-field Clifford coding has the same 23/6 ceiling

### Proposition

Replace every Bell pair by a maximally entangled pair of prime local dimension p, and ask for k GHZ states of that dimension using adaptive p-dimensional stabilizer operations. Then

\[
 6k\le 21b+w.
\]

More generally, if k is the requested count and kappa_p is the optimal exact stabilizer count, the optimal stabilizer squared fidelity is

\[
 p^{-\max(0,k-\kappa_p)}.
\]

Consequently odd-prime and finite-field prime-power stabilizer codes cannot improve the asymptotic 23/6 rate after measuring both resources and outputs in bits. The conclusion includes a change of alphabet supplied by converting many Bell qubits into maximally entangled qudit pairs, with asymptotically negligible rounding overhead. It is not a statement about arbitrary non-Clifford encodings.

### Why the characteristic-two sentence is not an obstruction

The source proof identifies the two endpoint forms of a Bell edge over F_2. Over F_p, orient each edge and use the anti-symplectic Bell identification

\[
 (x,z)\longmapsto(x,-z).
\]

The endpoint forms are then +M_e and -M_e. Thus internal edge terms cancel when the helper equations are added, over every characteristic. The desired GHZ label space is

\[
 V_*=X\oplus X^*\oplus X^*,\qquad
 (x,y_A,y_B,y_C),\quad y_A+y_B+y_C=0,
\]

where x is common to the three sites. The joint logical maps are injective. Local ancilla stabilizers are isotropic and disappear on taking the quotient; they do not supply extra nondegenerate directions. Every alternating form has even rank, and its quotient by its radical is symplectic in every characteristic, including characteristic two.

Here is the remaining overlap calculation, with signs retained. Number the ports 0,...,5 as Ar, As, Bs, Bq, Cp, Cr. Let the physical symplectic port spaces P_i have dimensions 2p_i, put q_i=2b-p_i>=0, and let delta=4b-k. Completing the three terminal logical spaces gives isotropic N_T of dimensions

\[
 \delta_T=p_i+p_{i'}-k=\delta-q_i-q_{i'},
\]

with N_T intersect P_i=0. Set N=N_A+N_B+N_C, d=dim N=3delta-sum_i q_i, K=Phi(V_*), H=K direct-sum N. Then H is Lagrangian in the sum of all six port spaces. Let eta:H->N denote projection along K, H_I=H intersect P_I and h_I=dim H_I.

For every port set I, the radical of the I-partial pairing on H is H_I direct-sum H_{I^c}. Consequently its rank is 2(sum_{i in I} p_i-h_I), and restricting to K loses at most

\[
 2\bigl(d-\dim\eta(H_I+H_{I^c})\bigr).
\]

These are statements about alternating bilinear forms and do not use p=2. Put W={3,4}, L={0,5,3}, R=L^c, e=dim pr_{BC} eta(H_W), and j=dim eta(H_L+H_R). The signed cut equations give the same physical rank bounds 4b for W and 2(b+w) for L. Therefore

\[
 h_W\ge 2b-2\delta+q_2+q_5+e,
\]
\[
 h_L\ge 5b-w-3\delta+q_1+q_2+q_4+j.
\]

For each port let V_i be the logical Z-label subspace with a lift supported on that port, and put a_i=dim V_i. Such a lift is unique because N_T intersect P_i=0. Opposite terminal ports satisfy a_i-p_i=a_{i'}-p_{i'}. A check supported on W has B label z and C label -z. Thus H_W is isomorphic to I_0=V_3 intersect V_4: the minus sign changes no linear subspace. Write

\[
 c_C=\dim(I_0\cap V_5),\qquad c_B=\dim(I_0\cap V_2).
\]

For z in I_0 intersect V_5, subtract the L-supported check (B_3:z,C_5:-z) from the W-supported check (B_3:z,C_4:-z). The identical B_3 lifts cancel; the difference belongs to N_C and depends injectively on z. For z in I_0 intersect V_2, comparison with the R-supported check (B_2:z,C_4:-z) similarly gives an injection into N_B. The two difference spaces are independent. Applying pr_{BC} eta preserves them and places them in the sum of the images of H_W and H_L+H_R. Hence

\[
 c_B+c_C\le e+j.
\]

Let D_L=dim(V_0+V_5+V_3) and D_R=dim(V_1+V_2+V_4). Then

\[
 D_L\ge a_5+h_W-c_C,\qquad D_R\ge a_2+h_W-c_B.
\]

A check on L has common x annihilating the omitted-port Z spaces, giving x-image dimension at most k-D_R. Its x=0 kernel has dimension a_0+a_5+a_3-D_L; the relevant constraint is the signed-field-independent equation z_A+z_B+z_C=0. Thus

\[
\begin{aligned}
 h_L&\le k-D_R+a_0+a_5+a_3-D_L\\
 &\le k+a_0+a_3-a_2-2h_W+c_B+c_C\\
 &\le 2b+3\delta+j.
\end{aligned}
\]

Comparison with the lower bound on h_L gives 3b-w<=6delta, hence the proposition.

The pullback proof also extends: a local Pauli measurement replaces S_0 by (S_0 intersect p^perp)+span(p); choose r with [r,p]=1 and use v -> v-[r,v]p. This preserves all local alternating pairings. Nondegeneracy supplies arbitrary p-th-root Pauli phases. The shortening argument in the source is linear algebra over a field and remains unchanged. For pure stabilizer projectors, character orthogonality makes the overlap zero or p^{-r}, where r is the codimension of their common label subspace. Shortening therefore proves the stated fidelity bound branch by branch, and hence after averaging an adaptive protocol.

A finite-field prime-power q=p^s alphabet is covered by its underlying prime-dimensional Pauli representation on s p-level systems (allowing all F_p-linear Clifford operations is at least as permissive as F_q-linear ones). In the converse teleportation construction, use the conjugate target Pauli on the unretained Bell half so that the local pairings cancel in odd characteristic.

**Scope boundary:** cyclic Z_{p^s} Weyl/Clifford formalisms are not the same as finite-field F_{p^s} formalisms. The field proof above does not by itself settle their arbitrary adaptive measurement protocols. The overlap calculation suggests an extension using finite-abelian-group cardinalities, but pullback through nonprimitive Pauli measurements needs a separate proof: the choice [r,p]=1 may fail. No cyclic-composite construction improving 23/6 was found or claimed. An arbitrary non-Clifford distillation appended to a finite-field Clifford intermediate state is likewise outside the asserted stabilizer optimum; ordinary conversion of an already distilled GHZ alphabet is included.

### Literature scope

Bravyi, Fattal and Gottesman, *GHZ extraction yield for multipartite stabilizer states*, J. Math. Phys. 47, 062106 (2006), [quant-ph/0504208](https://arxiv.org/abs/quant-ph/0504208), establish GHZ tensor-factor extraction under local unitaries from a fixed stabilizer state and the three-party stabilizer normal form. They do not optimize arbitrary adaptive measurements by the four separated helpers.

Englbrecht, Kraft and Kraus, *Transformations of Stabilizer States in Quantum Networks*, Quantum 6, 846 (2022), [arXiv:2203.04202](https://arxiv.org/abs/2203.04202), study party-local Clifford equivalence and decomposition, including prime-dimensional extensions. Their theorem does not assert unrestricted LOCC optimality for the present problem. The signed proof above is what closes the alphabet loophole here.

## 2. A sharp cost for the straightforward distributed Bell-label circuit

The original unsplit six-site construction makes a helper perform a Bell transform on two d-dimensional inputs and coherently copy the d^2-valued label to both neighboring recipients. Splitting that helper between p and q suggests compressing this local subroutine. Its exact communication cost is, however, already forced by a bipartite cut.

Let {|B_z>: z=1,...,d^2} be any orthonormal maximally entangled basis of two d-dimensional inputs. Consider the isometry

\[
 |B_z\rangle_{pq}\longmapsto |z\rangle_{P}|z\rangle_{Q},
\]

where p must retain P and q must retain Q. Include arbitrary local work registers that are reset/discarded after the output is fixed. Give the input at p a maximally entangled reference S on p's side, and the input at q a reference R on q's side. These references are inaccessible to the implementation. The normalized Choi output is

\[
 |\Omega\rangle
 =\frac1d\sum_{z=1}^{d^2}|z\rangle_P|z\rangle_Q
                         |B_z^*\rangle_{SR}.
\]

Across PS:QR it has exactly d^3 equal Schmidt coefficients: different z occupy orthogonal local label sectors, and within each sector |B_z^*> contributes d equal coefficients. Its entanglement entropy is 3 log_2 d. The input-reference Bell pairs are local to the two sides of this cut.

**Cost proposition.** Exact deterministic LOCC simulation of this coherent Bell-label-copy isometry requires at least 3 log_2 d shared ebits across p:q. Three maximally entangled d-dimensional pairs suffice; equivalently the Bell-qubit cost is ceil(3 log_2 d), with the usual asymptotic rate 3 log_2 d. For n copies, a protocol using w ebits and no additional nonlocal resource has squared process fidelity on this test input at most

\[
 F_{\rm test}\le \min\{1,2^w/d^{3n}\}.
\]

Proof: initial Schmidt rank across PS:QR is at most 2^w, and a product Kraus branch cannot increase it. Its squared overlap with a maximally entangled state of Schmidt rank d^{3n} is at most 2^w/d^{3n}. Average over all branches. For achievability, teleport the input at p to q (log d ebits), perform the Bell transform, and coherently transmit a copy of the d^2-valued basis label back to p (2 log d ebits). All logs and counts are asymptotic entanglement units if d is not a power of two.

For the qubit circuit this means three pq ebits per full copy; at w=2n the test fidelity of an attempted implementation of n copies is at most 2^{-n}. A different protocol acting jointly on the references/other helpers is not covered. The proposition therefore rules out compression of this specific subroutine, not general seven-site protocols.

The argument is independent of whether the maximally entangled basis comes from Pauli operators, a non-Abelian nice error basis, or another unitary error basis. Replacing the label group in the same split-helper subroutine cannot reduce its 3 log d cost.

## 3. Merging and classical network-coding routes

### Whole-helper merging

Before using pq, helper p holds 2n qubits on Cp and n on ps, each maximally mixed and externally referenced. These 3n input qubits cannot be Schumacher-compressed below 3n qubits. If the pq entanglement is included in the state to be merged, the conditional entropy is

\[
 S(p|q)=3n-2n=n.
\]

Thus the state-merging rate is **n additional ebits**, after accounting for the existing 2n pq ebits; it is not n total. Counting the pq pairs both as side information and as an unused teleportation supply would count the same resource twice. This calculation concerns merging p's whole state into q. It does not exclude a different interactive protocol that modifies the other systems first.

### Single-source coherent classical multicast

A protocol whose underlying data flow is an ordinary classical multicast from one source, with one symbol per used directed edge and with only reversible classical coding followed by Fourier erasure to make it coherent, cannot create a rate above the separate-link classical key capacity 15/4 here. Indeed the underlying multicast can be run with private classical edge messages: use each measured Bell pair as a one-time-pad bit for that message. Uniform source data then constitute a key shared by A,B,C and hidden from the public transcript. A rate exceeding 15/4 would contradict the established classical formula. This argument includes nonlinear classical multicast codes and arbitrary alphabets, provided they have precisely this data-flow form. The genuinely quantum helper-triangle circuit is outside this family.

The 15/4 conclusion here follows from the operational classical reduction itself; no directed-flow relaxation is being treated as an unrestricted quantum converse.

## 4. An operational non-stabilizer search

This search optimizes an actual normalized LOCC protocol, including every measurement outcome. It does not optimize the overlap of a postselected tensor restriction.

### Classical source evaluator

Write H={r,s,p,q}. On the five internal Bell pairs the pure state, with r and s of dimension 4 and p and q of dimension 8, is

\[
 |\psi\rangle=2^{-5/2}\sum_{x,y,z,u,v\in\{0,1\}}
 |y,z\rangle_r|x,z\rangle_s
 |x,u,v\rangle_p|y,u,v\rangle_q.
\]

First let each helper choose an arbitrary orthonormal measurement basis, described by a unitary U_h. All bases have complete projective measurements, and no outcome is discarded. Let X_H be the joint helper outcome. Measure the twelve outer Bell pairs in a common basis, giving independent shared pad bits on their endpoints. Denote the complete classical observation at each of the seven sites by Z_v.

For A_0={A,B,C}, set

\[
 R_{\rm CO}(A_0)=\min_{R_v\ge0}\sum_v R_v
\]

subject to

\[
 \sum_{v\in B}R_v\ge H(Z_B\mid Z_{V\setminus B})
 \quad(\varnothing\ne B\subset V,\ A_0\nsubseteq B).
\]

These are the simultaneous Slepian-Wolf constraints that let each of A,B,C reconstruct the whole source. Privacy amplification then achieves

\[
 R_{\rm key}=H(Z_V)-R_{\rm CO}(A_0).
\]

This is in fact the exact classical secret-key capacity of the fixed measured source with trusted helpers, by Csiszár and Narayan, *Secrecy Capacities for Multiple Terminals*, IEEE Transactions on Information Theory 50(12), 3047–3061 (2004), [author-hosted primary paper](https://user.eng.umd.edu/~prakash/Csiszar%20%26%20Narayan-IT%202004.pdf), Theorem 1. It is an achievable rate for the original quantum resource. The pure-source key-to-GHZ conversion in the source manuscript makes this rate a reliable GHZ rate as well. This use of classical omniscience is not a reduction of arbitrary quantum protocols to classical protocols.

For the fixed-basis family, the LP requires only the sixteen entropies of helper subsets:

\[
 H(Z_V)=12+H(X_H),
\]
\[
 H(Z_B\mid Z_{V\setminus B})
 =c_{\rm out}(B)+H(X_H)-H(X_{H\setminus B}),
\]

where c_out(B) counts outer pad bits whose two endpoints both lie in B.

The extended family uses four of the outer pad bits as private measurement settings, one at each helper, on Ar, As, Cp, Bq respectively. If T denotes these settings, helper h uses U_h(T_h). Settings remain part of the classical source and are not given to the listener for free. Let T_vis(B^c) be the settings known to an endpoint outside B, and let c_unsel(B) count only the other eight outer pad bits internal to B. Then

\[
 H(Z_V)=8+H(T,X_H),
\]
\[
 H(Z_B\mid Z_{V\setminus B})
 =c_{\rm unsel}(B)+H(T,X_H)
 -H(T_{\rm vis}(B^c),X_{H\setminus B}).
\]

This includes local basis choices depending on genuinely private inputs and therefore does not assume a Bell-local classical hidden-variable model for the helper outcomes. It still excludes general adaptive quantum interaction, general POVMs, and joint quantum operations across copies.

### Completed searches and limits

The first pilot used 500 random local Clifford bases and 12 continuous-unitary optimization runs, up to 80 steps each. The wider fixed-basis run, seed 20261214, used **5,000 random local Clifford bases and 60 continuous-unitary runs**, up to 160 steps each. The pilot and wider run share a seed, so the pilot's 500 Clifford draws are a prefix of the 5,000-draw run; they are not 5,500 distinct sampled bases. Their later continuous optimization runs differ. The best floating-point rate was 3.7500000000000053, agreeing with the exact computational-basis baseline 15/4 within numerical precision. The private-setting run, seed 20261215, used **150 random pairs of local Clifford bases and 7 continuous-unitary runs**, up to 80 steps each. It likewise reached 15/4 and supplied no improvement.

The continuous optimization acts on full complex unitary matrices; it is not restricted to Clifford parameters. It uses the optimal LP dual to differentiate the entropy objective, followed by a unitary Riemannian gradient step with a line search on the actual rate. Directional derivatives were independently checked by finite differences in both models. Probability normalization and the LP inequalities were checked at each recorded best point. An independent audit also checked both conditional-entropy formulas, the recipient-specific union of Slepian-Wolf constraints, and the complete-measurement normalization. These checks verify implementation consistency; they do not prove global optimality or certify any capacity upper bound.

**Strongest reliable rate achieved remains the pre-existing 23/6 protocol.** These searches did not even improve the 15/4 classical baseline within the searched measurement families. The negative numerical result gives no universality inference about non-stabilizer block coding.

Reproducible files in this directory:

- `helper_measurement_omniscience_search.py`: fixed-basis operational evaluator and search.
- `helper_measurement_omniscience_results.json`: 500/12 pilot record.
- `helper_measurement_omniscience_results_wide.json`: 5,000/60 record, including the best basis matrices and optimization histories.
- `private_setting_measurement_search.py`: four-private-setting extension.
- `private_setting_measurement_results.json`: 150/7 record, including the best matrices and optimization histories.
- `achievability_verification.json`: saved derivative checks, exact-baseline check and source hashes.

### Other assistance theorems do not supply a missing construction

Smolin, Verstraete and Winter, *Entanglement of assistance and multipartite state distillation*, Physical Review A 72, 052317 (2005), [quant-ph/0505038](https://arxiv.org/abs/quant-ph/0505038), Theorem 3, give the min-cut entropy formula for distilling **bipartite** EPR entanglement with multiple helpers. Their Theorem 2 gives, for a tripartite pure state and a chosen pure decomposition of its AB marginal, a simultaneous GHZ rate min{S(A),S(B)}-E and AB-EPR rate E, where E is the average ensemble entanglement. Neither theorem states that three-terminal GHZ yield equals the bipartite min cut. Applying the first theorem twice would consume overlapping resources and does not provide two free four-ebit links.

## 5. Comparison with the triangle conversion problem

A general theorem that every pure Bell graph reaches its smallest bipartite cut as a reliable GHZ rate would already be false. The triangle of one Bell pair on each of AB, AC, BC has bipartite min cut two, but reliable GHZ capacity 3/2. Current primary preprints give that exact result: Shekhar and Elkouss, *An Entanglement Monotone for GHZ Distillation*, [arXiv:2611.37558](https://arxiv.org/abs/2611.37558), Theorems 2.1 and 2.2 ([inspected primary-paper PDF](https://zga-arxiv.unionpdf.com/pdf/2611.37558)); and Ishihara, Roga and Takeoka, *Fundamental limits of multipartite entanglement and common key distribution in quantum networks*, [arXiv:2611.38674](https://arxiv.org/abs/2611.38674), Theorem 2 and Supplementary equation (S137) ([inspected primary-paper PDF](https://zga-arxiv.unionpdf.com/pdf/2611.38674)). These are statements about deterministic/vanishing-error LOCC, including all outcomes, not merely nonzero-probability restrictions. Thus it would be inaccurate, as of this checkpoint, to present the triangle's reliable rate as still unresolved in the available primary literature.

There is a precise comparison with the seven-site graph, but it does not yield a stronger theorem. Coarsen its sites into

\[
 \{A,r,s\},\qquad\{B,q\},\qquad\{C,p\}.
\]

The crossing Bell supplies become a three-party triangle with

\[
 (c_{AB},c_{AC},c_{BC})=(3,3,2).
\]

Its capacity is four: pack two A-centered trees, one B-centered tree, and one C-centered tree. This consumes all eight crossing pairs and yields four GHZ states. This coarsening grants free joint operations inside each displayed group. Such operations are not available to the original seven separated sites. The construction is therefore an exact protocol for an enlarged task and an upper-bound comparison, not a seven-site achievability proof.

The natural reverse resource simulation also has an exact accounting. Take three cyclic relabelings of the displayed grouping. Their crossing demands add to eight Bell pairs on each of AB, AC, BC. Starting from eight copies of the ordinary three-Bell triangle, the three physical parties can therefore simulate three copies of the seven-site resource: each party locally prepares the Bell edges internal to its virtual group, and uses the supplied cross-party pairs for the remaining edges. It then runs the seven-site protocol on the virtual sites. Consequently, any reliable seven-site rate R implies only

\[
 C_{\rm triangle}\ge \frac{3R}{8}.
\]

At R=4 this gives 3/2, exactly the already achievable triangle rate. Conversely the triangle upper bound recovers R<=4. This reduction neither rules out reliable rate four nor shows that solving the seven-site problem would solve a harder unresolved triangle conversion. No such hardness reduction was established in this investigation. The additional issue is whether the separate helpers can implement, at full asymptotic rate, the coordination that the grouped-party protocol receives for free.

## 6. Remaining constructive opening

A new reliable protocol must do more than coherify an ordinary multicast, change a Clifford alphabet, or simulate the original split-helper Bell-copy subroutine with fewer ebits. Possible genuinely different mechanisms include non-stabilizer helper measurements followed by multipartite block distillation, or a distributed isometry which does not preserve the unsplit Bell-label map. A tensor restriction is insufficient until its normalization, all measurement outcomes, corrections, and unconditional output fidelity are supplied.

The result of the present audit remains

\[
 23/6\le C_{\rm GHZ}^{\rm LOCC}\le4.
\]

This statement will be updated only if an explicit reliably normalized construction or a new unrestricted converse is established.
