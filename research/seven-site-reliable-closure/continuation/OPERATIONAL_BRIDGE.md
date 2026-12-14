# What an entropy theorem does, and does not, transfer to reliable GHZ protocols

14 December 2026. Research directed by Willy Nilsson; derivations by ChatGPT.

**Status.** The unrestricted reliable rate remains in `[23/6, 4]`. This note proves a probability-sensitive strong converse with rate ceiling `47/12` for protocols whose fully refined terminal maps are partial monomial matrices. It also gives an operational corollary of the entropy theorem in `ENTROPY_GENERAL.md` and an explicit normalized terminal instrument that defeats a natural entropy-budget transfer argument. These results do not close the unrestricted rate gap. The source checkpoint, including its published files, is unchanged.

All logarithms are base two. A normalized pure state is identified with its density operator when an entropy is taken.

## 1. The operational issue that remains after proving a coherent entropy inequality

For `n` copies of the seven-site resource, put

\[
D=4^n,\qquad M=D^2=2^{4n}.
\]

The six terminal ports, each of dimension `D`, are

\[
(A_r,A_s,B_s,B_q,C_p,C_r).
\]

The crossed cut and three disjoint pair cuts are

\[
L=A_rB_qC_r,\quad R=A_sB_sC_p,
\qquad U=A_rC_r,\quad V=A_sB_s,\quad W=B_qC_p.
\]

A normalized pure state obtained by contracting separate helper bras, **before terminal maps**, satisfies

\[
\operatorname{rank}\rho_U,\operatorname{rank}\rho_V,
\operatorname{rank}\rho_W\le D,
\qquad \operatorname{rank}\rho_L\le D^{3/2}.
\tag{1}
\]

Consequently `S(W) <= log D` and `S(L) <= 3 log D / 2` at that stage. These rank constraints are not invariants of operations mixing the two ports at a terminal.

An entropy inequality for locally encoded GHZ vectors constrains the target orbit. It does not by itself constrain arbitrary normalized helper states followed by terminal filters. Two separate transfers would be needed:

1. A version valid for `K <= M`, including `K/M = exp(-o(n))`.
2. A probability-sensitive argument through arbitrary terminal operations, with all branches retained.

Section 2 resolves the first issue for the controlled product-basis class, including nonuniform label weights. Section 4 shows that small recipient-cut entropy losses do not resolve the second issue, even for positive terminal filters of constant probability.

The distinction matters in the branch normalization used in `notes/advantage.tex`. Refined branches have the form

\[
|\psi_j\rangle=\sqrt{u_j}
 (G_{A,j}\otimes G_{B,j}\otimes G_{C,j})|\phi_j\rangle,
\qquad \|G_{T,j}\|_{\rm HS}^2=M,
\tag{2}
\]

where both `sum_j u_j = 1` and `sum_j ||psi_j||^2 = 1`. The numbers `u_j` are probabilities for an auxiliary source; the actual branch probabilities are `p_j = ||psi_j||^2`. Neither a proof on a selected branch nor a proof using the `u_j` average as if it were the `p_j` average is sufficient.

## 2. Entropy input: one controlled terminal is sufficient

The initial calculation for two controlled product bases extends further. The companion note `ENTROPY_GENERAL.md` proves the following stronger statement, which has been independently audited in this operational thread.

Let `I` be any retained subset of the labels `(s,t)`. At `B`, assume only

\[
|b_{st}\rangle=|s\rangle_{B_s}|u_t^{(s)}\rangle_{B_q},
\]

where the retained vectors `u_t^(s)` are orthonormal for each fixed `s`. Let `a_st` and `c_st` be arbitrary orthonormal families on their respective two-port terminal systems. In particular, `c_st` need not be controlled or product. For any probability distribution `p_st` supported on `I`, define

\[
|\Gamma_p\rangle=
\sum_{(s,t)\in I}\sqrt{p_{st}}\,
 |a_{st}\rangle|b_{st}\rangle|c_{st}\rangle.
\tag{3}
\]

The entropy theorem gives

\[
\boxed{S(L)+2S(W)\ge H(p)+S(B_q)+S(C_p)
                         \ge 3H(p)-2\log D.}
\tag{4}
\]

For uniform weights on any `K` retained labels,

\[
\boxed{S(L)+2S(W)\ge3\log K-2\log D.}
\tag{5}
\]

There is no full-basis, rectangular-support, or uniform-weight assumption. Thus (5) covers `K/D^2 = exp(-o(log D))` within this class. In rectangular port dimensions, the last correction in (4) becomes `log dim(B_s) + log dim(C_r)`.

For clarity, the key independently checked step is as follows. On the auxiliary classical-label ensemble, set `h_L=H(X|B_q C_r)`, `h_R=H(X|B_s C_p)`, and `e_C=sum_st p_st S((c_st)_{C_p})`. Measuring `B_s=S` makes the conditional `A_s C_p` marginal separable, because the controlled vectors `u_t^(s)` eliminate cross terms. Entropy concavity, data processing, and the cq chain rules give

\[
S(L)\ge H(p)+e_C-h_L-h_R,
\qquad
h_R\le S(W)-S(C_p),
\qquad
h_L\le S(W)-S(B_q)+e_C.
\]

The `e_C` terms cancel, giving the first inequality in (4). Since `S(B)=S(C)=H(p)`, subadditivity supplies the second. The companion note contains the complete proof and the exact definitions of the cq marginals.

Both earlier full-size equality examples remain included. The smaller-target correction is necessary: with the `D` labels `(i,i)` and codewords `a_i=|i,0>`, `b_i=|i,0>`, `c_i=|0,i>`, uniform weights give `S(L)=log D`, `S(W)=0`, and equality in (5). Controlled complete bases realizing the selected `B` vectors are obtained by cyclic shifts.

This statement still does not cover arbitrary orthonormal `B,C` families simultaneously. More importantly for the operational question, it is a theorem about the vector (3), not about a general helper state that may later be filtered into such a vector.

## 3. Two operational converses with precise restrictions

### 3.1 Helpers first, followed by a one-controlled-terminal preparation

Suppose a protocol finishes the helpers' measurements before its terminal distillation stage. Suppose, in addition, that every normalized pure state in the announced helper ensemble belongs to the class (3), in the physical port decomposition to which (1) applies.

Combining (1) and the one-controlled-terminal bound (4) gives, branch by branch,

\[
3H(p)\le S(L)+2S(W)+2\log D
\le \frac{11}{2}\log D=11n.
\tag{16}
\]

The entropy across `A:BC` of (3) is exactly `H(p)`. Subsequent arbitrary LOCC at the three terminals cannot increase its average bipartite entanglement. Thus this restricted preparation class has reliable GHZ yield at most `11/3` bits per source copy.

Here is an explicit unconditional-error argument. For a terminal output state `rho` on `K x K x K` registers, assume squared fidelity at least `1-epsilon` with `GHZ_K`. Put `t=sqrt(epsilon) <= 1/2`. Entropy continuity for `rho_BC`, and pinching into the target vector and its orthogonal complement for `rho`, give

\[
S(\rho_{BC})\ge (1-2t)\log K-h_2(t),
\qquad
S(\rho)\le 3\epsilon\log K+h_2(\epsilon).
\tag{17}
\]

The second bound uses `epsilon <= 1/4`, which follows from the stated bound on `t`. Concavity of conditional entropy in any pure-state decomposition implies

\[
E_F(A:BC)_\rho\ge S(\rho_{BC})-S(\rho).
\]

On the other hand, convexity and LOCC monotonicity of bipartite entanglement of formation give `E_F(rho) <= 11n/3` from the full announced helper ensemble and (16). Therefore

\[
(1-2\sqrt\epsilon-3\epsilon)\log K
 \le \frac{11n}{3}+h_2(\sqrt\epsilon)+h_2(\epsilon).
\tag{18}
\]

Taking `epsilon -> 0` proves the stated reliable-rate ceiling under the preparation hypothesis. This uses all outcomes and permits arbitrary later terminal operations.

This is deliberately a restricted corollary. Its ceiling lies below the known unrestricted achievable rate `23/6`; hence the preparation hypothesis cannot contain that known construction. It does not upper-bound arbitrary helper ensembles, arbitrary interleavings of helper and terminal operations, or the actual unrestricted capacity.

### 3.2 A probability-sensitive strong converse for partial monomial terminal maps

This second restriction concerns the terminal maps, rather than the prepared helper states. Helpers may perform arbitrary quantum operations and arbitrary adaptive classical communication. Helper and terminal operations may be interleaved.

**Definition.** A partial monomial matrix has at most one nonzero entry in every row and every column. Require that there is a complete refinement of the protocol into one product Kraus branch per recorded history and discarded-register readout, such that each terminal Kraus matrix has this form in the designated product bases of its physical input ports and in the output basis defining the fixed target `GHZ_K`. The condition applies to the complete `K x M` terminal matrix, including all outcome corrections and discarded-register readouts. Nonzero entries may have arbitrary complex values. Classical permutations, diagonal filters and phases are allowed; coherent addition of distinct input basis vectors into one output amplitude is excluded. No such restriction is placed on any helper's Kraus operators. This is an explicit restriction, not a choice that is asserted to be without loss of generality; coverage of the known `23/6` construction has not been established here.

**Theorem 2.** Let `chi` and `D` be the preterminal helper-rank bounds in (1), put `M=D^2`, and assume `K <= M`. Every protocol satisfying this partial-monomial terminal condition has unconditional squared GHZ fidelity

\[
\boxed{F\le\min\left\{1,\frac{D^2}{K}
                    \left(\frac\chi{D^2}\right)^{1/12}\right\}.}
\tag{M1}
\]

For the physical seven-site resource, `D=4^n` and `chi=2^{3n}`. Thus

\[
\boxed{F\le\min\{1,2^{(47/12)n-\ell}\},
       \qquad K=2^\ell.}
\tag{M2}
\]

In particular, every fixed rate greater than `47/12` has exponentially vanishing fidelity in this terminal class. Reliable rate `4` would therefore require terminal contractions outside this class. This is a restricted operational converse, not an unrestricted upper bound and not a claim that the restricted ceiling is achievable.

#### Helper lemma

The monomial filter argument in `ENTROPY_ADVERSARY.md` proves the sharp estimate

\[
|\langle\phi,\Gamma\rangle|^2
 \le \frac{D^2}{N}\left(\frac\chi{D^2}\right)^{1/3}
\tag{M3}
\]

for every normalized helper state satisfying `rank_W <= D`, `rank_L <= chi`, and every `N`-label monomial GHZ encoding. A monomial encoding uses a distinct computational-basis vector for every local label at each terminal, with arbitrary phases. Importantly, it may use any retained subset of `N <= M` labels.

For a self-contained verification, set `T=(N/D)rho_W^Gamma`; it is diagonal. For `tau>0`, use the clipped filter `f_tau(t)=min(t/tau,1)` and its complement `g_tau(t)=(1-t/tau)_+`. Entrywise positivity in the monomial basis gives

\[
\|\mathcal M(f_\tau(T)\Gamma)\|_\infty
 \le\frac1\tau\|\mathcal M(T\Gamma_{\rm abs})\|_\infty
 \le\frac1{\tau\sqrt N}.
\]

The last inequality is the first-moment matrix estimate in the source; it also follows by bounding the row and column sums of this nonnegative matrix. The `L`-rank restriction therefore bounds the high part by `sqrt(chi/N)/tau`. If `P` projects onto the `W` support of `phi`, then `rank P <= D`. Since `max_{t>=0} t g_tau(t)^2=4 tau/27`,

\[
|\langle\phi,g_\tau(T)\Gamma\rangle|^2
\le\operatorname{Tr}P g_\tau(T)^2\rho_W^\Gamma
\le\frac{4D^2\tau}{27N}.
\]

Writing `r=chi/D^2`, choose `tau=3r^{1/3}`. The two amplitude bounds sum to

\[
\left(\frac23+\frac13\right)
 \frac D{\sqrt N}r^{1/6},
\]

which proves (M3). This uses a proven monomial positivity property and does not assume the false unrestricted rational-filter hypothesis.

A useful consequence of (M3) is an `l1` bound. Let `(x_Ai,x_Bi,x_Ci)` be any computational matching: each of the three local coordinate lists is separately distinct. Put `c_i=|<x_Ai,x_Bi,x_Ci|phi>|`. Choose phases of the monomial GHZ vector to align these amplitudes and apply (M3) with the actual number `N` of matched labels. The `N` dependence cancels:

\[
\boxed{\sum_i c_i\le B:=D r^{1/6}.}
\tag{M4}
\]

#### Direct transfer through all terminal branches

Use the exact normalization (2), and write `p_j=||psi_j||^2`. Both `sum_j p_j=1` and `sum_j u_j=1` are retained. For any branch with `u_j>0`, each output diagonal coordinate `|i,i,i>` has either zero amplitude or a unique input triple `(x_Ai,x_Bi,x_Ci)`, because terminal matrices have at most one nonzero per row. Distinct active output labels yield distinct local input coordinates, because there is at most one nonzero per column. Hence the active triples form a matching to which (M4) applies.

Drop the branch subscript temporarily. Write the normalized terminal entries as `g_Ai,g_Bi,g_Ci`, and set

\[
z_i=c_i|g_{Ai}g_{Bi}g_{Ci}|.
\]

The Hilbert--Schmidt normalization and the actual branch probability imply

\[
\sum_i|g_{Ti}|^2\le M\quad(T=A,B,C),
\qquad
\sum_i z_i^2\le p/u.
\tag{M5}
\]

The second bound holds because `u sum_i z_i^2` is exactly the total output probability on the selected diagonal coordinates, a subset of the full branch norm. This is the step that would fail for a general terminal matrix with coherent multiple-input contributions.

Apply Holder's inequality with reciprocal exponents `3/8,1/4,1/8,1/8,1/8` to

\[
z_i=(z_i^2)^{3/8}c_i^{1/4}
 |g_{Ai}|^{1/4}|g_{Bi}|^{1/4}|g_{Ci}|^{1/4}.
\]

Using (M4)--(M5),

\[
\sum_i z_i
 \le(p/u)^{3/8}B^{1/4}M^{3/8}.
\]

The squared overlap of this unnormalized branch with the fixed target is therefore

\[
|\langle\mathrm{GHZ}_K|\psi\rangle|^2
\le\frac uK\left(\sum_i z_i\right)^2
\le u^{1/4}p^{3/4}\frac{B^{1/2}M^{3/4}}K
= u^{1/4}p^{3/4}\frac{D^2}K r^{1/12}.
\tag{M6}
\]

If `p=0`, the branch contribution vanishes. Branches with `u=0` vanish under the factorization (2). Summing (M6) over the complete ensemble, including zero-actual-probability branches with positive replacement probability, gives

\[
F\le\frac{D^2}K r^{1/12}
\sum_j u_j^{1/4}p_j^{3/4}
\le\frac{D^2}K r^{1/12}
 \left(\sum_j u_j\right)^{1/4}
 \left(\sum_j p_j\right)^{3/4}.
\]

Both sums equal one, proving (M1), and the physical parameters give (M2). Countable ensembles follow by the same Holder inequality for nonnegative series; a continuous outcome version uses the corresponding integrals.

This proof does not replace actual probabilities by auxiliary ones. It explicitly couples them through `u_j^{1/4}p_j^{3/4}`. It also does not rely on an entropy-continuity estimate or on `K/M` being bounded away from zero. The result remains valid for `K/M=exp(-o(n))`, in which regime fidelity decays as `2^{-n/12+o(n)}`.

## 4. A normalized positive-filter counterexample to entropy-budget transfer

A tempting intermediate claim is that terminal operations losing `o(n)` entanglement across the three recipient cuts can change the crossed-cut entropy by only `o(n)`, after harmless local unitaries have been stripped off. The following instrument disproves that claim. Its Kraus operators are already positive projections; no polar-unitary component causes the effect.

The symmetric/antisymmetric mechanism is established prior art. Christandl and Winter, *Uncertainty, Monogamy and Locking of Quantum Correlations*, [quant-ph/0501090](https://arxiv.org/abs/quant-ph/0501090), Proposition 7 and Corollary 10, use the same projectors and probabilities to prove locking of entanglement of purification. The calculation here implements that mechanism in the seven-site resource and evaluates its crossed-cut spectrum and recipient entropy balance. It is not a discovery of locking itself.

### 4.1 An actual helper-preparable input

Write `d=D` and start with

\[
|\phi_0\rangle=
 |\Phi_d\rangle_{A_rC_r}
 \otimes|\Phi_d\rangle_{A_sB_s}
 \otimes|\Phi_d\rangle_{B_qC_p}.
\tag{19}
\]

This is obtained deterministically, with announced Pauli corrections, from the seven-site resource: `r` swaps the `Ar,Cr` Bell links, `s` swaps the `As,Bs` links, and `p,q` swap the path `C-p-q-B`. The `pq` edge has the required `D`-dimensional Bell resource. The other inner links can be measured and discarded. No two helpers are given a joint operation.

The `U,V,W` marginals of (19) are pure. Across `L:R`, only the `B_q C_p` Bell pair crosses the cut. In particular,

\[
\operatorname{rank}\rho_U=
\operatorname{rank}\rho_V=
\operatorname{rank}\rho_W=1,
\quad
\operatorname{rank}\rho_L=d,
\quad
S(L)_{\phi_0}=\log d.
\tag{20}
\]

All three recipient marginals are `I/d^2`, with entropy `2 log d`.

### 4.2 Terminal measurement and its exact probabilities

At `A`, let `F` swap the two `d`-dimensional ports, and measure

\[
P_+=\frac{I+F}{2},\qquad P_-=\frac{I-F}{2}.
\tag{21}
\]

These are orthogonal positive projections and satisfy `P_+ + P_- = I`. The outcome probabilities and projector ranks are

\[
p_\pm=\frac{d\pm1}{2d},
\qquad r_\pm=\frac{d(d\pm1)}2=d^2p_\pm.
\tag{22}
\]

The normalized branch states are

\[
|\phi_\pm\rangle=p_\pm^{-1/2}(P_\pm\otimes I)|\phi_0\rangle.
\tag{23}
\]

They have `S(A)=log r_+` or `log r_-`. Since
`Tr_{A_r} P_+ = (d+1)I/2` and
`Tr_{A_r} P_- = (d-1)I/2`, and likewise on the other port, the `B_s,C_r` single-port marginals remain `I/d`. The untouched `B_q C_p` Bell pair is a tensor factor. Hence

\[
S(B)_{\phi_\pm}=S(C)_{\phi_\pm}=2\log d.
\tag{24}
\]

The total average loss across the three recipient cuts is exactly

\[
\begin{aligned}
\Delta_{\rm rec}
&=\sum_{T=A,B,C}
 \left[S(T)_{\phi_0}-\sum_\nu p_\nu S(T)_{\phi_\nu}\right]\\
&=2\log d-\sum_\nu p_\nu\log(d^2p_\nu)
 =h_2(p_+)\le1.
\end{aligned}
\tag{25}
\]

The outcomes have constant, approximately one-half probability. The retained rank at `A` is approximately `M/2`; the loss is not hidden in a rare branch or an exponentially small output space.

### 4.3 Exact crossed-cut spectrum

Ignore the spectator Bell pair `B_q C_p` momentarily. Flatten the four-port branch vector across `A_r C_r : A_s B_s`. Put `e=vec(I_d)/sqrt(d)` and let `J` be the swap matrix on the resulting `d^2`-dimensional index space. Thus `J e=e` and `J` is unitary. The normalized flattening is

\[
X_\pm=\frac{ee^{\mathsf T}\pm J/d}{2\sqrt{p_\pm}}.
\tag{26}
\]

The one-dimensional subspace spanned by `e` and its orthogonal complement reduce this matrix. Its squared singular values are exactly

\[
\left\{p_\pm,
\quad
\underbrace{\frac1{2d(d\pm1)},\ldots,
\frac1{2d(d\pm1)}}_{d^2-1\ \text{terms}}\right\}.
\tag{27}
\]

Consequently, the extra crossed entropy in branch `+` or `-` is

\[
E_\pm=h_2(p_\pm)+(1-p_\pm)\log(d^2-1).
\tag{28}
\]

Restoring the spectator Bell factor gives `S(L)_{phi_+}=log d+E_+` and the analogous minus equation. Averaging over the actual probabilities,

\[
\boxed{
\begin{aligned}
\Delta_L
&:=\sum_\nu p_\nu S(L)_{\phi_\nu}-S(L)_{\phi_0}\\
&=h_2\left(\frac{d+1}{2d}\right)
 +\frac{d^2-1}{2d^2}\log(d^2-1)\\
&=\log d+1+o(1).
\end{aligned}}
\tag{29}
\]

For the physical dimension `d=4^n`, equations (25) and (29) read

\[
\Delta_{\rm rec}\le1,
\qquad \Delta_L=2n+1+o(1).
\tag{30}
\]

There is therefore no dimension-independent bound

\[
\Delta_L\le C\,\Delta_{\rm rec},
\]

even for genuine helper-preparable inputs and positive terminal filters. Nor is `o(n)` loss of recipient entanglement enough to infer `o(n)` stability of the crossed entropy.

For completeness, every post-measurement `U,V` marginal has rank `d^2`, while `W` remains pure, and the post-measurement `L` marginal has rank `d^3`. This explicitly shows why all three helper rank constraints cannot simply be reimposed after terminal mixing. The pure-state trace distance between the input and normalized branch is `sqrt(1-p_+)` or `sqrt(1-p_-)`; it does not vanish as `d` grows, despite the bounded entropy deficit.

### 4.4 The increase survives basis optimization at the measured terminal

In either branch, `rho(B_s C_r)=P_+/r_+` or `P_-/r_-`. Any unitary on `A` only changes its purification. For every extension on `A_r`, swap symmetry and weak monotonicity imply

\[
S(A_r|B_s)=S(A_r|C_r)\ge0,
\qquad S(A_rC_r)\ge\log d.
\]

This is the entanglement-of-purification argument in Christandl--Winter, Proposition 7, applied to this physical purification. The spectator Bell pair adds `log d`, so after **every** unitary correction on `A`, `S(L) >= 2 log d`, versus the original `log d`. Arbitrary correction at the measured terminal therefore does not remove the extensive increase. This assertion does not optimize the port decompositions at `B,C` as well.

### 4.5 What the counterexample leaves open

The branch states (23) are not high-rate GHZ outputs. The example does not disprove a GHZ-specific inequality involving the full terminal maps, a transfer optimized jointly over all three terminal bases, or a stronger coupled entanglement constraint. Local unitaries alone can change a fixed crossed entropy; the added content here is that the phenomenon persists for the positive parts of the filters, after polar unitaries have been removed.

It also does not claim that every low-loss terminal filter is available near an optimal seven-site protocol. It proves that the helper feasibility constraints plus the three recipient entropy budgets, without further GHZ-specific structure, do not justify the proposed transfer.

## 5. Can the symmetry measurement itself improve the protocol?

For the explicit staging in Section 4, the answer is no. Producing (19) consumes every outer link and the `pq` link. The remaining `rs,ps,qr` Bell pairs are held only by helpers who are now quantum-disconnected from the terminal state. Subsequent helper communication merely adds classical randomness and coordination to terminal LOCC. The available terminal resource is precisely a triangle with `2n` Bell pairs on each edge.

The independent-pure-edge GHZ-capacity result gives reliable yield `3n` for that triangle, achievable by spanning-tree packing. In particular, any subsequent normalized symmetry or Schur measurement, including (21), still has rate at most `3` per original seven-site copy. This application uses the three-party triangle theorem, where every remaining quantum party is a target, rather than a theorem with hidden joint operations among the original helpers. See Ishihara, Roga and Takeoka, *Fundamental limits of multipartite entanglement and common key distribution in quantum networks*, [arXiv:2611.38674](https://arxiv.org/abs/2611.38674), triangle statement and Theorem 8; and Shekhar and Elkouss, *An Entanglement Monotone for GHZ Distillation*, [arXiv:2611.37558](https://arxiv.org/abs/2611.37558), independent-pure-edge capacity theorem. These are recent preprints already identified in the checkpoint; the primary abstracts explicitly state the triangle result.

This identifies a concrete interface for any proposed use of the mechanism: a collective nonstabilizer measurement must act **before** the irreversible triangle reduction and must preserve a quantum resource still linking the separated helpers to the recipients. A small classical transcript, or an `O(log n)` loss of recipient entropy, supplies neither a GHZ decoder nor its unconditional fidelity. The required missing data are the normalized intermediate ensemble, a specified fixed-size terminal decoder for each announced outcome, and a bound on the total bad-outcome probability. No such improved construction is supplied here.

## 6. What a successful unrestricted bridge must still control

A proof of a permanent rate gap still needs a quantity that survives the terminal stage with the correct branch weights. Section 2 supplies a useful entropy law on a nontrivial target/preparation class, and Section 3.2 supplies a complete probability-sensitive transfer for partial monomial terminal maps. Section 4 prevents extending it by treating all positive terminal filters as negligible merely because recipient entropies lose a sublinear number of bits.

In particular, a successful argument must use at least one additional ingredient beyond that inference: a direct inequality for the complete filtered GHZ branch, a genuinely coupled constraint involving the helper-feasible state and its terminal contractions, or an information-spectrum bound stable under normalized protocols. The already-refuted uniform rational-filter hypothesis is not revived by this note. A full-size Shannon inequality, if proved in general, would still need these operational steps.

The preceding claims are analytic finite-dimensional proofs. `operational_bridge_check.py` independently constructs the projectors, normalizes every branch, computes their reduced spectra, and tests the weighted theorem on specified finite examples. It also checks complete normalized partial-monomial terminal instruments and the branchwise Holder transfer. Its JSON output is a diagnostic reproduction, not a replacement for the proofs and not a formal Lean verification.
