# A one-controlled-basis entropy theorem

14 December 2026. Continuation of checkpoint
84f2b766ac17c9eeccd3644b8f36d112448b6fb3.

**Status.** The entropy inequality is proved here when just one of the B/C
families has a controlled product form. The other two local families may
contain arbitrary entangled vectors. The result allows unequal port
dimensions, nonuniform coefficients, and missing labels. The unrestricted
inequality for three arbitrary complete local bases remains open. This note
does not establish an unrestricted seven-site capacity gap.

The proof below was independently checked by the root and operational
research agents. It is a written finite-dimensional proof, not a Lean
formalization or a numerical certificate.

## 1. The setting

Order the six ports as

\[
 (A_r,A_s,B_s,B_q,C_p,C_r),\qquad
 L=A_rB_qC_r,\quad R=A_sB_sC_p,\quad W=B_qC_p.
\]

Port dimensions need not agree. Let \(\mathcal I\) be a set of retained
labels \((s,t)\), with probabilities \(p_{s,t}>0\) summing to one. Zero
probabilities can simply be omitted. Suppose that

\[
 b_{s,t}=|s\rangle_{B_s}|u_t^{(s)}\rangle_{B_q},                 \tag{1}
\]

where the vectors \(|s\rangle\) are orthonormal, and, for each fixed s,
the retained \(u_t^{(s)}\) form an orthonormal family. They need not be
complete. Let \(\{a_{s,t}\}\) and \(\{c_{s,t}\}\) be arbitrary orthonormal
families on \(A_rA_s\) and \(C_pC_r\), respectively. Define

\[
 |\Psi\rangle=
 \sum_{(s,t)\in\mathcal I}\sqrt{p_{s,t}}\,
 |a_{s,t}\rangle|b_{s,t}\rangle|c_{s,t}\rangle.                 \tag{2}
\]

Column phases are included in the a vectors without changing any assumption.
All logarithms and entropies are in bits.

Write \(e_A=\sum_{s,t}p_{s,t}S((a_{s,t})_{A_s})\).
**Theorem 1 (one controlled basis).** Under these assumptions,

\[
 \boxed{S(L)+2S(W)\ \ge\ H(p)+S(B_q)+S(C_p)+e_A}.             \tag{3}
\]

In particular,

\[
 \boxed{S(L)+2S(W)\ \ge\
 3H(p)-\log\dim B_s-\log\dim C_r+e_A}.                      \tag{4}
\]

For six D-dimensional ports and K uniformly weighted retained labels,

\[
 S(L)+2S(W)\ge3\log K-2\log D+e_A.                         \tag{5}
\]

At full size \(K=D^2\), this proves

\[
                         S(L)+2S(W)\ge4\log D+e_A.          \tag{6}
\]

The assumptions on C are solely orthonormality; neither a product form nor a
classical control port is required there. Consequently this strictly extends
the two-controlled-basis theorem in the published CQ_ENTROPY_BRIDGE.md.

## 2. Weighted cq identities

Use the classical label X=(S,T) and the ensemble

\[
 \omega_{XBC}=\sum_{s,t}p_{s,t}|s,t\rangle\langle s,t|
 \otimes|b_{s,t}\rangle\langle b_{s,t}|
 \otimes|c_{s,t}\rangle\langle c_{s,t}|.
\]

Because the a vectors are orthonormal, its BC marginal is exactly the BC
marginal of \(\Psi\). Put

\[
 Y_L=B_qC_r,\qquad Y_R=B_sC_p,
\]

\[
 e_C=\sum_{s,t}p_{s,t}S((c_{s,t})_{C_p}),\qquad
 h_L=H(X|Y_L)_\omega,\quad h_R=H(X|Y_R)_\omega.
\]

The corresponding \(e_B\) is zero because every b vector is a product.
The existing cq argument works with arbitrary p and gives

\[
 h_R\le S(B_q|C_p),\qquad
 h_L\le S(C_p|B_q)+e_C.                                   \tag{7}
\]

For completeness, B as a whole distinguishes X. Hence

\[
 \begin{aligned}
 h_R
 &=I(X:B_q|B_sC_p)\\
 &=S(B_q|B_sC_p)-S(B_q|XB_sC_p)\\
 &=S(B_q|B_sC_p)\le S(B_q|C_p).
 \end{aligned}
\]

For hL, use the perfectly distinguishing C register instead. Given X, the C
state is pure, so \(S(C_p|XB_qC_r)=-e_C\); strong subadditivity then gives
the second inequality in (7). No uniform distribution is used.

Write \(p_s=\sum_t p_{s,t}\) and

\[
 k_C=\sum_s p_s S\!\left(\sum_t p(t|s)(c_{s,t})_{C_p}\right).
\]

Since YR displays the classical control S,

\[
                  h_R=H(T|S)+e_C-k_C.                     \tag{8}
\]

In the cq marginal on YL, conditioning on S leaves orthogonal Bq vectors
\(u_t^{(s)}\), tensored with the Cr marginals of the c vectors. Thus

\[
 S(Y_L|S)=H(T|S)+e_C.
\]

Also \(h_L=H(S,T)+e_C-S(Y_L)\), because every conditional YL entropy
equals the corresponding c-vector entanglement. Subtraction gives

\[
                     I(S:Y_L)=H(S)-h_L.                   \tag{9}
\]

Equivalently, T is perfectly readable from Bq when S is given, so
\(H(T|S,Y_L)=0\) and \(H(S|Y_L)=h_L\).

## 3. The coherent step

Measure the displayed Bs control in its orthonormal basis, and denote its
outcome by S. Conditional on S=s, the normalized state of the other five
ports is pure. Its reduced state on the remaining right-side ports AsCp is

\[
 \tau_s=
 \sum_t p(t|s)(a_{s,t})_{A_s}\otimes(c_{s,t})_{C_p}.          \tag{10}
\]

The Bq inner products \(\langle u_{t'}^{(s)}|u_t^{(s)}\rangle\) eliminate
every t-cross-term in this partial trace. Equation (10) is therefore exact
even when both a and c vectors are entangled across their local ports.
It is a separable state on As:Cp. Concavity of conditional entropy gives
the more precise lower bound

\[
 S(\tau_s)\ge S((\tau_s)_{C_p})
       +\sum_t p(t|s)S((a_{s,t})_{A_s}).
\]

Indeed, on each product term in (10), \(S(A_s|C_p)=S((a_{s,t})_{A_s})\);
concavity gives the assertion after averaging.

Let \(\omega_{SL}\) be the actual postmeasurement cq state, retaining the
classical outcome. Its L marginal equals the original L marginal, since
the measurement is on R. For each outcome the complementary L and AsCp
states have equal entropy. Therefore the cq entropy identity gives

\[
 \begin{aligned}
 S(L)
 &=H(S)+\sum_s p_s S(\tau_s)-H(S|L)_\omega\\
 &\ge H(S)+k_C+e_A-H(S|Y_L)_\omega\\
 &=I(S:Y_L)_\omega+k_C+e_A.
 \end{aligned}                                             \tag{11}
\]

The second line discards Ar from the conditioning system and uses data
processing. After tracing the whole A system, its orthonormal codewords
remove cross terms. Hence the \((S,Y_L)\) state appearing here is precisely
the cq marginal used in Section 2; no identification with a coherently
interfering ensemble is being assumed.

Combining (8), (9), and (11) proves the stronger intermediate inequality

\[
                   S(L)\ge H(p)+e_A+e_C-h_L-h_R.           \tag{12}
\]

Finally, (7) cancels the average C-vector entanglement:

\[
 \begin{aligned}
 S(L)
 &\ge H(p)+e_A-S(B_q|C_p)-S(C_p|B_q)\\
 &=H(p)+e_A+S(B_q)+S(C_p)-2S(W).
 \end{aligned}
\]

This is (3). Orthogonality of the B and C families gives
\(S(B_sB_q)=S(C_pC_r)=H(p)\). Subadditivity and the dimension bounds imply

\[
 S(B_q)\ge H(p)-\log\dim B_s,\qquad
 S(C_p)\ge H(p)-\log\dim C_r,
\]

which proves (4), and hence (5) and (6). □

### 3.1 Exact decomposition into four conditional mutual informations

The proof gives an exact nonnegative decomposition, not only a bound. Let
\(\Omega_{SL}\) denote the actual state after the Bs measurement, retaining
the outcome, and let \(\sigma_{BC}\) denote the original BC marginal. Define
the separate classical-label ensemble

\[
 \zeta_{STA_sC_p}
 =\sum_{s,t}p_{s,t}|s,t\rangle\langle s,t|
       \otimes(a_{s,t})_{A_s}\otimes(c_{s,t})_{C_p}.
\]

Then

\[
 \begin{aligned}
 &S(L)+2S(W)-H(p)-S(B_q)-S(C_p)-e_A\\
 &\quad= I(T:A_s|SC_p)_\zeta
       +I(S:A_r|B_qC_r)_\Omega\\
 &\qquad\quad+I(B_q:B_s|C_p)_\sigma
       +I(C_p:C_r|B_q)_\sigma.                            \tag{18}
 \end{aligned}
\]

All four terms are nonnegative by strong subadditivity. The first is the
conditional-entropy concavity gap in (10), and the second is the
data-processing gap when Ar is discarded in (11). The remaining two are
the exact cq gaps

\[
 \begin{aligned}
 S(B_q|C_p)-h_R &= I(B_q:B_s|C_p),\\
 S(C_p|B_q)+e_C-h_L &= I(C_p:C_r|B_q).
 \end{aligned}
\]

This proves (18) by retaining every gap in the previous derivation. At full
uniform size, the original conjecture's slack is therefore exactly \(e_A\)
plus these four nonnegative quantities. In this proved class, equality in
the unstrengthened full-size conjecture holds precisely when \(e_A=0\) and
all four conditional mutual informations vanish.

The independent script entropy_one_control_check.py checked this identity
on 32 weighted complete/incomplete and rectangular examples, with arbitrary
complex A/C families. The largest floating-point identity residual was
\(2.23\times10^{-15}\). These checks validate implementation and signs;
the written argument above is the proof. Full numerical values are in
entropy_one_control_results.json.

## 4. Symmetries, sharpness, and scope

The same argument applies if the displayed B control is on Bq instead:
measure that left-side port and interchange the roles of the two crossed
sides in the proof. It also applies with B and C interchanged, with the
corresponding port names. Thus a controlled product family at either B or
C, in either orientation, is sufficient. Independent unitaries on any of
the six individual ports preserve the hypotheses up to a change of basis
and preserve the entropies in the conclusion.

Every monomial local B family is included: relabel its distinct coordinate
pairs by \((s,t)\), absorb their phases into the a vectors, and take
\(u_t^{(s)}=|t\rangle\). A and C can still be arbitrary orthonormal families.
Consequently Theorem 1 contains the Shannon specialization of the monomial
theorem in ENTROPY_ADVERSARY.md, and adds arbitrary label weights. That
companion note's mixed-order Rényi interpolation and sharp rank-constrained
overlap theorem are additional conclusions not supplied by this entropy
proof.

At full uniform size, the known Latin encoding has
\(S(W)=\log D\), \(S(L)=2\log D\), and the factorized two-GHZ encoding has
\(S(W)=2\log D\), \(S(L)=0\). Both remain within this enlarged class and
saturate (6). Thus its coefficient and constant cannot be improved
uniformly. The smaller-K equality construction from the published note
also lies within this class, confirming the need for the corrected
\(3\log K-2\log D\) right side.

The proof uses an actual orthogonal control on one port. A generic complete
orthonormal product basis need not have this form; the qutrit domino bases
tested below are among the motivations for keeping this qualification.
When both B and C have arbitrary entangled basis vectors, the argument
does not provide a suitable control measurement. The general conjecture
therefore remains unresolved.

For tensor products of states satisfying the theorem, the bound is
additive. Arbitrary joint block encodings satisfying the same single
controlled-basis hypothesis also obey it directly, with their block port
dimensions and joint coefficient distribution. This is stronger than
assuming a product encoding across repetitions. Translating it into an
operational bound requires that an actual network protocol supplies this
structural hypothesis; it cannot be imposed on unrestricted LOCC output
encodings without a separate argument.

## 5. Exact constrained-purification reformulation

Fix p and the B/C families and form the state

\[
 \sigma_{BC}=\sum_i p_i|b_i\rangle\langle b_i|
                      \otimes|c_i\rangle\langle c_i|.       \tag{13}
\]

The vectors \(b_i\otimes c_i\) are orthonormal, so (13) is a spectral
decomposition. View it across the crossed grouping
\(Y_L=B_qC_r\) versus \(Y_R=B_sC_p\). Let
\(E_P^{(d_r,d_s)}(Y_L:Y_R)_\sigma\) denote the minimum of
\(S(A_rY_L)\) over all pure extensions of \(\sigma\) with purifier
dimensions \(\dim A_r=d_r\), \(\dim A_s=d_s\). Assume
\(d_rd_s\ge\operatorname{rank}\sigma\).

**Proposition 2 (exact reformulation).**

\[
 \min_{\{a_i\}\text{ orthonormal}} S(A_rY_L)_\Psi
       = E_P^{(d_r,d_s)}(Y_L:Y_R)_\sigma.                   \tag{14}
\]

Indeed, expansion of any purification in the fixed orthonormal eigenvectors
\(b_i c_i\) gives coefficients \(\sqrt{p_i}a_i\); the requirement that its
BC marginal be (13) forces the a vectors to be orthonormal. Conversely
every such family gives a purification. This also handles degenerate
nonzero eigenvalues: the fixed eigenbasis may be retained and the freedom
is absorbed into the a family.

For full uniform size \(K=D^2\), every B/C single port is maximally mixed.
Consequently

\[
 I(B_q:C_p)=2\log D-S(W),
\]

and the full coherent conjecture is exactly the special-state assertion

\[
 E_P^{(D,D)}(Y_L:Y_R)_\sigma\ge2I(B_q:C_p)_\sigma.          \tag{15}
\]

This is a constrained entanglement-of-purification problem. Ordinary
\(E_P\), with unrestricted auxiliary dimensions, is no larger than this
constrained minimum. In particular a generic counterexample involving
other mixed states, spectra, or larger purifiers would not by itself be a
counterexample to (15).

With \(e=e_B+e_C\), the exact cq identities give

\[
 I(Y_L:Y_R)=H(p)+2e-h_L-h_R.                               \tag{16}
\]

Dropping the nonnegative \(e_A\), the proved bridge (12), in its
one-controlled-basis class, yields

\[
 E_P^{(d_r,d_s)}(Y_L:Y_R)_\sigma
       \ge I(Y_L:Y_R)_\sigma-e.                           \tag{17}
\]

The same assertion for arbitrary B/C families is a possible sufficient
route, but it is not proved in this note. Its strength must not be confused
with the universally valid, weaker \(E_P\ge\tfrac12 I\).

### A literature qualification

The primary paper by Terhal, Horodecki, Leung and DiVincenzo,
*The entanglement of purification*, [quant-ph/0202044](https://arxiv.org/abs/quant-ph/0202044),
defines the unrestricted optimization and establishes the half-quantum-MI
bound and a classical-MI bound for its regularization. Its exact shared-label
example assumes that both local pure-state families are orthogonal.

Footnote 1 of Kusuki and Tamaoka,
*Dynamics of entanglement wedge cross section from conformal field theories*,
[Physics Letters B 814 (2021) 136105](https://doi.org/10.1016/j.physletb.2021.136105),
states an \(E_P\ge I\) bound for separable states while citing that earlier
paper. The cited primary statements just described do not establish this
claim for arbitrary nonclassical separable states. We do not import the
broader footnote claim as a theorem. Likewise no unverified general
\(E_P+E_F\ge I\) assertion is used in the proof above.

## 6. Bounded numerical exploration outside the proved class

entropy_product_basis_search.py examines D=3 full product bases built
from four independently rotated domino pairs, including noncontrolled
bases. C is a swapped and relabeled version of an independently chosen
such basis. A is varied over arbitrary unitaries.

The reproducible run used seed 2026121421, 1,200 initial B/C candidates,
16 selected pairs, and three A starts per pair, with at most 350 local
optimization iterations per start. The minimum attained slack was

\[
 S(L)+2S(W)-4\log_2 3 =0.1420314160\ldots,
\]

with \(S(L)=3.1698852430\ldots\), \(S(W)=1.6559980880\ldots\).
The full outputs and attained bases are in
entropy_product_basis_results.json and entropy_product_basis_results.npz.
This is a bounded unsuccessful counterexample search; it proves no global
minimum, no extension to general product bases, and no capacity statement.

The separate entropy_ep_probe.py tests the proposed general separable-state
\(E_P\ge I\) claim on finite two-qubit examples by optimizing actual
purifications. It likewise supplies no theorem and is not part of the proof
of Theorem 1. Its artifacts are retained only to avoid repeating the same
finite exploratory calculation.

## 7. What remains

Theorem 1 removes the controlled/product restriction from one entire
recipient family and proves the correct weighted and incomplete-label
extension. To obtain the full target, the remaining controlled family must
also be made arbitrary. A six-port entropy-cone relaxation alone cannot
justify that step, and the published rational-filter no-go is unchanged.
The unrestricted reliable seven-site rate interval is unchanged by this
note.
