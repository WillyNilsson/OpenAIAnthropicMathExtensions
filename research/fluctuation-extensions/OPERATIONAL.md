# From information fluctuations to observable reliability

13 December 2026. Research direction: Willy Nilsson. Mathematical development,
implementation and writing: ChatGPT.

This note separates three operational tasks: assisted Bell-pair communication,
reconstruction after information loss, and testing for classical correlations.
The first uses an existing theorem in the companion manuscript. The second
uses established recovery theorems. The third is a direct finite-sample
consequence of the new fluctuation estimates. None is a proof of the
three-recipient seven-site capacity.

## 1. Quantum communication: the exact pure-source bridge already exists

For a fixed pure state shared by terminals A and B and a fixed set of separate
trusted helpers, let H be its minimum separating-cut entropy, measured in
bits. In this section the marginal logarithms and centered information
vectors also use base two, so their covariance C is measured in squared
bits. Let G be a centered Gaussian of covariance C, and Z=min_X G_X.
The companion manuscript proves, at every continuity point r,

\[
\log_2 K_n=nH+\sqrt n\,r+o(\sqrt n)
\quad\Longrightarrow\quad
P_{K_n}(\psi^{\otimes n}),F_{K_n}(\psi^{\otimes n})
\longrightarrow\Pr\{Z\ge r\}.
\tag{1}
\]

Here P is optimal heralded exact success probability and F is optimal
unconditional squared fidelity. The theorem concerns two recipients, pure
input, and arbitrary local operations with classical communication. It is a
written result of this research project, not an independently reviewed
external theorem. Source: [the pinned companion manuscript, section “The joint
law at the threshold”](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ee2166da5ea0b7751098ba5e56123912395640e5/notes/assistance.tex).

The exact entropy identities reduce this Gaussian model to at most h+1
coordinates for h helpers, including singular input states. This operational
equality was already present before this extension. The new tail and
interaction estimates quantify approximate identities under their own stated
hypotheses. A bound on an approximate Gaussian model does not itself prove a
quantum coding theorem for noisy mixed inputs.

### A reproducible reliability calculation

Take two independent three-qubit W states, with A holding the first qubit of
each, B the second, and two separate helpers the remaining qubits. All four
separating cuts minimize the entropy. Put

\[
H=2h_2(1/3),\qquad v=2/9,
\]

where h_2 is binary entropy in bits. For each W factor, its two centered cut
coordinates have variance v and covariance -v/2. For the two factors together,

\[
Z=\tfrac12\{\sqrt{2v}\,S-\sqrt{3v}(|D_1|+|D_2|)\},
\tag{2}
\]

where S,D_1,D_2 are independent standard normal variables. Thus only three
normal variables are needed. The probability in (1) is the one-dimensional
integral

\[
p(r)=\int_0^\infty
\overline\Phi\!\left(\frac{2r+\sqrt{3v}\,t}{\sqrt{2v}}\right)
\frac{2}{\sqrt\pi}e^{-t^2/4}\operatorname{erf}(t/2)\,dt.
\tag{3}
\]

At r=0 this equals arcsin(1/4)/pi, approximately 0.0804306. Every individual
cut would instead give probability 1/2. This example was already established
in the companion manuscript. The supplied calculator independently rebuilds
the actual quantum marginal logarithms and their covariance, checks rank
three, and evaluates (3). Its finite-n values are labelled asymptotic
predictions; it does not invent a finite-block convergence-error estimate.

### What the new stability bounds certify

Suppose vectors v_X and model vectors vhat_X obey
\(\|v_X-\widehat v_X\|\le e\) on N cuts. Couple their Gaussian fields through
the same isonormal process. At confidence 1-alpha, all coordinate errors are
at most

\[
t_\alpha=e\sqrt{2\log(2N/\alpha)}.
\]

For any deterministic offsets a_X, including unequal cut-entropy thresholds,

\[
\Pr\{\min_X(\widehat G_X+a_X)\ge r+t_\alpha\}-\alpha
\le\Pr\{\min_X(G_X+a_X)\ge r\}
\le\Pr\{\min_X(\widehat G_X+a_X)\ge r-t_\alpha\}+\alpha.
\tag{4}
\]

This follows from the Gaussian tail bound, a union bound, and event inclusion.
No nonsingular covariance or anti-concentration assumption is required. The
new third-moment theorem supplies, when epsilon and M_3 are measured using
natural logarithms as in the other notes and e is required in bits,

\[
e=\frac{(m-1)_+}{\log 2}\sqrt{2\varepsilon+\sqrt{M_3\varepsilon}}
\]

when all lattice SSA deficits are at most epsilon and their positive third
information moments at most M_3. Pair-specific bounds or the sharp
interaction coefficient can improve this expression. Equation (4) certifies
the Gaussian approximation step. Operational use still requires a separate
theorem such as (1); approximate modular identities alone do not supply it.

## 2. A spectral-free operational certificate for recovery

Fawzi and Renner proved that any finite tripartite state admits a channel
R:B→BC such that, for sigma=(id_A tensor R)(rho_AB),

\[
F_{\rm sq}(\rho,\sigma)\ge e^{-I(A:C\mid B)_\rho}.
\tag{5}
\]

Here F_sq is squared fidelity and information is in nats. The theorem allows
singular states and has no lower spectral bound. Universal recovery-map
results further restrict what state information the map needs. These are
established results, not contributions of the present project:
[Fawzi–Renner](https://arxiv.org/abs/1410.0664) and
[Junge–Renner–Sutter–Wilde–Winter](https://arxiv.org/abs/1509.07127).

Let T(rho,sigma)=one-half times the trace norm distance. The standard
fidelity/trace-distance inequality gives

\[
T(\rho,\sigma)\le\sqrt{1-e^{-I}}\le\sqrt I.
\tag{6}
\]

For every fixed unconditional CPTP communication protocol Lambda, including
any outcome and failure registers, and target projector Pi,

\[
|\operatorname{Tr}\Pi\Lambda(\rho)-
\operatorname{Tr}\Pi\Lambda(\sigma)|\le T(\rho,\sigma).
\tag{7}
\]

This is trace-distance contractivity followed by its variational
characterization. Taking suprema over the same allowed protocol class on
both inputs gives the same bound on optimal unconditional target fidelity.
It also bounds any fixed verification-event probability. It does not imply
continuity of optimal heralded **exact** state conversion, whose feasibility
can change discontinuously.

Thus (6) provides a quantitative reliability certificate for replacing an
input by its recovered model. If the recovery channel is physically used to
repair the network, its allowed location must be checked: B must be controlled
where R acts and the reconstructed C output must be accessible there. A map
on registers held by separated laboratories is not automatically an LOCC
operation. The mathematical state-comparison bound (7) remains valid without
asserting physical implementability of that replacement.

For a sequence of replacements with individual trace-distance errors tau_j,
the total error in any later verification event is at most
min(1,sum_j tau_j), by a telescoping comparison and contractivity. This is a
usable error budget, although not always the sharpest one.

There is a critical large-block limitation. Tensoring one recovery n times
gives only

\[
T(\rho^{\otimes n},\sigma^{\otimes n})
\le\sqrt{1-e^{-nI}}.
\tag{8}
\]

For this certificate to vanish, nI must vanish. A fixed small single-copy
CMI does not automatically make the two large-block coding problems close.
This is another reason a near-equality statement cannot be promoted to a
capacity theorem without a scaling argument.

For quantum error correction, recovery theorems for the relative-entropy
loss under a channel provide the corresponding operational bridge. They
are established in the universal-recovery reference above. The new moment
estimates concern fluctuations of specified information variables; no new
code threshold or correction rate is inferred from them.

## 3. Classical correlations: an explicit finite-sample consequence

Let P be a strictly positive classical joint law and let
Q(a,b,c)=P(a,b)P(b,c)/P(b) be its conditional-product reference. Its
log-likelihood U=log(P/Q) has mean I and variance V under P. Given n
independent samples, accept P when

\[
\sum_{j=1}^nU_j\ge nr,\qquad 0<r<I.
\]

The false-rejection and false-acceptance probabilities satisfy

\[
\boxed{\alpha_n\le\frac{V}{V+n(I-r)^2},\qquad
\beta_n\le e^{-nr}.}
\tag{9}
\]

The first bound is Cantelli's one-sided variance inequality for a sum with
mean nI and variance nV. The second follows from Markov's inequality and
E_Q exp(sum U_j)=1. These elementary testing inequalities are established
probability theory. Substituting our resource estimates supplies explicit
physical sufficient sample counts:

\[
V\le\kappa(\Gamma)I-I^2
\quad\text{or}\quad
V\le2I+\sqrt{M_3I}-I^2.
\tag{10}
\]

For the threshold r=I/2 and required alpha_n≤eta, beta_n≤zeta, it is
sufficient that

\[
n\ge\max\left\{
\frac{4(1-\eta)V_{\rm bound}}{\eta I^2},
\frac{2\log(1/\zeta)}I\right\}.
\tag{11}
\]

The calculator checks this bound against exact binomial probabilities for a
binary Gibbs correlation model. Its assumptions include known P and Q and
independent samples. Estimating those distributions from the same data would
require a separate statistical treatment.

This is an operational observation-count statement. It is distinct from
transmission capacity and does not turn the formal Nussbaum–Szkoła law into
a jointly measurable classical variable for noncommuting states.

## 4. Scientific status

The new contribution of this note is the explicit combination of the derived
resource bounds with their applicable reliability calculations, together
with the reproducible calculator. Equation (1) belongs to the existing
companion project; (5) is established external work; (7) and (9) are standard
deductions. Equations (4), (10), and (11) do not settle the noisy-network
capacity question or the seven-site three-recipient gap.

All proofs in this operational note are written. They are not represented as
Lean formalizations or as experimental hardware validation.
