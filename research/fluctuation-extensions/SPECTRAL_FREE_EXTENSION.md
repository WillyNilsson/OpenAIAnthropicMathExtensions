# Replacing spectral width by information tails and energy structure

13 December 2026. Research directed by Willy Nilsson; mathematical development and writing by ChatGPT. This is a research draft with complete written proofs and internal AI cross-review. The finite-law third-moment and squared-tail inequalities are additionally verified in Lean, with the exact scope recorded in VERIFICATION.md. No priority claim, external review, or blanket infinite-dimensional quantum extension is asserted.

## 1. Scope and notation

For a faithful finite-dimensional tripartite state, use the conditional reference and information operator from the parent manuscript:

\[
T=\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B),\quad
K=\log\rho-\log T,\quad z=\operatorname{Tr}T\le1.
\]

Its Nussbaum–Szkoła law has weights \(w_{ij}=p_i|\langle u_i,v_j\rangle|^2\) and values \(U_{ij}=\log p_i-\log t_j\). Consequently

\[
\mathbb E e^{-U}=z\le1,\qquad \mathbb E U=I,\qquad
\mathbb E U^2=Q=\operatorname{Tr}\rho K^2,
\qquad V=Q-I^2.
\]

Define the nonnegative remainder and its mean by

\[
h(u)=e^{-u}-1+u,\qquad d=\mathbb E h(U)=I+z-1\in[0,I].
\]

Everything in Sections 2–4 applies to any real probability law with \(\mathbb E e^{-U}\le1\). For a general law, the stated integrals must exist. A finite positive moment of order greater than two and the exponential normalization already ensure integrability of the mean and second moment: the negative tail is exponentially integrable. The finite quantum setting supplies all identities directly. Extending those operator identities to infinite-dimensional states needs separate domain and trace arguments.

For quantum states, the positive moment M_p below belongs to this two-eigenbasis
law. For p>2 it is not generally Tr rho (K_+)^p. The baseline matrix reduction
and spectral theorem are included in [the companion snapshot](references/BASELINE.md).

## 2. A cutoff theorem with the normalization deficit retained

Let \(\kappa(R)=R^2/(R-1+e^{-R})\), continuously extended by \(\kappa(0)=2\). For every \(R>0\),

\[
\boxed{Q\le\kappa(R)d+
\mathbb E\!\left[\bigl(U^2-\kappa(R)h(U)\bigr)\mathbf1_{\{U>R\}}\right]
\le\kappa(R)d+\mathbb E[U_+^2\mathbf1_{\{U>R\}}].}\tag{A}
\]

**Proof.** Taylor's integral remainder proves \(u^2\le\kappa(R)h(u)\) whenever \(u\le R\), exactly as in the parent manuscript. Integrate over that event and add the exact complementary second moment. The second inequality uses \(h\ge0\). In fact the integrand in the first tail is nonnegative because \(u^2/h(u)=\kappa(u)\) is increasing. No bound on a minimum eigenvalue is used.

Thus a family with uniformly integrable squared positive information tails obeys

\[
I_n\longrightarrow0\quad\Longrightarrow\quad Q_n\longrightarrow0.
\]

To prove the assertion, fix a tail tolerance, choose \(R\) to make the tail uniformly small, and only then send \(I_n\) to zero. This removes a hard spectral cutoff and replaces it with a tail condition. Without a uniform tail condition the implication can fail, as Section 6 shows.

## 3. A sharp leading bound from a positive information moment

**Theorem A.** For \(p>2\), put \(M_p=\mathbb E U_+^p<\infty\). Then

\[
\boxed{Q\le2d+M_p^{1/(p-1)}d^{(p-2)/(p-1)}
\le2I+M_p^{1/(p-1)}I^{(p-2)/(p-1)}.}\tag{B}
\]

Subtracting \(I^2\) gives the corresponding bound for \(V\). In particular,

\[
\boxed{Q\le2I+\sqrt{M_3 I}.}\tag{C}
\]

The power \((p-2)/(p-1)\) cannot be increased uniformly at bounded \(M_p\), and the leading coefficient one cannot be decreased. Both assertions already hold for faithful diagonal bipartite quantum states with their actual compatible marginals. The additive coefficient two is not asserted to be globally optimal under every fixed moment budget.

**Proof.** The pointwise inequality

\[
u^2\le(2+u_+)h(u)\tag{D}
\]

holds on the whole real line. For \(u\le0\), it follows from \(e^{-u}\ge1-u+u^2/2\). For \(u\ge0\), subtracting the left side from the right side gives

\[
(u+2)h(u)-u^2=u-2+(u+2)e^{-u}.
\]

This expression vanishes at zero and has derivative \(1-(u+1)e^{-u}\ge0\), by \(e^u\ge1+u\).

For \(d>0\), integrate (D) and apply Hölder's inequality to the finite positive measure \(h(U)\,dP\), with conjugate exponents \(p-1\) and \((p-1)/(p-2)\):

\[
\begin{aligned}
Q&\le2d+\mathbb E[U_+h(U)]\\
&\le2d+d^{(p-2)/(p-1)}
\bigl(\mathbb E[U_+^{p-1}h(U)]\bigr)^{1/(p-1)}\\
&\le2d+d^{(p-2)/(p-1)}M_p^{1/(p-1)}.
\end{aligned}
\]

The last step uses \(h(u)\le u\) for \(u\ge0\). If \(d=0\), then \(h(U)=0\) almost surely, hence \(U=0\) and the claim is immediate. The second inequality in (B) follows from \(0\le d\le I\).

### Sharp exponent and leading coefficient within actual mutual information

Let \(N\to\infty\), \(L=\log N\), \(\varepsilon=L^{-p}\), and define a marginal distribution on \(\{0,1,\ldots,N\}\) by

\[
q_0=1-\varepsilon,\qquad q_j=\varepsilon/N\quad(1\le j\le N).
\]

Take the faithful joint table

\[
P_{ij}=(1-\varepsilon)q_i\mathbf1_{\{i=j\}}
+\varepsilon q_iq_j.\tag{E}
\]

Both marginals equal \(q\). There are three information values:

| Cells | Aggregate probability | Information value |
|---|---:|---:|
| \((0,0)\) | \((1-\varepsilon)^2(1+\varepsilon)\) | \(\log(1+\varepsilon)\) |
| \((j,j),j>0\) | \((1-\varepsilon)\varepsilon+\varepsilon^3/N\) | \(\log((1-\varepsilon)N/\varepsilon+\varepsilon)\) |
| \(i\ne j\) | \(2\varepsilon^2-\varepsilon^3(1+1/N)\) | \(\log\varepsilon\) |

The second value is \(L+p\log L+o(1)\). The first and third classes make lower-order contributions to the mean and second moment. Therefore

\[
I\sim L^{1-p},\qquad Q\sim L^{2-p},\qquad M_p\longrightarrow1,
\]

and

\[
\frac{Q}{M_p^{1/(p-1)}I^{(p-2)/(p-1)}}\longrightarrow1.
\]

Here \(z=1\) and \(d=I\). This proves the claimed sharpness, including marginal compatibility and strict positivity. It also shows why the threshold \(p>2\) matters: merely bounded second moments do not make those moments uniformly integrable.

## 4. Exponential positive tails yield a nearly linear modulus

Suppose \(\mathbb E e^{aU_+}\le M\) for some \(a>0\). For every \(0<s<a\) and \(d>0\),

\[
\boxed{Q\le2d+\frac d{s}
\log\left(1+\frac{M}{e(a-s)d}\right).}\tag{F}
\]

**Proof.** Under the probability law with density \(h(U)/d\), Jensen gives

\[
\mathbb E[U_+h(U)]\le\frac d{s}
\log\frac{\mathbb E[h(U)e^{sU_+}]}d.
\]

For positive \(u\), \(h(u)(e^{su}-1)\le u e^{su}\le e^{au}/[e(a-s)]\), since \(\sup_{u\ge0}u e^{-(a-s)u}=1/[e(a-s)]\). For negative \(u\), that difference is zero. Consequently the numerator is at most \(d+M/[e(a-s)]\). Combine this with (D).

At fixed \(a,M\), this is \(O(I\log(1/I))\) as \(I\to0\). Letting \(s\uparrow a\) sufficiently slowly gives the more precise universal limsup

\[
\limsup_{I\to0}\frac{Q}{I\log(1/I)}\le\frac1a
\]

along any such uniformly bounded family. One can first state the bound with fixed \(s<a\), take a limsup, and finally let \(s\uparrow a\); no interchange of an uncontrolled state limit is required.

## 5. What can count as an energy replacement

### 5.1 A quantum sufficient condition using the actual comparison Hamiltonian

Since \(T>0\) and \(\operatorname{Tr}T\le1\), its modular Hamiltonian \(H_T=-\log T\) is positive semidefinite. Since every eigenvalue of \(\rho\) is at most one,

\[
U_+\le-\log t_j\quad\text{on each Nussbaum–Szkoła atom},
\qquad
M_p\le\operatorname{Tr}\rho H_T^p.\tag{G}
\]

Thus any uniform bound on \(\operatorname{Tr}\rho H_T^p\), for \(p>2\), replaces the spectral cutoff in (B), even when \(\rho\) and \(T\) do not commute. A physical Hamiltonian \(H\ge0\) with a verified operator domination \(H_T^p\le aH+c\mathbf1\), with a nonnegative a, converts a mean-energy bound into \(M_p\le a\operatorname{Tr}\rho H+c\). The domination is an additional model hypothesis; it does not follow from a mean-energy constraint by itself.

For a prescribed normalized Gibbs comparison \(T=\sigma_\beta=e^{-\beta H}/Z\), \(H\ge0\), \(\beta>0\), \(Z\ge1\), a physical \(p\)-th energy moment suffices:

\[
M_p\le\operatorname{Tr}\rho(\beta H+\log Z)^p
\le\left[\beta(\operatorname{Tr}\rho H^p)^{1/p}+\log Z\right]^p.\tag{H}
\]

The last step is ordinary Minkowski applied to the spectral energy distribution \(\operatorname{Tr}\rho\Pi_E\). No commutation of \(\rho\) with \(H\) is needed. This is a relative-information result for a Gibbs reference. A conditional reference has the Gibbs form by definition with Hamiltonian \(-\log T\), but that state-dependent operator should not automatically be called the laboratory energy.

### 5.2 Mean physical energy plus a density-of-states condition: classical CMI

Here is a concrete mean-energy replacement for arbitrary classical correlations. Let the endpoint alphabet \(A\) have energies \(E_a\ge0\). Suppose for some \(p>2\) and \(\gamma>0\),

\[
Z_{p,\gamma}=\sum_a e^{-\gamma E_a^{1/p}}<\infty,
\qquad\mathbb E E_A\le E.
\]

Then every classical joint distribution has

\[
M_p\le2^p\gamma^p E+(2p/e)^p Z_{p,\gamma},\tag{I}
\]

and (B) gives a dimension-independent nonlinear CMI-fluctuation bound. The same constant works for arbitrary conditioning and other-endpoint alphabets, provided the indicated conditional distributions and sums are defined. Finite truncations inherit exactly the same bound.

**Proof.** For any distribution \(q\) on \(A\), put \(L_a=-\log q_a\) and \(t_a=\gamma E_a^{1/p}\), ignoring zero-probability entries. On \(L_a\le2t_a\), one has \(q_aL_a^p\le2^p\gamma^p q_aE_a\). On the complementary set,

\[
q_aL_a^p=e^{-L_a}L_a^p
\le e^{-t_a}\sup_{x\ge0}x^pe^{-x/2}
=(2p/e)^p e^{-t_a}.
\]

Summation proves the surprisal-moment bound. For classical conditional information,

\[
U=\log\frac{p(a,c\mid b)}{p(a\mid b)p(c\mid b)}
\le-\log p(a\mid b),
\]

because \(p(a,c\mid b)\le p(c\mid b)\). Apply the surprisal bound separately at each \(b\) and average.

The density-of-states condition holds, for example, for \(E_a=a\) and any fixed finite number of oscillator modes with polynomial degeneracy. It is substantially stronger than requiring \(\sum_a e^{-\beta E_a}<\infty\) for every \(\beta>0\). Section 6 shows why a stronger hypothesis can be necessary for second moments. This classical proof does not by itself establish the corresponding noncommutative quantum statement for arbitrary physical Hamiltonians.

## 6. Two explicit obstructions to a mean-energy-only law

### 6.1 No uniform linear coefficient, already for two bits

For \(0<\varepsilon<1/4\), consider the faithful table

\[
P_\varepsilon=
\begin{pmatrix}
1-\varepsilon-2\varepsilon^2&\varepsilon^2\\
\varepsilon^2&\varepsilon
\end{pmatrix}.
\]

Both one-marginals have excitation probability \(\varepsilon+\varepsilon^2\). With the fixed Hamiltonian \(H=N_A+N_C\), where \(N=|1\rangle\langle1|\), the mean energy is \(2(\varepsilon+\varepsilon^2)\to0\). Directly from the four likelihoods,

\[
I_\varepsilon\sim\varepsilon\log(1/\varepsilon),\qquad
Q_\varepsilon\sim\varepsilon\log^2(1/\varepsilon),\qquad
Q_\varepsilon/I_\varepsilon\longrightarrow\infty.
\]

This refutes a finite linear coefficient depending only on any fixed positive upper bound on the mean energy. It also works with exactly fixed mean energy. Add a fair classical conditioning bit \(B\). Given \(B=0\), use the displayed table; given \(B=1\), use the independent product of two Bernoulli distributions with excitation probability \(1-\varepsilon-\varepsilon^2\). The full \(2\times2\times2\) state is faithful and has \(\mathbb E(N_A+N_C)=1\) exactly. Its conditional information mean and second moment are each half those of the displayed table, so their ratio still diverges. All moments of this fixed bounded Hamiltonian are bounded as well: energy constraints require an actual relation to the information observable if they are to provide a linear fluctuation law.

For a genuinely thermal version, fix a four-level Hamiltonian with energies \(H_{00}=0,H_{11}=1,H_{01}=H_{10}=2\), and let inverse temperature \(\beta\to\infty\). Its Gibbs table has unnormalized weights \(1,e^{-2\beta},e^{-2\beta},e^{-\beta}\). It has \(Q/I\sim\beta\), while \(\mathbb E H\sim e^{-\beta}\) and even \(\beta\mathbb E H\to0\). At fixed inverse temperature one may equivalently scale the Hamiltonian by \(\beta\). Thus a mean-energy substitute alone cannot preserve the original linear conclusion for general thermal models either.

### 6.2 In growing systems, even continuity can fail at bounded energy

Fix once and for all a one-particle Hamiltonian on levels \(j\ge0\) with

\[
E_j=[\log(j+1)]^r,\qquad 1<r\le2.
\]

For every \(\beta>0\), its partition function is finite: eventually \(\beta[\log(j+1)]^r>2\log(j+1)\), so the summand is bounded by \((j+1)^{-2}\).

For the truncation to \(0,\ldots,N\), put \(L_N=\log(N+1)\), \(\varepsilon=L_N^{-r}\), and use the faithful table (E). Its marginals are unchanged by the independent smoothing. Consequently its total energy under \(H_A+H_C\) is at most

\[
2\varepsilon\max_{j\le N}E_j=2.
\]

The same three-class calculation gives

\[
I\sim(\log N)^{1-r}\longrightarrow0,\qquad
Q\sim(\log N)^{2-r}.
\]

At \(r=2\), \(Q\to1\) and \(V\to1\). At \(1<r<2\), both \(Q\) and \(V\) diverge. Every finite table is strictly positive on its stated tensor-product space. They are truncations of a single fixed energy spectrum whose ordinary Gibbs partition function is finite at every positive inverse temperature. Therefore the familiar Gibbs regularity used for entropy continuity does not, by itself, guarantee continuity of this information second moment.

## 7. Transfer to the lattice result

For each lattice pair \(X,Y\), use its own conditional law and define \(I_{XY}\), \(d_{XY}\), and \(M_{p,XY}\). The centered valuation defect has squared norm exactly \(V_{XY}=Q_{XY}-I_{XY}^2\). Therefore the spectral term \(\kappa(2b)\varepsilon\) in the parent reconstruction theorem may be replaced by any uniform upper bound on

\[
2d_{XY}+M_{p,XY}^{1/(p-1)}d_{XY}^{(p-2)/(p-1)}-I_{XY}^2,
\]

or by the tail expression in (A). For \(I_{XY}\le\varepsilon\) and \(M_{p,XY}\le M\), a convenient nonnegative bound is

\[
\delta^2=2\varepsilon+M^{1/(p-1)}\varepsilon^{(p-2)/(p-1)}.
\]

The combinatorial reconstruction and omitted-variance arguments then apply unchanged. This establishes a precise weakening of the spectral assumption. It gives no unrestricted communication-capacity formula by itself.

## 8. Prior-art boundary

The central-condition-to-Bernstein comparison, the need to control positive tails, functional domination, and energy-constrained entropy continuity are established subjects. The elementary Hölder derivation here should be presented as a concrete extension, not as evidence of a previously unknown general law. The exact conditional specialization, sharpness family and density-of-states counterexample need a more focused priority audit before a novelty claim.

Primary sources checked:

1. T. van Erven, P. D. Grünwald, N. A. Mehta, M. D. Reid and R. C. Williamson, *Fast Rates in Statistical and Online Learning*, JMLR 16 (2015), 1793–1861. https://jmlr.org/papers/v16/vanerven15a.html . The central condition and its relation to Bernstein conditions are explicit; the distinction between one-sided and two-sided control is established.
2. P. D. Grünwald and N. A. Mehta, *Fast Rates for General Unbounded Loss Functions: From ERM to Generalized Bayes*, JMLR 21(56) (2020), 1–80. https://jmlr.org/papers/v21/18-488.html . The abstract explicitly separates a lower-tail condition from an upper-tail witness condition. This is close conceptual prior art for replacing boundedness by tail control.
3. I. Sason and S. Verdú, *f-Divergence Inequalities*, IEEE TIT 62(11) (2016), 5973–6006. https://arxiv.org/abs/1508.00335 . Functional domination and moment comparisons are existing techniques.
4. A. Winter, *Tight uniform continuity bounds for quantum entropies: conditional entropy, relative entropy distance and energy constraints*, CMP 347 (2016), 291–313. https://arxiv.org/abs/1507.07775 . The energy-constraint results concern entropies and related information quantities; the bounded-energy second-moment example above does not contradict those results.
5. T. Kaji, *The Hellinger bounds on the Kullback–Leibler divergence and the Bernstein norm*, Japanese Economic Review 77 (2026), 333–354. https://link.springer.com/article/10.1007/s42973-026-00243-x . This is particularly close: Theorem 2(ii) controls log-likelihood moments by Hellinger distance plus their positive tails, while 2(i) controls the tail first moment by KL and 2(iii) uses Hölder interpolation. Combining its tail bounds with interpolation gives the power in (B), up to constants. Our remainder-weighted proof supplies a simple coefficient-one leading bound and proves its sharpness for actual compatible marginals. The general tail-control mechanism and power-law interpolation should therefore not be promoted as new principles.

The diagnostics accompanying this note independently evaluate the faithful tables and test the scalar bound on randomly generated normalized likelihood laws. They provide error detection and numerical illustrations, not proof or novelty certification.
