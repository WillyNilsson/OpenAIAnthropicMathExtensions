# Coherent entropy frontier: structured families and a local diagnostic

## Status and scope

This continuation starts from published checkpoint
`bce48e44ea37fe35deba1d9dc43d1be719c1f52a`. It does **not** prove or disprove
the unrestricted coherent Shannon inequality

\[
 S(A_rB_qC_r)+2S(B_qC_p)\ge 4\log_2D.                 \tag{1}
\]

The seven-site reliable LOCC capacity therefore remains in
\([23/6,4]\). The results below comprise an exact spectral calculation
and a uniform dimension-dependent estimate for one structured family,
bounded searches outside the previously proved class, and a numerical
tangent diagnostic at a nonflat equality state. Numerical nonviolations
are not proofs of (1).

All six port dimensions are \(D\), and the order is
\((A_r,A_s,B_s,B_q,C_p,C_r)\). Write
\(L=A_rB_qC_r\), \(R=A_sB_sC_p\), and \(W=B_qC_p\). The states tested are
actual full coherent encodings

\[
 |\Gamma\rangle=D^{-1}\sum_{i=1}^{D^2}
 |a_i\rangle|b_i\rangle|c_i\rangle,                  \tag{2}
\]

where each recipient's codewords form a complete orthonormal basis.
Thus all recipient marginals are \(I/D^2\), all individual port
marginals are \(I/D\), and (1) is equivalently
\(S(L)\ge 2I(B_q:C_p)\).

The weighted, incomplete, rectangular one-controlled-family theorem
in `../continuation/ENTROPY_GENERAL.md` remains a proved result. In
particular, arbitrary internally entangled A and C bases are already
allowed when B has a controlled product basis. The new searches below
distinguish cases with both B and C internally entangled from cases
still covered by that theorem.

## 1. Maximally entangled local bases make the target trivial

Suppose every B codeword is maximally entangled across \(B_s:B_q\).
Then \(\rho_{B_q}^i=I/D\). Tracing out the orthonormal A codewords in
(2) gives

\[
 \rho_W=D^{-2}\sum_i\rho_{B_q}^i\otimes\rho_{C_p}^i
        =\frac{I}{D}\otimes\frac{I}{D}.
\]

The second equality uses completeness of the C basis. Consequently
\(S(W)=2\log_2D\), so (1) follows simply from \(S(L)\ge0\).
The same statement holds with B and C exchanged. Thus choosing a full
Bell basis or a unitary-error basis at either recipient, by itself,
cannot produce a counterexample. Partially entangled deformations are
the relevant cases for this route.

## 2. Exact spectra for three physical partial swaps

Start from the split seed

\[
 |\Gamma_0\rangle=D^{-1}\sum_{r,s}
 |r,s\rangle_A|s,r\rangle_B|s,r\rangle_C.
\]

It is a tensor product of a \(\mathrm{GHZ}_D\) on L and a
\(\mathrm{GHZ}_D\) on R. For \(T=A,B,C\), let \(F_T\) swap the two
physical ports at T, and apply

\[
 U_T(\theta_T)=\cos\theta_T I+i\sin\theta_T F_T.
\]

The resulting state is an admissible encoding (2) for every real
triple of angles. Since \(F_AF_BF_C\Gamma_0=\Gamma_0\), it has the
four-term expansion

\[
 \Gamma=u_0\Gamma_0+u_AF_A\Gamma_0+u_BF_B\Gamma_0+u_CF_C\Gamma_0,
                                                               \tag{3}
\]

where, with \(c_T=\cos\theta_T\) and \(s_T=\sin\theta_T\),

\[
\begin{aligned}
 u_0&=c_Ac_Bc_C-i s_As_Bs_C,\\
 u_A&=i s_Ac_Bc_C-c_As_Bs_C,\\
 u_B&=i c_As_Bc_C-s_Ac_Bs_C,\\
 u_C&=i c_Ac_Bs_C-s_As_Bc_C.
\end{aligned}                                                    \tag{4}
\]

Put \(w_j=|u_j|^2\) and \(v=u_A+u_B+u_C\). Directly from (4),
\(\sum_jw_j=1\) and \(\sum_ju_j=e^{i(\theta_A+\theta_B+\theta_C)}\).

### 2.1 Crossed-cut spectrum

For each of the three swapped terms in (3), the configurations
\(r\ne s\) occupy a different two-equal-one-different pattern on both
sides of the L:R flattening. These three row sectors, and their
corresponding column sectors, are orthogonal. Their squared singular
values are

\[
 \frac{w_A}{D^2},\quad\frac{w_B}{D^2},\quad\frac{w_C}{D^2},
 \qquad\text{each with multiplicity }D(D-1).
\]

On the remaining all-equal-port sector, the flattening is the
\(D\times D\) matrix
\((u_0/D)J+(v/D)I\). Hence the complete nonzero L spectrum, including
values that may become zero for special angles, is

\[
\boxed{\begin{array}{c|c}
\text{eigenvalue}&\text{multiplicity}\\ \hline
 |u_0+v/D|^2&1\\
 |v|^2/D^2&D-1\\
 w_A/D^2&D(D-1)\\
 w_B/D^2&D(D-1)\\
 w_C/D^2&D(D-1).
\end{array}}                                                     \tag{5}
\]

Zeros complete the list to \(D^3\) entries.

### 2.2 W spectrum and a uniform entropy estimate

Define

\[
 q=s_B^2c_C^2+c_B^2s_C^2=w_B+w_C.
\]

Tracing the actual state gives

\[
 \rho_W=(1-q)\frac{I}{D^2}
       +\frac qD\sum_r|rr\rangle\langle rr|.                     \tag{6}
\]

It is independent of the operation at A, as it must be. Its eigenvalues
are \(q/D+(1-q)/D^2\) with multiplicity D and \((1-q)/D^2\) with
multiplicity \(D(D-1)\). Concavity of entropy yields

\[
 S(W)\ge(2-q)\log_2D.                                           \tag{7}
\]

Every eigenvalue in the last three rows of (5) is at most \(D^{-2}\).
Those rows carry total mass \((1-1/D)(1-w_0)\). Keeping only their
nonnegative entropy contributions therefore gives

\[
 S(L)\ge 2(1-1/D)(1-w_0)\log_2D.
\]

Combining this with (7) proves the following uniform estimate, with
angles permitted to depend on D:

\[
\boxed{\begin{aligned}
 S(L)+2S(W)-4\log_2D
 &\ge 2\left[w_A-\frac{1-w_0}{D}\right]\log_2D\\
 &\ge-\frac{2\log_2D}{D}.
\end{aligned}}                                                   \tag{8}
\]

This rules out an extensive negative defect within this particular
single partial-swap ansatz as D increases. It does not prove (1) at
every finite D and does not cover arbitrary unitaries at A. A tensor
power of a hypothetical finite-D counterexample would in general
leave this ansatz, so (8) is not a tensor-stable exclusion for the
unrestricted problem.

For any fixed triple of angles with \(w_A>0\), the first bound in (8)
is nonnegative once \(D\ge(1-w_0)/w_A\). If \(w_A=0\), then

\[
 s_A^2c_B^2c_C^2+c_A^2s_B^2s_C^2=0.
\]

Both nonnegative terms vanish. If \(s_A=0\), either \(s_B=0\) or
\(s_C=0\); if \(c_A=0\), either \(c_B=0\) or \(c_C=0\); otherwise
one of B and C has sine zero and the other has cosine zero. In each
case at least one of B and C is a monomial endpoint of the partial
swap. The previous one-controlled theorem then proves (1) exactly.
Thus every fixed triple obeys (1) for all sufficiently large D.

`entropy_partial_swap_spectra.py` checks (5) and (6) against the full
six-port state for 36 cases at D=2,3,4, including endpoint and signed
angles. The maximum spectral discrepancy was
`2.220446049250313e-16`. The written argument above proves the formulas;
the floating-point calculation is a diagnostic reproduction.

## 3. Bounded searches beyond one controlled family

The scripts use the validated entropy gradient from
`../audit_coherent_entropy_search.py`. They retain exact local-unitary
parameterizations, so all tested vectors are compatible encodings.
Optimization changes A while retaining each chosen structured B/C
pair. Results record attained values, iteration counts and gradient
residuals. An attained positive slack is not a lower bound on the
uncomputed global minimum.

### 3.1 Partial swaps and phase-dependent pair rotations

`entropy_symmetric_search.py` examines D=2,3,4. The B/C transformations
are physical partial swaps, real rotations of the pairs
\(\{|r,s\rangle,|s,r\rangle\}\), and pair rotations with correlated or
independent complex phases. Six angle pairs and three A starts
(identity, swap and Haar) give 72 B/C choices and **216** optimization
trajectories, each capped at 300 iterations. The seed is 2026121501.

No negative slack was attained. The smallest value was
`0.18610476391414377` bits at D=2, with a real pair-rotation family,
angles 0.1 and 1.47, and the Haar A start. Its entropies were
\(S(L)=2.025245423921867\) and \(S(W)=1.0804296699961384\).
The cap was reached with squared A-gradient norm
`1.948827201708307e-05`; it is not asserted to be a stationary point.

The full log and corresponding local bases are
`entropy_symmetric_results.json` and `entropy_symmetric_best.npz`.

### 3.2 Correlated rotations about a nonflat Shannon equality state

The D=4 seed uses labels \(r=(a,x)\), \(s=(b,y)\), with all four
components binary and \(w=a\mathbin{\oplus}b\). Write

\[
\begin{array}{c|cc}
 &f(r,s)&g(r,s)\\ \hline
 w=0 &(w,x+y\bmod2)&(w,x+y\bmod2)\\
 w=1 &(w,x)&(w,y).
\end{array}
\]

The codewords are \(a_{r,s}=|r,s\rangle\),
\(b_{r,s}=|s,f(r,s)\rangle\), and
\(c_{r,s}=|g(r,s),r\rangle\). These are complete permutation bases.
The equality state has \(S(L)=3\), \(S(W)=5/2\), and nonflat reduced
spectra. It was chosen because tensor products of the simple flat
equality states need not expose the same directions.

`entropy_mode_rotation_search.py` applies correlated B/C column
rotations generated by label-bit XOR involutions that exchange the
two modes. It checks matching and mismatched involutions, four angles
and two phases, then optimizes A from identity and Haar starts. There
are 80 B/C choices, **160** optimization trajectories, and **84**
trajectories whose B and C codewords both have positive average
internal entanglement. The seed is 2026121502.

No Shannon violation was attained. Among the cases with both families
internally entangled, the smallest slack was
`0.04826007698201806` bits. It has equal mask 6 rotations, angles 0.03,
phases \(\pi/2\), identity A start, and

\[
 S(L)=3.0084885388368403,\qquad
 S(W)=2.5198857690725887.
\]

Its internal entanglements are
\(e_B=e_C=0.010401118527658683\) bits and its squared A-gradient norm
is `2.2193853481286877e-13` after eight iterations.

The script also tests the sufficient, unproved purification bridge

\[
 S(L)\stackrel{?}{\ge}I(B_qC_r:B_sC_p)-e_B-e_C.                  \tag{9}
\]

It finds no violation. The smallest attained bridge slack among the
both-entangled cases is `0.013126289971101546` bits, at equal mask 13,
angles 0.03 and phases \(\pi/2\). The overall smaller minima in the
JSON have \(e_C=0\) and remain in the already proved class; they are
not new evidence outside that class.

The full records and best local bases are
`entropy_mode_rotation_results.json`,
`entropy_mode_rotation_best.npz`, and
`entropy_mode_rotation_bridge_best.npz`.

## 4. A tangent diagnostic at nonflat equality

At the same D=4 equality seed, \(\rho_L\) has rank 10 and
\(\rho_W\) rank 6. A generic small perturbation creates eigenvalues
of order \(\epsilon^2\), whose entropy contributes a positive
\(\epsilon^2\log(1/\epsilon)\) term. A generic Hessian calculation
therefore does not isolate the difficult directions.

`entropy_tangent_search.py` constructs all 736 independent real
local-unitary tangent directions: 16 diagonal Hermitian generators
at A and 240 offdiagonal Hermitian generators at each of A, B and C.
Diagonal phases at B and C are redundant with the diagonal A phases.
The tangent Gram matrix is \(I/16\).

For each cut, the script projects the first-order flattening onto the
block with both row and column in the kernel of the unperturbed
flattening. This is the block that creates new singular values at
first order. The common numerical kernel of the two rank-creating
maps has dimension **170**; the smallest nonzero eigenvalue of the
combined leakage Gram matrix is `0.031249999999999965`.

Only on that 170-dimensional space does the script evaluate a
finite-difference projected Hessian. The diagnostic results are:

| Difference step | Smallest Hessian eigenvalue | Hessian asymmetry norm |
| --- | ---: | ---: |
| `3e-4` | `-8.747862356154502e-9` | `1.5638790863687427e-7` |
| `1e-4` | `-9.71355530539665e-10` | `1.7377924818749893e-8` |

The small negative values shrink approximately quadratically with
the difference step and are below the asymmetry diagnostic. Following
the putatively most negative direction by actual exponential unitaries
gives positive slack at steps 0.1, 0.03 and 0.01. At step 0.003 the
smallest recorded slack is `-2.6645352591003757e-14`, at floating-point
roundoff scale. These are not counterexamples.

The calculation does not certify local minimality: it is numerical,
and higher-order directions remain possible. It does show why
reporting the tiny finite-difference negative Hessian eigenvalue as a
disproof would be incorrect. The records are
`entropy_tangent_results.json` and `entropy_tangent_direction.npz`.

## 5. What remains unresolved

For fixed B and C, optimizing A in (2) is an entanglement-of-purification
problem for the crossed \(B_qC_r:B_sC_p\) marginal, with the purifier
restricted to a prescribed \(D\times D\) split. The usual lower bound
by half the quantum mutual information does not prove (1). Neither
the stronger assertion \(E_P\ge I\) on arbitrary separable states nor
the more general assertion \(E_P+E_F\ge I\) has been established here.
They must not be used as background facts.

No true coherent counterexample to (1) or (9) was found in the
specified searches. No assertion is made about other dimensions,
other structured families, global optimization of these families, or
tensor powers outside their stated forms. The completed tests do not
justify changing the unrestricted reliable-capacity interval.

Independent proof audits during this continuation accepted the
all-cut completely-PPT relaxation in `PPT_RELAXATION.md` and the
dimensional and constant-factor-window filter obstructions in
`adversary_dimensional_filter_obstruction.md`. Those results concern
different mathematical relaxations and do not resolve (1).

The audit also accepted Sections 4–5 of
`operational_constructive_frontier.md`: arbitrary terminal LOCC after
all-site adaptive stabilizer preprocessing that eliminates the helpers
has exact seven-site yield \(\lfloor23n/6\rfloor\) and reliable rate
23/6. The primary inputs were independently checked in
[BCY, version 5, Lemma 1, equation (35)](https://arxiv.org/pdf/1010.1750v5)
and [BFG, Theorem 5](https://arxiv.org/pdf/quant-ph/0504208). The audit
checked the coherent two-outcome-register calculation, the direction
of the regularized-REE convexity bound, selective monotonicity of the
minimum, integer packing of the tripartite Bell normal form, the
positive-branch source pullback, and Fano-envelope averaging. The
half-integer branch bound is valid uniformly in growing-block
ensembles. This is a new restriction on when a useful nonstabilizer
operation must occur, not an unrestricted converse.
