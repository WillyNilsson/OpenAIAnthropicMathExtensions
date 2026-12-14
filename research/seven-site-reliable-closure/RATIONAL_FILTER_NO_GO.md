# The uniform compatible rational-filter estimate is false

Joint analytic note for the seven-site reliable-capacity investigation.

14 December 2026. Research directed by Willy Nilsson. Mathematical work and
technical implementation by ChatGPT, with independent agent reviews.

## Theorem and its exact meaning

Let \(\Gamma\) be a normalized locally isometrically encoded
\(\mathrm{GHZ}_K\) on three pairs of \(D\)-dimensional ports.
Use the crossed flattening \(\mathcal M\) and the two-port
subsystem \(W\) of the source proof, and put

\[
 T=(K/D)\rho_W^\Gamma,\qquad
 f_\varepsilon(t)=\frac{t}{t+\varepsilon}.
\]

**Theorem.** For every fixed \(2<p\le\infty\), there are no
constants \(C>0\) and finite \(s\ge0\), independent of dimension
and of the compatible embedding, such that

\[
 \|\mathcal M[f_\varepsilon(T)\Gamma]\|_p
 \le C\varepsilon^{-s}K^{-(1/2-1/p)}
 \quad(0<\varepsilon\le1)
 \tag{H}
\]

holds for all admissible embeddings. The failure already occurs
within the physical dimension sequence \(D=4^n\), \(K=D^2\).

This closes the proposed uniform rational-filter route in
`COMPATIBLE_FILTER_TARGET.md`. It does **not** prove or disprove
a permanent unrestricted reliable-capacity gap. The interval
\([23/6,4]\) is unchanged. The theorem concerns the uniform
analytic estimate (H), not the set of helper states realizable
by a reliable LOCC protocol.

Complex powers appear only inside the mathematical contradiction. They are
not asserted to be local operations available to the network participants.

The proof combines a renormalized Mellin integral and tensorization
with an explicit small-angle compatible family. An exact
standard-library arithmetic checker certifies the family's Taylor
coefficients and a nonflat limiting phase orbit. No inference from
floating-point numerical optimization is used.

## 1. Integer powers are controlled

Set \(a=1/2-1/p\). The first-power matrix-family factorization
and subsequent operator-norm contraction in
`../../notes/advantage.tex`, subsection “An unrestricted finite-block
converse”, establish

\[
 \|\mathcal M(T^j\Gamma)\|_\infty\le K^{-1/2},\qquad
 \|\mathcal M(T^j\Gamma)\|_2\le1
 \quad(j=1,2,\ldots).
\]

Interpolation gives

\[
 \|\mathcal M(T^j\Gamma)\|_p\le K^{-a}\quad(j\ge1).
 \tag{1}
\]

The obstruction below is consistent with all these integer-power
bounds.

## 2. A hypothetical rational bound forces exact complex-power bounds

This step is independently developed in
`MELLIN_NECESSARY_CONDITION.md`. The essential details are included
here so the no-go argument is self-contained.

Assume (H). An auxiliary \(D_0=4,K_0=16\) embedding can be chosen
as the product of a \(\mathrm{GHZ}_4\) on the left crossed triple
and one on the right. Its crossed flattening has rank one and
Schatten norm one, and its operator \(T_0\) is \(I/4\). Tensoring
with it gives

\[
 D'=4D,\quad K'=16K,\quad T'=T\otimes(I/4).
\]

Applying (H) at \(\varepsilon=E/4\) extends its consequence to
\(0<E\le2\):

\[
 \|\mathcal M[f_E(T)\Gamma]\|_p
 \le C_*E^{-s}K^{-a},\qquad
 C_*=C\max\{1,4^{s-2a}\}.
 \tag{2}
\]

All dimensions remain powers of four.

Let \(z\) be complex, with \(\sigma=\operatorname{Re}z>s\),
\(\sigma>0\), and choose an integer \(m\ge0\) such that
\(\sigma<m+1\). For noninteger \(z\), the renormalized Mellin
identity is

\[
\begin{aligned}
 t^z=\frac{\sin\pi z}{\pi}\Bigg[&
 \int_0^2 E^{z-1}f_E(t)\,dE\\
 &+\int_2^\infty E^{z-1}
  \left(f_E(t)-\sum_{j=1}^m(-1)^{j-1}t^jE^{-j}\right)dE\\
 &+\sum_{j=1}^m(-1)^{j-1}t^j\frac{2^{z-j}}{j-z}
 \Bigg].
\end{aligned}
 \tag{3}
\]

Here \(0^z=0\). For \(0<\operatorname{Re}z<1\), (3) follows
from the ordinary beta integral by splitting it at two and
subtracting powers only on the tail. The exact remainder is

\[
 f_E(t)-\sum_{j=1}^m(-1)^{j-1}t^jE^{-j}
 =\frac{(-1)^m t^{m+1}}{E^m(t+E)}.
\]

Both integrals therefore continue analytically to
\(0<\operatorname{Re}z<m+1\); the displayed finite terms give
the corresponding analytic continuation of the beta integral.
Positive real integer powers can instead be handled directly by
(1).

Apply (3) to the finite spectrum of \(T\), and then to
\(\Gamma\). Equation (2) makes the first integral bounded in
Schatten norm by
\(C_*K^{-a}2^{\sigma-s}/(\sigma-s)\). On \(E\ge2\), the
Neumann expansion and (1) bound the second integrand's matrix
norm by \(2K^{-a}E^{\sigma-m-2}\). The finite sum is controlled
by (1). Thus, for each fixed \(z\) with real part greater than
\(s\), there is a finite dimension-independent constant \(C_z\)
such that

\[
 \|\mathcal M(T^z\Gamma)\|_p\le C_zK^{-a}.
 \tag{4}
\]

No uniformity in \(\operatorname{Im}z\) is asserted or needed.

Now fix \(z\) and a single embedding, and take \(N\) tensor
copies. Tensor products of the terminal matrix families are still
orthonormal, their \(T\) operators tensor exactly, and
\((T^{\otimes N})^z=(T^z)^{\otimes N}\). Crossed flattening
commutes with this tensor product up to row and column
permutations, and Schatten norms multiply. Equation (4) yields

\[
 \left(K^a\|\mathcal M(T^z\Gamma)\|_p\right)^N\le C_z.
\]

Taking \(N\)-th roots gives the exact necessary condition

\[
 \boxed{\ K^a\|\mathcal M(T^z\Gamma)\|_p\le1
 \quad\text{whenever }\operatorname{Re}z>s.\ }
 \tag{5}
\]

The order here matters: \(z\) is fixed before tensorization.
The next step constructs fixed-dimensional examples and values
of \(z\) that violate (5).

## 3. An exact one-parameter family of compatible embeddings

Use the eight signed coordinate pairs in
`scalar_multiplier_certificate.json` and in Section 2 of
`SCALAR_MULTIPLIER_OBSTRUCTION.md`. Replace their fixed rotation
entries by

\[
 c(\theta)=\frac{1-\theta^2}{1+\theta^2},\qquad
 s(\theta)=\frac{2\theta}{1+\theta^2}.
 \tag{6}
\]

The rotation \(R_{ij}^{\tau}(\theta)\) has the two-by-two block
\(\left(\begin{smallmatrix}c&-\tau s\\\tau s&c\end{smallmatrix}\right)\),
where \(\tau=\pm1\). The controlled bases are

| Label | \(U_s(\theta)\) | \(V_r(\theta)\) |
|---|---|---|
| 0 | \(R_{02}^{+}(\theta)\) | \(R_{03}^{-}(\theta)\) |
| 1 | \(R_{12}^{-}(\theta)\) | \(R_{03}^{+}(\theta)\) |
| 2 | \(R_{13}^{-}(\theta)\) | \(R_{01}^{-}(\theta)\) |
| 3 | \(R_{01}^{-}(\theta)\) | \(R_{02}^{-}(\theta)\) |

For \(r,s\in\{0,1,2,3\}\), put \(w=r+s\pmod4\), and set

\[
 \begin{aligned}
 A_{r,s}&=|r\rangle\langle s|,\\
 B_{r,s}(\theta)&=|U_s(\theta)e_w\rangle\langle s|,\\
 C_{r,s}(\theta)&=|r\rangle\langle V_r(\theta)e_w|.
 \end{aligned}
 \tag{7}
\]

For every real \(\theta\), the three families are complete
Hilbert--Schmidt orthonormal bases. They therefore define a
normalized compatible \(D=4,K=16\) embedding \(\Gamma_\theta\).
All entries are rational functions of \(\theta\), and are
rational numbers whenever \(\theta\) is rational.

Write \(\kappa_{r,s}(\theta)=U_s(\theta)e_w\otimes
V_r(\theta)e_w\). The relevant operator is

\[
 T_\theta=\frac14\sum_{r,s}
 |\kappa_{r,s}(\theta)\rangle
 \langle\kappa_{r,s}(\theta)|.
 \tag{8}
\]

At \(\theta=0\), this is the rank-four projector

\[
 P=\sum_{w=0}^3|w,w\rangle\langle w,w|.
\]

Identify its range with \(\mathbb C^4\), in the order
\(|0,0\rangle,\ldots,|3,3\rangle\), and write \(Q=I-P\).
The compatible \(\Gamma_0\) is the Latin embedding of (2)--(3)
in the scalar-multiplier note.

## 4. The effective generator and its exact certificate

The expansion convention is

\[
 T_\theta=P+\theta T_1+\theta^2T_2+O(\theta^3);
 \tag{9}
\]

\(T_2\) is the coefficient of \(\theta^2\), not the second
derivative. Each rotation expands as
\(I+2\tau\theta J_{ij}-2\theta^2P_{ij}+O(\theta^3)\), where
\(J_{ij}e_i=e_j\), \(J_{ij}e_j=-e_i\), and \(P_{ij}\) projects
onto the two rotated coordinates.

Direct exact arithmetic gives \(PT_1P=QT_1Q=0\). The effective
generator on the eigenvalue-one cluster is

\[
 \begin{aligned}
 G&=-\bigl(PT_2P+PT_1QT_1P\bigr)\\[0.3em]
 &=\begin{pmatrix}
 5&-1/2&-1/2&0\\
 -1/2&3&0&0\\
 -1/2&0&9/4&0\\
 0&0&0&11/4
 \end{pmatrix}.
 \end{aligned}
 \tag{10}
\]

The **plus sign inside the parentheses** is essential: this is
the second-order shift of the cluster near eigenvalue one, after
mixing with the cluster near zero. The checker
`verify_rotation_limit.py` derives \(T_1,T_2\) from the eight
rotations and verifies (10) with exact fractions.

For completeness, the finite-dimensional reduction giving this
generator can be proved directly. Relative to \(P\oplus Q\),
the blocks of \(T_\theta\) have the form

\[
 \begin{pmatrix}
 I+\theta^2 A+O(\theta^3)&\theta B+O(\theta^2)\\
 \theta B^*+O(\theta^2)&O(\theta^2)
 \end{pmatrix},
 \quad A=PT_2P,\quad B=PT_1Q.
\]

The invariant subspace near eigenvalue one is the graph of
an analytic matrix \(X_\theta\) with
\(X_\theta=\theta B^*+O(\theta^2)\). One obtains this by solving
the graph-invariance equation

\[
 QT_\theta P+QT_\theta QX_\theta
 =X_\theta(PT_\theta P+PT_\theta QX_\theta).
\]

At \(\theta=0,X=0\), its derivative in \(X\) is minus the
identity, so the finite-dimensional analytic implicit-function
theorem applies. Normalize the graph columns to the isometry

\[
 J_\theta=\binom{I}{X_\theta}
             (I+X_\theta^*X_\theta)^{-1/2}.
\]

Expanding its compression gives

\[
 J_\theta^*T_\theta J_\theta
 =I+\theta^2(A+BB^*)+O(\theta^3)
 =I-\theta^2G+O(\theta^3).
 \tag{11}
\]

This also establishes the coefficient convention and the sign
in (10) without an appeal to a numerical eigendecomposition.

## 5. A fixed phase produces a nonflat crossed spectrum

Let \(F_4\) be the unitary Fourier matrix with entries
\((F_4)_{u,k}=\frac12 e^{2\pi iuk/4}\). For real \(\beta\), set
\(U_\beta=e^{-i\beta G}\), and define

\[
 q(\beta)=|(U_\beta F_4)_{0,1}|^2.
\]

Equation (10) yields

\[
 q(0)=\frac14,\qquad
 q'(0)=\frac{G_{0,1}-G_{0,3}}2=-\frac14.
 \tag{12}
\]

The maximum absolute row sum of \(G\) is six. Since \(G\) is
symmetric, \(\|G\|_\infty\le6\) in operator norm. For unit
vectors, differentiating a matrix-exponential amplitude twice
gives \(|q''(\beta)|\le4\|G\|_\infty^2\le144\). Taylor's
inequality therefore gives, at the explicit phase time
\(\beta=1/512\),

\[
 q(\beta)\le\frac14-\frac\beta4+72\beta^2
 =\frac14-\frac7{32768}=\frac{8185}{32768}<\frac14.
 \tag{13}
\]

The checker verifies every rational coefficient and bound in
(12)--(13).

Act by \(U_\beta\) on the \(P\) support of the Latin state
\(\Gamma_0\). Its crossed flattening has four blocks, indexed
by \(u\), with entries

\[
 (X_\beta^{(u)})_{r,s}=\frac14(U_\beta)_{u,r+s\pmod4}.
\]

Consequently its sixteen singular values are

\[
 \sigma_{u,k}(X_\beta)
 =\frac12|(U_\beta F_4)_{u,k}|.
 \tag{14}
\]

They have squared sum one, since \(U_\beta\) is unitary, and
there are at most \(K=16\) nonzero singular values. Equation
(13) shows that the singular values are not all \(1/4\).
Strict convexity of the power mean therefore gives

\[
 16^{1/2-1/p}\|X_\beta\|_p>1
 \quad\text{for every }2<p\le\infty.
 \tag{15}
\]

For finite \(p>2\), this is the strict inequality between the
\(\ell_p\) and \(\ell_2\) norms of a nonflat sixteen-component
vector. For \(p=\infty\), a nonflat vector with squared sum one
and at most sixteen components has a component greater than
\(1/4\).

## 6. The actual compatible complex powers converge to that phase

Fix any \(\sigma>0\), keep \(\beta=1/512\), and put

\[
 z_\theta=\sigma+i\beta/\theta^2.
\]

The high-cluster operator in (11) has logarithm

\[
 \log(J_\theta^*T_\theta J_\theta)
 =-\theta^2G+O(\theta^3).
\]

Multiplying by \(z_\theta\) gives a norm limit of
\(-i\beta G\): its real part contributes \(O(\theta^2)\), and
the product of the imaginary part with the remainder is
\(O(\theta)\). Continuity of the finite-dimensional matrix
exponential then yields

\[
 (J_\theta^*T_\theta J_\theta)^{z_\theta}
 \longrightarrow e^{-i\beta G}.
 \tag{16}
\]

The complementary spectral cluster of \(T_\theta\) converges
to zero. Its complex-power norm is the \(\sigma\)-th power
of its largest eigenvalue, so it tends to zero regardless of
\(\operatorname{Im}z_\theta\). At zero eigenvalues the convention
is \(0^z=0\) for \(\operatorname{Re}z>0\).

Since \(J_\theta\) converges to the inclusion of \(P\) and
\(\Gamma_\theta\to\Gamma_0\), (16) proves

\[
 \mathcal M(T_\theta^{z_\theta}\Gamma_\theta)
 \longrightarrow X_\beta
 \tag{17}
\]

in every Schatten norm. All matrices here have the fixed base
dimensions \(D=4,K=16\); no interchange with a growing-dimension
limit is required for (17).

## 7. Contradiction and quantifier order

Suppose (H) held for some fixed \(p>2,C,s\). Choose a fixed
\(\sigma>\max\{s,0\}\). The necessary condition (5) applies
to every \(\theta>0\) and its particular complex number
\(z_\theta=\sigma+i\beta/\theta^2\):

\[
 16^{1/2-1/p}
 \|\mathcal M(T_\theta^{z_\theta}\Gamma_\theta)\|_p\le1.
\]

Taking the fixed-dimensional limit (17) contradicts (15).
Equivalently, one can first choose a sufficiently small fixed
positive \(\theta\) for which the strict inequality already
holds, then hold its \(z_\theta\) fixed while tensorizing. Any
finite \(C_{z_\theta}\), however large, is then contradicted by
enough tensor copies.

Thus (H) is impossible for every fixed \(p>2\) and every finite
polynomial exponent \(s\). The argument preserves
\(D=4^n,K=16^n\) throughout.

## 8. Reproducibility and limits

The exact local checker is

    python3 research/seven-site-reliable-closure/verify_rotation_limit.py \
      --output research/seven-site-reliable-closure/rotation-limit-certificate-check.json

It uses Python's standard library, reads the eight rotations from
`scalar_multiplier_certificate.json`, and imports exact matrix
routines from `verify_scalar_multiplier_certificate.py`. The saved
run passed in approximately 0.03 seconds after imports. It derives
the Taylor coefficients, verifies the effective generator and the
nonflatness bound, and has no network access or implicit writes.

The companion `MELLIN_NECESSARY_CONDITION.md` gives the full
constant in the renormalized Mellin estimate and an additional
top-projector consequence. The independent fixed-angle certificate
in `SCALAR_MULTIPLIER_OBSTRUCTION.md` remains a valid, simpler
obstruction to arbitrary bounded spectral multipliers; it is not
needed as an unproved numerical premise of this no-go theorem.

The analytic graph-subspace argument, Mellin representation,
tensorization, and limiting singular-value calculation are written
proofs. The exact checker certifies their stated finite coefficients
and inequalities. No new Lean certification or permanent capacity
gap is asserted.
