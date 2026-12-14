# An exact obstruction to bounded compatible spectral multipliers

Working note for the seven-site reliable-capacity investigation.

## Result and boundary

There is **no dimension-independent constant** \(C\) for which every
compatible GHZ embedding satisfies

\[
 \|\mathcal M[T h(T)\Gamma]\|_\infty
 \le \frac{C}{\sqrt K}
 \qquad (|h|\le1).
 \tag{1}
\]

The counterexamples have the exact physical dimensions
\(D=4^m\), \(K=D^2=16^m\). The functions \(h\) can be taken to
be nonnegative indicators of the largest eigenvalue. An exact
rational certificate proves a base ratio greater than \(6/5\),
and tensor powers amplify it to greater than \((6/5)^m\).

Thus replacing the constant one by a universal constant two, or
another fixed constant, does not repair the arbitrary-multiplier
estimate. The same construction rules out its normalized Schatten
version for every fixed \(p\ge16\). No claim for all \(2<p<16\)
is made here.

**This scalar-multiplier argument alone does not refute the
rational-filter hypothesis** in `COMPATIBLE_FILTER_TARGET.md`.
The subsequent theorem in `RATIONAL_FILTER_NO_GO.md` does refute
that uniform polynomial hypothesis, using the small-angle version
of this construction and a separate Mellin argument. The relevant
rational multiplier after the
first power of \(T\) is

\[
 h_\varepsilon(t)=\frac{\varepsilon}{t+\varepsilon},
\]

which is a specific decreasing function. The top-eigenvalue
indicators used below have a different shape. The unrestricted
reliable-capacity interval remains \([23/6,4]\).

## 1. Why positivity and operator order alone do not suffice

There is a simple analytic obstruction before imposing the scalar
functional-calculus condition. Let \(r,s\) range over
\(\mathbb Z_D\), put \(w=r+s\), and choose

\[
 A_{r,s}=|r\rangle\langle s|,\quad
 B_{r,s}=|w\rangle\langle s|,\quad
 C_{r,s}=|r\rangle\langle w|.
 \tag{2}
\]

These are three complete Hilbert--Schmidt orthonormal matrix
families. The corresponding \(K=D^2\) dimensional GHZ embedding
has

\[
 \mathcal M(\Gamma)=\frac1D\sum_{r,s}
 |r,w,r\rangle\langle s,s,w|,
 \qquad
 T=\sum_w|w,w\rangle\langle w,w|=:P_{\rm diag}.
 \tag{3}
\]

For any positive contraction \(H\) on \(\mathbb C^D\), define

\[
 S=\sum_{u,v}H_{u,v}|u,u\rangle\langle v,v|.
\]

Then \(0\le S\le T\) and \(ST=TS=S\). Nevertheless, the crossed
flattening of \(S\Gamma\) splits into blocks indexed by \(u\),
with block entries \(D^{-1}H_{u,r+s}\). The singular values of a
matrix with entries depending on \(r+s\) are the absolute values
of its discrete Fourier coefficients. Consequently

\[
 D\|\mathcal M(S\Gamma)\|_\infty
 =\max_{u,k}\left|\sum_w H_{u,w}
                    e^{2\pi i k w/D}\right|.
 \tag{4}
\]

Let \(e_0\) be the first standard basis vector and
\(f=D^{-1/2}(1,\ldots,1)\). For

\[
 v=\frac{e_0+f}{\sqrt{2+2/\sqrt D}},\qquad
 H=|v\rangle\langle v|,
\]

the \(u=k=0\) term in (4) is

\[
 D\|\mathcal M(S\Gamma)\|_\infty
 =\frac{\sqrt D+1}{2}.
 \tag{5}
\]

Hence positivity, domination by \(T\), and commutation with \(T\)
cannot yield a dimension-independent bound. In this example,
\(S\) is not a scalar function of \(T\): it selects a direction
inside the degenerate eigenvalue-one space. The next construction
removes that distinction using an actual scalar spectral projector.

## 2. A rational compatible embedding in dimension four

Use the real rotation \(R_{ij}^{\sigma}\) that is the identity
outside coordinates \(i,j\), and on those coordinates has matrix

\[
 \begin{pmatrix}c&-\sigma s\\ \sigma s&c\end{pmatrix},
 \qquad c=\frac{99}{101},\quad s=\frac{20}{101},
 \quad\sigma\in\{-1,1\}.
 \tag{6}
\]

The equality \(c^2+s^2=1\) holds exactly. Choose four bases
\(U_s\) and four bases \(V_r\) as follows; the row index in the
table is the column-control label.

| Label | \(U_s\) | \(V_r\) |
|---|---|---|
| 0 | \(R_{02}^{+}\) | \(R_{03}^{-}\) |
| 1 | \(R_{12}^{-}\) | \(R_{03}^{+}\) |
| 2 | \(R_{13}^{-}\) | \(R_{01}^{-}\) |
| 3 | \(R_{01}^{-}\) | \(R_{02}^{-}\) |

For \(r,s\in\{0,1,2,3\}\), put \(w=r+s\pmod4\), and write
\(u_w^{(s)}=U_se_w\), \(v_w^{(r)}=V_re_w\). Define

\[
 A_{r,s}=|r\rangle\langle s|,\quad
 B_{r,s}=|u_w^{(s)}\rangle\langle s|,\quad
 C_{r,s}=|r\rangle\langle v_w^{(r)}|.
 \tag{7}
\]

Each family is a complete Hilbert--Schmidt orthonormal basis of
four-by-four matrices. For \(B\), different \(s\) have orthogonal
right factors and, at fixed \(s\), the \(u_w^{(s)}\) form a basis.
The corresponding statement for \(C\) uses its fixed left factor
at each \(r\). Thus (7) specifies an exact normalized compatible
GHZ state with \(D=4,K=16\).

Let \(M_W\) be its flattening across \(W\). After deleting zero
columns and permuting the others, its sixteen columns are

\[
 (M_W)_{r,s}=\frac14\,\kappa_{r,s},
 \qquad
 \kappa_{r,s}=u_w^{(s)}\otimes v_w^{(r)}.
 \tag{8}
\]

All entries are rational. The relevant operator is the exact
sixteen-by-sixteen rational matrix

\[
 T=4M_WM_W^{\mathsf T}
   =\frac14\sum_{r,s}
      |\kappa_{r,s}\rangle\langle\kappa_{r,s}|.
 \tag{9}
\]

Let \(P\) be the spectral projector at its largest eigenvalue.
The rational certificate establishes

\[
 4\|\mathcal M(TP\Gamma)\|_\infty
 >\frac{30059}{25000}>\frac65.
 \tag{10}
\]

In particular (10) is a counterexample to (1) with \(C=1\) and
the scalar function \(h=\mathbf1_{\{\lambda_{\max}(T)\}}\).

## 3. What the exact certificate proves

The data in `scalar_multiplier_certificate.json` contain the eight
rotations, a rational vector \(q\), and four rational test vectors.
The checker `verify_scalar_multiplier_certificate.py` uses only
Python's standard-library `Fraction` arithmetic. Every inequality
needed for (10) is an exact rational comparison. Its steps are as
follows.

First, it reconstructs the matrices in (7)--(9), verifies the two
terminal Gram matrices and the normalization of \(\Gamma\), and
checks exact symmetric \(LDL^{\mathsf T}\) factorizations. These
give

\[
 I-T>0,\qquad
 \operatorname{inertia}\!\left(T-\frac{122}{125}I\right)
 =(1\text{ positive},15\text{ negative},0\text{ zero}).
 \tag{11}
\]

The checker verifies each \(LDL^{\mathsf T}\) reconstruction as
well as the pivot signs. Thus \(T\) has exactly one eigenvalue
above \(a=122/125\), and \(P\) is a rank-one projector.

Put

\[
 Q=\frac{qq^{\mathsf T}}{q^{\mathsf T}q},\quad
 \rho=\frac{q^{\mathsf T}Tq}{q^{\mathsf T}q},\quad
 \eta^2=\frac{\|(T-\rho I)q\|_2^2}{q^{\mathsf T}q}.
\]

The exact data give \(\rho>a\) and

\[
 \frac{\eta^2}{(\rho-a)^2}<\frac1{100000^2}.
 \tag{12}
\]

To see why this is a projector certificate, expand the normalized
vector \(q/\|q\|\) in an eigenbasis of \(T\). Every component
orthogonal to the top eigenspace has spectral distance at least
\(\rho-a\) from \(\rho\). Therefore the sine of the angle to that
eigenspace is at most \(\eta/(\rho-a)\). For rank-one orthogonal
projectors this sine equals their operator-norm distance, giving

\[
 \|P-Q\|_\infty<\frac1{100000}.
 \tag{13}
\]

There is no floating-point eigenvector claim in (12): the
certificate contains an explicit rational \(q\), and the checker
evaluates its Rayleigh quotient and residual exactly.

Next define the four-by-four matrices

\[
 (C_q)_{r,s}=(q^{\mathsf T}M_W)_{r,s},\qquad
 R_q=\operatorname{reshape}_{4\times4}(Tq).
\]

The crossed flattening of \(TQ\Gamma\), up to row and column
permutations and zero extensions, is

\[
 \mathcal M(TQ\Gamma)
 \simeq \frac{C_q\otimes R_q}{q^{\mathsf T}q}.
 \tag{14}
\]

Indeed the \((r,s)\)-th column in (8) is sent by \(TQ\) to
\((Tq)(q^{\mathsf T}(M_W)_{r,s})/(q^{\mathsf T}q)\).
The crossed row indices are \((r,u,r)\), and the crossed column
indices are \((s,s,v)\), so the coefficient is exactly
\((C_q)_{r,s}(R_q)_{u,v}/(q^{\mathsf T}q)\).

For the four rational vectors \(x_c,y_c,x_t,y_t\) in the
certificate, the checker proves

\[
 \frac{|(x_c^{\mathsf T}C_qy_c)
          (x_t^{\mathsf T}R_qy_t)|}
 {(q^{\mathsf T}q)\|x_c\|\|y_c\|\|x_t\|\|y_t\|}
 >\frac{1503}{5000}.
 \tag{15}
\]

It checks the square of this inequality, so no numerical square
root is needed. Equation (14) implies that (15) is a lower bound
on \(\|\mathcal M(TQ\Gamma)\|_\infty\).

Finally, flattening preserves Hilbert--Schmidt norm. Using
\(\|T\|_\infty<1\), \(\|\Gamma\|_2=1\), and (13),

\[
 \begin{aligned}
 \|\mathcal M[T(P-Q)\Gamma]\|_\infty
 &\le\|T(P-Q)\Gamma\|_2\\
 &<\frac1{100000}.
 \end{aligned}
\]

Thus

\[
 4\|\mathcal M(TP\Gamma)\|_\infty
 >4\left(\frac{1503}{5000}-\frac1{100000}\right)
 =\frac{30059}{25000}>\frac65,
\]

proving (10).

## 4. Tensor amplification without spectral-resonance assumptions

**Lemma.** Suppose a compatible embedding in dimensions \(D,K\)
has top spectral projector \(P\) and

\[
 r=\sqrt K\,\|\mathcal M(TP\Gamma)\|_\infty>1.
\]

Then its \(m\)-fold tensor power is a compatible embedding in
dimensions \(D^m,K^m\), and has an allowed scalar multiplier for
which the normalized ratio is exactly \(r^m\).

**Proof.** Tensor products of each terminal orthonormal matrix
family remain Hilbert--Schmidt orthonormal. Reorganizing the
tensor factors locally identifies \(\Gamma^{\otimes m}\) with
a \(K^m\)-dimensional GHZ embedding. Its relevant operator is

\[
 T_m=\frac{K^m}{D^m}\rho_W^{\Gamma^{\otimes m}}
     =T^{\otimes m}.
\]

Since \(T\ge0\) and its largest eigenvalue is positive, a product
of \(m\) eigenvalues equals \(\lambda_{\max}(T)^m\) precisely
when every factor is a largest eigenvalue. Therefore the top
spectral projector of \(T_m\) is \(P^{\otimes m}\). This statement
does not require a nonresonance assumption about other products
of eigenvalues, and also holds when the base top eigenspace is
degenerate.

Take
\(h_m=\mathbf1_{\{\lambda_{\max}(T)^m\}}\). Crossed flattening
of a tensor product differs from the tensor product of its crossed
flattenings only by row and column permutations. Consequently

\[
 \begin{aligned}
 &\sqrt{K^m}\,
 \|\mathcal M[T_mh_m(T_m)\Gamma^{\otimes m}]\|_\infty\\
 &\hspace{3em}=
 \left(\sqrt K\,\|\mathcal M(TP\Gamma)\|_\infty\right)^m
 =r^m.
 \end{aligned}
\]

QED.

The certified base case has \(D=4,K=16,r>6/5\), so it gives
the physical dimensions stated at the start. In particular no
dimension-independent \(C\) can satisfy (1).

For finite \(p\), let \(a=1/2-1/p\). The base normalized
Schatten ratio satisfies

\[
 K^a\|\mathcal M(TP\Gamma)\|_p
 \ge\frac{r}{16^{1/p}}
 >\frac{6/5}{16^{1/p}}.
\]

This is greater than one whenever \(p\ge16\), because
\((6/5)^{16}>16\). Schatten norms also multiply under tensor
products, so the corresponding normalized bounded-multiplier
estimate fails for every such fixed \(p\).

## 5. The remaining analytic requirement

The first-power factorization in the source manuscript controls
\(\mathcal M(T\Gamma)\). It cannot be extended to arbitrary
bounded scalar functions by changing its universal constant.
Neither positivity of the multiplier nor the inequality
\(0\le Th(T)\le T\) repairs that route, since the functions in
this counterexample already have those properties.

This counterexample by itself does not supply a rational-filter
violation: its sharp top-eigenvalue indicators do not factor into
the regularizing rational form under tensor powers. The additional
Mellin and small-angle arguments in `RATIONAL_FILTER_NO_GO.md`
subsequently rule out the proposed uniform polynomial bound for
the rational function as well. A future route must therefore use
a different estimate or further physical restrictions.

## 6. Reproduction and verification status

Run from the repository root:

    python3 research/seven-site-reliable-closure/verify_scalar_multiplier_certificate.py \
      --output research/seven-site-reliable-closure/scalar-multiplier-certificate-check.json

The script requires only Python's standard library. It has no
network access and writes only when an explicit `--output` path
is provided. The saved verification passed in approximately
0.02 seconds after imports. The construction is specified fully
by the eight rational rotations and the exact certificate; the
earlier floating-point search is not a dependency.

This is a written theorem with an independently reproducible
exact-arithmetic certificate. It is not described as a new Lean
verification, nor as a reliable-capacity converse or achievability
result.
