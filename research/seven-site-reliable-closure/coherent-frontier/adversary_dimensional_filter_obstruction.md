# A quantitative dimensional obstruction to compatible resolvent estimates

14 December 2026. Continuation of checkpoint
`bce48e44ea37fe35deba1d9dc43d1be719c1f52a`.

Research directed by Willy Nilsson. Mathematical work and exact arithmetic
implementation by ChatGPT, with independent agent review.

## Result and scope

The earlier `../RATIONAL_FILTER_NO_GO.md` disproved a dimension-independent
compatible resolvent estimate. This continuation gives an exact Fourier
phase endpoint and proves a stronger quantitative statement:

> For \(2<p\le\infty\), put \(a=1/2-1/p\). A uniform estimate of the
> form \(\|\mathcal M[f_\varepsilon(T)\Gamma]\|_p
> \le C D^\delta\varepsilon^{-s}K^{-a}\), with finite fixed s, requires
> **\(\delta\ge a\)**. It already requires that exponent for full targets
> \(D=4^n,K=D^2\).

Thus a subpolynomial dimension prefactor cannot repair the old estimate.
Moreover, even restricting the estimate to a constant-factor window
\(\varepsilon\asymp D^{-\gamma}\), \(0<\gamma<1\), does not permit
an operator-norm or Schatten-norm estimate strong enough to produce the
desired physical overlap decay through this method. The precise window
theorem is in Section 5.

These are exclusions of specified **filter estimates**. They do not
disprove the unrestricted helper-overlap bound itself. They do not rule
out a bound at a single exact filter value lacking constant-factor
robustness, a different filter, a state-dependent estimate, or an argument
that uses the helper and target jointly. The unrestricted reliable rate
remains open in \([23/6,4]\).

No new claim of global priority or Lean formalization is made. The
construction and coefficient certificates below are exact; the limiting
and tensor-power arguments are written finite-dimensional proofs.

## 1. Setting and the already established analytic input

Each of the six ports \((A_r,A_s,B_s,B_q,C_p,C_r)\) has dimension D.
Let

\[
 |\Gamma\rangle=K^{-1/2}\sum_i|a_i\rangle|b_i\rangle|c_i\rangle,
 \qquad
 T=(K/D)\rho_{B_qC_p}^{\Gamma},
\]

where each recipient codeword family is orthonormal. The matrix
\(\mathcal M\) flattens \(L=A_rB_qC_r\) against
\(R=A_sB_sC_p\). Let

\[
 f_\varepsilon(t)=\frac{t}{t+\varepsilon}.
\]

The source manuscript and the earlier no-go note prove

\[
 0\le T\le I,\qquad
 \|\mathcal M(T^j\Gamma)\|_p\le K^{-a}
 \quad(j=1,2,\ldots).
 \tag{1}
\]

The \(p=\infty\) case is the matrix-family factorization followed by
operator-norm contraction. Interpolating with the Frobenius norm bound
one gives the other p values. Nothing below assumes the disproved
dimension-independent resolvent estimate.

### Theorem 1: a necessary dimension exponent

Fix \(2<p\le\infty\), \(a=1/2-1/p\), and finite \(s\ge0\).
Suppose constants C and δ satisfy

\[
 \|\mathcal M[f_\varepsilon(T)\Gamma]\|_p
 \le C D^\delta\varepsilon^{-s}K^{-a}
 \qquad(0<\varepsilon\le1)
 \tag{2}
\]

for every full-size encoding \(K=D^2\) on the dimension sequence
\(D=4^n\). Then

\[
                         \boxed{\delta\ge a.}
 \tag{3}
\]

The same conclusion holds if (2) is assumed only for all sufficiently
large n. In particular, replacing \(D^\delta\) by a prefactor
\(C(D)=D^{o(1)}\) is impossible.

The proof uses an explicit compatible family at D=4 and K=16. Its
effective generator reaches the Fourier endpoint exactly, rather than
merely producing a small nonflat perturbation.

## 2. Exact construction of the Fourier generator

Let \(F=F_4\) be the unitary Fourier matrix
\(F_{u,k}=i^{uk}/2\), and write \(H=\operatorname{Re}F\).
For r,s in \(\mathbb Z_4\), set \(w=r+s\pmod4\). We construct
controlled bases

\[
 \begin{aligned}
 a_{r,s}&=|r\rangle_{A_r}|s\rangle_{A_s},\\
 b_{r,s}(\theta)&=|s\rangle_{B_s}U_s(\theta)|w\rangle_{B_q},\\
 c_{r,s}(\theta)&=V_r(\theta)|w\rangle_{C_p}|r\rangle_{C_r}.
 \end{aligned}
 \tag{4}
\]

For any real θ, U and V are unitary, so all three codeword families
are complete and orthonormal. Define them by Cayley transforms

\[
 U_s(\theta)=(I+\theta A_s/2)(I-\theta A_s/2)^{-1},
 \qquad
 V_r(\theta)=(I+\theta B_r/2)(I-\theta B_r/2)^{-1}.
 \tag{5}
\]

The tangent matrices A and B are anti-Hermitian. Their diagonal entries
are zero. For each row of the following table, set

\[
 (A_s)_{v,w}=A\,i^{ms},\qquad
 (B_r)_{v,w}=B\,i^{mr},
\]

and set each reverse entry to minus its complex conjugate.

| v | w | m | A | B |
|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | \(1/2\) | \((1-i)/2\) |
| 3 | 0 | 1 | \(1/2\) | \((1+i)/2\) |
| 2 | 1 | 1 | \(1/2\) | \((1+i)/2\) |
| 3 | 2 | 1 | \(1/2\) | \((1-i)/2\) |
| 2 | 0 | 2 | \(1/2\) | \(1/2\) |
| 3 | 1 | 1 | \(1\) | \(0\) |

All entries are Gaussian rationals. The Cayley transforms are defined
for every real θ because an anti-Hermitian matrix has no nonzero real
eigenvalue. Their entries are Gaussian rational whenever θ is rational.
Their Taylor expansions are

\[
 U_s(\theta)=I+\theta A_s+\tfrac12\theta^2A_s^2+O(\theta^3),
\]

and similarly for V. Define

\[
 \kappa_{r,s}(\theta)=U_s(\theta)|w\rangle
                         \otimes V_r(\theta)|w\rangle,
 \qquad
 T_\theta=\frac14\sum_{r,s}|\kappa_{r,s}(\theta)\rangle
                                  \langle\kappa_{r,s}(\theta)|.
 \tag{6}
\]

This is exactly \((K/D)\rho_W\) for (4). Put
\(P=\sum_w|w,w\rangle\langle w,w|\). The expansion

\[
 T_\theta=P+\theta T_1+\theta^2T_2+O(\theta^3)
\]

satisfies

\[
 T_1=0,\qquad -PT_2P=G=\frac52I-H.
 \tag{7}
\]

Explicitly, on the four-dimensional P support,

\[
 G=\begin{pmatrix}
 2&-1/2&-1/2&-1/2\\
 -1/2&5/2&1/2&0\\
 -1/2&1/2&2&1/2\\
 -1/2&0&1/2&5/2
 \end{pmatrix}.
 \tag{8}
\]

### Why the coefficients have this form

Every tangent entry has nonzero Fourier frequency, so its average over
the control label vanishes. Thus the first-order P-to-complement block
vanishes, and in fact \(T_1=0\) globally. No second-order correction
\(PT_1(I-P)T_1P\) is present in this construction.

For a single pair (v,w) in the table, the off-diagonal entry of G is

\[
 G_{v,w}=-AB(i^{mw}+i^{mv}),
\]

and the added diagonal entry at each endpoint is \(|A|^2+|B|^2\).
Each adjacent pair contributes diagonal 3/4; pair (2,0) contributes
1/2; the U-only pair (3,1) contributes 1. These give diagonals
\((2,5/2,2,5/2)\) and the displayed off-diagonal entries.
The checker also derives all Taylor coefficients directly from (5),
independently of these short formulas.

## 3. Exact phase endpoint and its crossed spectrum

The real and imaginary parts of F obey the exact polynomial identities

\[
 H^3=H,\qquad \operatorname{Im}F=I-H^2.
\]

Consequently

\[
 e^{i\pi H/2}=I-H^2+iH=iF^*.
 \tag{9}
\]

At \(\beta=\pi/2\), (7) gives

\[
 e^{-i\beta G}=e^{-3\pi i/4}F^*.
 \tag{10}
\]

The overall phase is irrelevant to all norms below.

Apply this unitary to the P support of the limiting Latin state
\(\Gamma_0\). For a general unitary U on that support, its crossed
matrix has four circulant blocks

\[
 X^{(u)}_{r,s}=\frac14 U_{u,r+s\pmod4}.
\]

Their sixteen singular values are
\(\tfrac12|(UF)_{u,k}|\). At U equal to \(F^*\) up to phase,
exactly four singular values are nonzero and all equal 1/2. Therefore

\[
 \|X\|_p=4^{1/p}/2,
 \qquad
 16^a\|X\|_p=4^a.
 \tag{11}
\]

For p=∞, use \(4^{1/p}=1\). The exact checker certifies this spectrum
without an eigensolver: \(\operatorname{Tr}(XX^*)=1\) and
\((XX^*)^2=(XX^*)/4\).

### The compatible complex powers reach this endpoint

Fix any \(\sigma>0\), and put

\[
 z_\theta=\sigma+i\pi/(2\theta^2).
\]

The high spectral cluster of \(T_\theta\) has an isometric compression
\(I-\theta^2G+O(\theta^3)\). Its logarithm is
\(-\theta^2G+O(\theta^3)\), so raising it to \(z_\theta\) tends to
\(e^{-i\pi G/2}\). The complementary eigenvalues tend to zero and
their moduli after taking this complex power are their σ powers.
The corresponding component therefore vanishes. It follows that

\[
 \mathcal M(T_\theta^{z_\theta}\Gamma_\theta)
 \longrightarrow X
 \tag{12}
\]

in every Schatten norm, up to the irrelevant phase in (10). This is a
fixed-dimensional limit at D=4; no dimension limit is exchanged with it.
The spectral-cluster argument is the finite-dimensional graph-subspace
argument already written in `../RATIONAL_FILTER_NO_GO.md`. Here it is
simpler because \(T_1=0\).

## 4. Mellin continuation and tensorization prove Theorem 1

First δ cannot be negative: the full Latin encoding at ε=1 has
\(K^a\|\mathcal M(f_1(T)\Gamma)\|_p=1/2\) in every dimension.

Assume (2). The previous renormalized Mellin argument carries the
factor \(D^\delta\) through unchanged. More explicitly, tensoring
with the D=4 split encoding extends the estimate from \(0<E\le1\)
to \(0<E\le2\). The auxiliary encoding has \(T_0=I/4\), crossed
Schatten norm one, and dimensions \((D_0,K_0)=(4,16)\). Thus the
extension changes only the constant by a factor depending on
p,s,δ.

For fixed complex z with \(\operatorname{Re}z>s\), split the Mellin
integral at E=2 and subtract enough integer powers on the tail:

\[
 \begin{aligned}
 t^z=\frac{\sin\pi z}{\pi}\Bigg[&
 \int_0^2E^{z-1}f_E(t)\,dE\\
 &+\int_2^\infty E^{z-1}
 \left(f_E(t)-\sum_{j=1}^m(-1)^{j-1}t^jE^{-j}\right)dE\\
 &+\sum_{j=1}^m(-1)^{j-1}t^j\frac{2^{z-j}}{j-z}
 \Bigg],
 \end{aligned}
 \tag{13}
\]

where m is chosen with \(\operatorname{Re}z<m+1\). The first integral
uses (2). On the tail, the uniformly convergent integer-power expansion
and (1) apply. The integer powers in the finite sum also obey (1), and
their bound is absorbed into \(D^\delta\) because δ≥0. Therefore

\[
 \|\mathcal M(T^z\Gamma)\|_p
 \le C_zD^\delta K^{-a},
 \qquad\operatorname{Re}z>s,
 \tag{14}
\]

with a finite dimension-independent constant \(C_z\). Real integer z
can be handled directly by (1); only nonreal z is needed here.

Fix θ>0 and then fix \(z=z_\theta\), with σ>s. Apply (14) to N
tensor copies of this one compatible D=4 state. The dimensions are
\(D_N=4^N,K_N=16^N\); T and the crossed matrix tensor exactly up to
coordinate permutations. Consequently

\[
 \left(16^a
   \|\mathcal M(T_\theta^{z_\theta}\Gamma_\theta)\|_p\right)^N
 \le C_{z_\theta}\,4^{N\delta}.
\]

Taking N-th roots, then N→∞, gives

\[
 16^a\|\mathcal M(T_\theta^{z_\theta}\Gamma_\theta)\|_p
 \le4^\delta.
\]

Only now take θ→0. Equations (11)–(12) give \(4^a\le4^\delta\),
which proves (3). An arbitrarily large value of \(C_{z_\theta}\)
cannot change this conclusion because θ and z were fixed before N
was sent to infinity.

If the prefactor in (2) is \(C(D)=D^{o(1)}\), the Mellin bound has a
prefactor controlled by a constant multiple of
\(1+C(D)+C(4D)\), still subpolynomial. Its N-th root at \(D=4^N\)
tends to one. The same proof would give \(4^a\le1\), a contradiction.

### Corollary: clipped linear filter repair also needs this loss

Suppose the analogue

\[
 \|\mathcal M[\min(T/\tau,I)\Gamma]\|_p
 \le C D^\delta\tau^{-1}K^{-a}
 \quad(0<\tau\le1)
 \tag{15}
\]

held uniformly. For τ≥1 the filtered state equals \(T\Gamma/\tau\),
so (1) extends (15) to those τ, after harmless enlargement of C.
As before, δ<0 is already impossible by the Latin encoding at τ=1.
The scalar identity

\[
 \frac{t}{t+\varepsilon}
 =\int_0^\infty
 \min(t/\tau,1)\frac{2\varepsilon\tau}{(\tau+\varepsilon)^3}\,d\tau
\]

and the triangle inequality give (2) with s=1, because

\[
 \int_0^\infty
 \tau^{-1}\frac{2\varepsilon\tau}{(\tau+\varepsilon)^3}\,d\tau
 =\varepsilon^{-1}.
\]

Thus (15) also requires δ≥a. In particular, the monomial coefficient-one
clipped-filter proof cannot be extended to arbitrary quantum codewords
with a subpolynomial multiplicative loss.

## 5. Even a constant-factor filter window has a quantitative obstruction

### Theorem 2: a necessary exponent on a shrinking window

Fix \(0<\gamma<1\), \(2<p\le\infty\), and \(a=1/2-1/p\).
Suppose that, for all full-size encodings on sufficiently large
\(D=4^n\),

\[
 \|\mathcal M[f_\varepsilon(T)\Gamma]\|_p
 \le C D^\eta K^{-a}
 \quad\text{whenever}\quad
 D^{-\gamma}\le\varepsilon\le4D^{-\gamma},\quad\varepsilon\le1.
 \tag{16}
\]

Then

\[
                         \boxed{\eta\ge a(1+\gamma).}
 \tag{17}
\]

Here η denotes the **total dimension exponent within the window**;
for example, a bound \(D^\delta\varepsilon^{-s}\) restricted to this
window would have total exponent \(\eta=\delta+\gamma s\), up to a
constant. The theorem concerns the whole displayed interval, not one
exact ε value.

**Proof.** The Latin example implies η≥0. Suppose for contradiction
that \(\eta<a(1+\gamma)<2a\). Fix an arbitrary original dimension D
and parameter \(0<E\le1\). Two full-size auxiliary encodings convert
E into the window.

**Case 1: \(E\ge D^{-\gamma}\).** Tensor with m split D=4 encodings,
where

\[
 m=\left\lfloor
       \frac{\log_4(E D^\gamma)}{1-\gamma}
    \right\rfloor\ge0.
\]

The enlarged dimension is \(D'=4^mD\), and its filter parameter is
\(\varepsilon=E/4^m\). Then
\(1\le\varepsilon(D')^\gamma<4^{1-\gamma}\le4\), so (16) applies.
The crossed norm of every auxiliary split encoding is one, giving

\[
 \|\mathcal M[f_E(T)\Gamma]\|_p
 \le C D^\eta4^{m(\eta-2a)}K^{-a}
 \le C_1D^{\delta_0}E^{-s_0}K^{-a},
 \tag{18}
\]

where rounding changes only a constant, and

\[
 \delta_0=\frac{\eta-2a\gamma}{1-\gamma},
 \qquad
 s_0=\frac{2a-\eta}{1-\gamma}>0.
\]

**Case 2: \(E\le D^{-\gamma}\).** Tensor with m Latin D=4 encodings,
where

\[
 m=\left\lceil
        -\frac{\log_4E}{\gamma}-\log_4D
    \right\rceil\ge0.
\]

The auxiliary T is a projector and acts as identity on its GHZ state,
so the filter parameter remains E. Now
\(1\le E(D')^\gamma\le4^\gamma\le4\). Each auxiliary crossed
norm equals \(4^{-2a}\), which cancels its K normalization. Thus

\[
 \|\mathcal M[f_E(T)\Gamma]\|_p
 \le C D^\eta4^{m\eta}K^{-a}
 \le C_2 E^{-\eta/\gamma}K^{-a}.
 \tag{19}
\]

Combining (18)–(19), the all-E estimate (2) follows with finite
dimension-independent constants and

\[
 \delta=\max\{0,\delta_0\},
 \qquad s=\max\{s_0,\eta/\gamma\}.
\]

The assumed strict inequality \(\eta<a(1+\gamma)\) gives
\(\delta<a\), contradicting Theorem 1. This proves (17).
If (16) is only assumed for sufficiently large D, apply the padding
argument to sufficiently large original dimensions; Theorem 1 already
allows that qualification. □

## 6. Why these estimates cannot give the physical exponential gap

For a unit helper state with crossed rank χ, Schatten duality gives

\[
 |\langle\phi,f_\varepsilon(T)\Gamma\rangle|
 \le\chi^a\|\mathcal M[f_\varepsilon(T)\Gamma]\|_p.
\]

On the seven-site dimensions \(D=4^n\), \(\chi=D^{3/2}\), and
\(K=D^2\), the right side of the window estimate (16) becomes

\[
                         C D^{\eta-a/2}.
 \tag{20}
\]

For suppression it would require \(\eta<a/2\). The necessary condition
\(\eta\ge a(1+\gamma)\) is incompatible with that requirement.
Subexponential target deficits \(D^2/K=D^{o(1)}\) do not change this
algebraic comparison of fixed exponents. The no-go theorems themselves
assume that the proposed estimate includes full targets. An estimate
restricted to one specially selected subfull target sequence, while
excluding full targets, requires its own quantifier analysis and is not
automatically ruled out by this statement.

For the original all-parameter estimate (2), a filter choice
\(\varepsilon=D^{-\gamma}\) gives a retained contribution bounded by
\(C D^{\delta+\gamma s-a/2}\). Exponential suppression would require
\(\delta+\gamma s<a/2\), already impossible because δ≥a.
For p=∞, these thresholds are especially transparent: a=1/2, the
dimension-prefactor theorem requires δ≥1/2, whereas any useful
retained-term exponent must be below 1/4.

This does not show that the actual retained overlap is large. It shows
that a uniform bound of the proposed norm form cannot certify that it
is small. A proof may still exploit cancellations in the inner product,
the actual helper tensor, a single specially chosen parameter, or other
structure that the norm relaxation discards.

## 7. Exact verification and interpretation

Run from the repository root:

```bash
python research/seven-site-reliable-closure/coherent-frontier/adversary_fourier_generator_check.py
```

The script uses Python's standard library and exact pairs of
`fractions.Fraction` values. It verifies:

- Anti-Hermitian tangents and zero conditional means.
- Complete orthonormal B and C families at the nonzero rational Cayley
  parameter θ=1/10.
- The full Taylor coefficients \(T_0=P\), \(T_1=0\), and the exact
  high-cluster generator (8).
- The polynomial identities proving the Fourier phase endpoint.
- The exact crossed Gram polynomial and trace certifying its spectrum.

All checks pass. The JSON output is
`adversary_fourier_generator_check.json`. No numerical optimization,
floating-point eigendecomposition, or approximate exponential is used
in the certificate.

The phase endpoint is not itself a new admissible GHZ encoding. It is
obtained by applying a unitary across W to the limiting Latin state and
is used only inside the analytic contradiction. Its low crossed rank
does not provide a large-overlap helper counterexample: its squared
overlap with the original D=4 Latin state is only 1/8, below the sharp
monomial comparison bound. Its U,V,W marginals and its crossed L
marginal all have rank four; satisfying these rank constraints alone
does not make the overlap large. No physical implementation of the
complex powers, or helper realization of this endpoint, is asserted.

The useful new boundary is therefore precise: dimension-independent,
subpolynomially repaired, and sufficiently small polynomially repaired
uniform resolvent proofs are excluded, including the displayed shrinking
windows. The unrestricted overlap theorem and the unrestricted reliable
rate remain separate open questions.

## 8. An unproved positive endpoint to investigate next

**Conjectural sufficient condition, not a result of this note.** For an
arbitrary compatible Γ, consider

\[
 \|\mathcal M[Q_W T^{1/2}\Gamma]\|_\infty
 \stackrel{?}{\le}
 \sqrt{D/K}\,\|Q_W\|_\infty
 \quad\text{for every operator }Q_W.
 \tag{21}
\]

Taking \(Q_W=T^{1/2}(T+\varepsilon)^{-1}\), whose operator norm is
at most \(1/(2\sqrt\varepsilon)\), would imply

\[
 \|\mathcal M[f_\varepsilon(T)\Gamma]\|_\infty
 \le\frac12\sqrt{\frac{D}{K\varepsilon}}.
 \tag{22}
\]

Interpolating with the Frobenius norm bound one would then give

\[
 \|\mathcal M[f_\varepsilon(T)\Gamma]\|_p
 \le2^{-2a}D^a\varepsilon^{-a}K^{-a}.
 \tag{23}
\]

This would match the necessary dimension exponent δ=a and the necessary
window exponent \(\eta=a(1+\gamma)\). **Neither (21), (22), nor (23)
is proved here.** The necessity theorem must not be described as a sharp
two-sided estimate without proving an upper bound.

The full split encoding saturates (22) at \(\varepsilon=1/D\):
its crossed norm is \(1/(1+D\varepsilon)=1/2\), and the proposed
right side is also 1/2. This only tests one family. More generally, the
split example obeys the proposed bound by \(2\sqrt{x}\le1+x\).

The separate bounded probe `adversary_weighted_map_probe.py` alternates
between a W unitary and a product vector across L:R to search for
violations of (21). It uses D=2 and D=4, Latin B/C bases, and four A
choices per dimension: canonical, Bell, and two seeded Haar bases.
There are three starts per case. The largest normalized value found
is one, attained by canonical A. This is a finite numerical
nonviolation, not a proof or a global optimization certificate; other
quantum basis families were not covered. Results are saved in
`adversary_weighted_map_probe.json` and kept separate from the exact
Gaussian-rational certificate.
