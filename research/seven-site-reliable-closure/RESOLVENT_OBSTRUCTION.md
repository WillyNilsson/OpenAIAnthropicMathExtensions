# A resolvent obstruction within the admissible dephasing family

Working note for the seven-site reliable-capacity investigation.

## Result and its exact limitation

For every fixed \(2<p<\infty\), the crossed-port class contains maps
\(\Phi_D\), with the required dimensions \(D=2^{2b}\), complete
orthonormal terminal matrix families of size \(K=D^2\), and a fixed
\(\varepsilon>0\), for which

\[
\|(\Phi_D+\varepsilon I)^{-1}\|_{S_p\to S_p}\longrightarrow\infty.
\tag{1}
\]

In fact, for every \(0<\alpha<1/2-1/p\), the construction can give

\[
\|(\Phi_D+\varepsilon I)^{-1}\|_{S_p\to S_p}
\ge c_{p,\alpha}D^\alpha
\tag{2}
\]

at a fixed positive \(\varepsilon=\varepsilon_{p,\alpha}\).
Thus neither a dimension-independent bound nor a uniform subpolynomial
dependence on \(D\) holds for the full inverse on arbitrary inputs.

**This does not refute the weaker state-specific estimate**

\[
\|(\Phi_D+\varepsilon I)^{-1}
       \Phi_D\,\mathcal M(\Gamma)\|_p
\le C_{p,\varepsilon}K^{-(1/2-1/p)}.
\tag{3}
\]

The bad vectors below are diagonal matrices. They have not been
identified with the specific compatible input
\(\Phi_D\mathcal M(\Gamma)\), where the third terminal matrix family
must remain Hilbert--Schmidt orthonormal. The later theorem in
`RATIONAL_FILTER_NO_GO.md` separately rules out a bound (3) with
uniform polynomial dependence \(C_{p,\varepsilon}\le C\varepsilon^{-s}\).
It does not by itself settle every possible dependence on
\(\varepsilon\) at fixed \(\varepsilon>0\). The unrestricted reliable
capacity remains unresolved.

## 1. Three averaging projections on a tree of triangles

Use the reduced-word graph of

\[
\mathbb Z_3*\mathbb Z_3*\mathbb Z_3.
\]

The distance of a word is its number of nonidentity factors, with
successive factors taken from different copies of \(\mathbb Z_3\).
The root is the empty word. There are

\[
N_r=6\cdot4^{r-1}=\frac32\,4^r\qquad(r\ge1)
\]

vertices at distance \(r\). Each generator subgroup partitions the
vertices into triples. Let \(E_1,E_2,E_3\) average a function on these
triples and set \(T=(E_1+E_2+E_3)/3\).

Every \(E_j\) is a positive, self-adjoint orthogonal projection on
\(\ell_2\), and a contraction on every \(\ell_p\). Thus \(T\) is a
symmetric positive-semidefinite stochastic operator on \(\ell_2\).

For a radial function \(f_r\), its action is

\[
(Tf)_0=\frac{f_0+2f_1}{3},
\qquad
(Tf)_r=\frac{f_{r-1}+4f_r+4f_{r+1}}9\quad(r\ge1).
\tag{4}
\]

The coefficient four at the same level consists of the three
self-contributions plus the one sibling in the current generator
triple. The four forward neighbors belong to the other two subgroups.

## 2. A first cutoff with an exact fourth-moment calculation

For \(p>2\), set \(z=-4^{-1/p}\) and

\[
\lambda_p=\frac{4-4^{1/p}-4^{1-1/p}}9<0,
\qquad \varepsilon_p=-\lambda_p.
\tag{5}
\]

The strict inequality follows from the strict arithmetic-geometric
mean inequality away from \(p=2\). Put \(f_r=z^r\) for \(0\le r\le R\)
and zero otherwise. Then

\[
\|f\|_p^p=1+\frac32 R.
\tag{6}
\]

The residual \((T-\lambda_p)f\) vanishes except at the root and the
last two shells:

\[
\begin{array}{c|c}
\text{shell}&((T-\lambda_p)f)_r\\ \hline
0&(-1+2z-z^{-1})/9\\
R&-4z^{R+1}/9\\
R+1&z^R/9.
\end{array}
\tag{7}
\]

Its \(p\)-norm is bounded independently of \(R\). For \(p=4\), the
root residual is exactly \(-1/9\), and

\[
\|(T+\varepsilon_4)f\|_4^4
=\frac1{6561}+\frac{96}{6561}+\frac6{6561}
=\frac{103}{6561},
\quad
\varepsilon_4=\frac{3\sqrt2-4}{9}.
\tag{8}
\]

Consequently the inverse norm is at least

\[
9\left(\frac{1+\tfrac32R}{103}\right)^{1/4}.
\tag{9}
\]

This already disproves a dimension-independent bound, after the finite
realization below.

## 3. Correcting the root gives polynomial growth with dimension

Fix \(2<q<p\). Write

\[
b=4^{-1/q},\qquad a=\frac1{4b},\qquad
A=\frac{4b+1}{3(2b+1)}.
\]

Here \(0<a<1/2<b<4^{-1/p}<1\) and \(1/2<A<5/9\).
Set

\[
h_r=A(-b)^r+(1-A)(-a)^r,
\qquad
\lambda_q=\frac{4-4^{1/q}-4^{1-1/q}}9<0.
\tag{10}
\]

Both geometric terms solve the interior eigen-equation in (4), since
their positive bases are the two roots of

\[
4t^2-(4-9\lambda_q)t+1=0.
\]

The chosen coefficient also gives \(h_0=1\) and
\(h_1=(3\lambda_q-1)/2\), so the root equation holds exactly:
\(Th=\lambda_qh\).

Unlike the first cutoff, \(h\) lies in \(\ell_p\), because \(4b^p<1\).
It does not lie in \(\ell_2\). This explains why its negative eigenvalue
does not contradict Hilbert-space positivity.

Truncate at radius \(R\), calling the result \(h^{(R)}\). Its norm
is at least one and stays bounded. The residual is supported only on
shells \(R\) and \(R+1\), with values \(-4h_{R+1}/9\) and \(h_R/9\).
Since \(|h_r|\le b^r\),

\[
\|(T-\lambda_q)h^{(R)}\|_p
\le C_{p,q}\,4^{R(1/p-1/q)}.
\tag{11}
\]

The right side tends to zero. A finite dimension proportional to
\(4^R\) therefore gives an inverse lower bound proportional to
\(D^{1/q-1/p}\). Letting \(q\downarrow2\) gives every exponent
\(\alpha<1/2-1/p\) in (2), each at a fixed positive
\(\varepsilon=-\lambda_q\).

For example, \(p=4,q=3\) gives exponent \(1/12\) and
\(\varepsilon\approx0.01191590575\).

## 4. A fully finite construction

Take the word ball of radius \(R+1\), of size

\[
N=2\cdot4^{R+1}-1.
\]

For each of the three subgroup partitions retain every complete
generator triple in the ball. Any unassigned vertex is on the outer
shell, where both cutoff functions vanish.

One convenient closure adds two dummy vertices. For each partition,
the number of remaining vertices is then a multiple of three.
Group them arbitrarily into triples. All the inner triples remain
unchanged. Every newly created triple contains only zero-valued
vertices, so it leaves the residual formulas unchanged. The resulting
core has \(N+2=2\cdot4^{R+1}+1\) vertices.

Pad this core with singleton dummy blocks to dimension

\[
D=4^{R+2}.
\tag{12}
\]

Every \(E_j\) is now a finite averaging projection on a partition of
\(\{1,\ldots,D\}\) into triples and singletons. The finite \(T\) has
only nonnegative eigenvalues, but its \(\ell_p\) inverse has the lower
bounds obtained from the cutoff vectors.

To match the complete orthonormal-family realization, replace the
three equal weights by

\[
w_1=\frac{D+2}{3D},\qquad
w_2=w_3=\frac{D-1}{3D}.
\tag{13}
\]

They are nonnegative integer multiples of \(1/D\), and

\[
\|T_w-T\|_{\ell_p\to\ell_p}
\le\sum_j|w_j-1/3|=\frac4{3D}.
\tag{14}
\]

For the first cutoff this perturbs the residual by
\(O(R^{1/p}/D)\). For the root-corrected cutoff it perturbs it by
\(O(1/D)\), which is smaller than the \(D^{-(1/q-1/p)}\) term in (11).
Thus both inverse lower bounds remain valid at the same fixed
\(\varepsilon\), in the exact power-of-four dimensions.

## 5. Realization by actual terminal matrix bases

For each classical partition, take its block Fourier basis: the
three Fourier vectors on every triple and the standard vector on
every singleton. Let \(u_i^{(j)}\), \(1\le i\le D\), denote the
resulting orthonormal basis for partition \(j\). Dephasing in this
basis,

\[
\mathcal E_j(Z)=\sum_{i=1}^D
|u_i^{(j)}\rangle\langle u_i^{(j)}|Z
|u_i^{(j)}\rangle\langle u_i^{(j)}|,
\]

preserves diagonal matrices and restricts there to \(E_j\).

Assign \(N_1=(D+2)/3\), \(N_2=N_3=(D-1)/3\) of the standard column
labels \(y\in\{1,\ldots,D\}\) to the three basis types. If \(j(y)\)
is the type of column \(y\), define, for every \(i,y\),

\[
B_{i,y}=|u_i^{(j(y))}\rangle\langle y|,
\qquad
C_{i,y}=|y\rangle\langle u_i^{(j(y))}|.
\tag{15}
\]

Both families are Hilbert--Schmidt orthonormal bases of the
\(D\times D\) matrices: different column labels are orthogonal,
and for a fixed label orthogonality is the orthogonality of its basis.
Furthermore

\[
P_{i,y}=B_{i,y}B_{i,y}^*
=C_{i,y}^*C_{i,y}=Q_{i,y}
=|u_i^{(j(y))}\rangle\langle u_i^{(j(y))}|.
\]

Each coefficient has trace one, and their sums are \(DI\). The actual
crossed-port map is therefore

\[
\Phi_D(Z)=\frac1D\sum_{i,y}P_{i,y}ZQ_{i,y}
=\sum_{j=1}^3w_j\mathcal E_j(Z).
\tag{16}
\]

The diagonal algebra is invariant. Its Schatten \(p\)-norm agrees
with the classical \(\ell_p\)-norm, so the classical inverse lower
bounds are also Schatten inverse lower bounds. Equations (12),
(15), and (16) verify all of the dimension, frame, trace, and
orthonormal-family requirements.

## 6. A positive subclass: one coefficient family commutes

The failure above requires both coefficient families to be
noncommutative. Suppose instead that the \(P_j\) commute. Choose
rank-one common spectral projections \(F_x\) and write

\[
\Phi(Z)=\sum_x F_x Z M_x,\qquad
M_x=\frac1D\sum_j p_j(x)Q_j.
\]

The trace-one and frame bounds give \(M_x\ge0\) and
\(\sum_xM_x\le I\). With \(f_\varepsilon(t)=t/(\varepsilon+t)\),

\[
(\varepsilon+\Phi)^{-1}
=\varepsilon^{-1}(I-\mathcal R),\qquad
\mathcal R(Z)=\sum_xF_xZf_\varepsilon(M_x).
\]

Since \(f_\varepsilon(t)^2\le t/(4\varepsilon)\),

\[
\sum_xf_\varepsilon(M_x)^2\le\frac{I}{4\varepsilon}.
\]

The block-row/block-column Cauchy--Schwarz inequality gives

\[
\|\mathcal R\|_{\rm cb}\le\frac1{2\sqrt\varepsilon},
\quad
\|(\varepsilon+\Phi)^{-1}\|_{S_\infty\to S_\infty}
\le\varepsilon^{-1}+\frac12\varepsilon^{-3/2}.
\tag{17}
\]

The same estimate holds after arbitrary amplification. Hilbert--Schmidt
self-adjointness, duality and interpolation extend it to all Schatten
classes. Interpolating with the exact \(S_2\) bound \(1/\varepsilon\)
gives, for \(p\ge2\) and \(0<\varepsilon\le1\),

\[
\|(\varepsilon+\Phi)^{-1}\|_{S_p\to S_p}
\le(3/2)^{1-2/p}\varepsilon^{-(3/2-1/p)}.
\tag{18}
\]

The analogous statement holds if the \(Q_j\) commute.

## 7. Why standard semigroup arguments need an additional hypothesis

Even an admissible \(2\times2\) map can fail to make
\(\exp(-t\Phi)\) a Schatten contraction. Take
\(\Phi(Z)=PZP/2\), \(P=|0\rangle\langle0|\), and
\[
X=\begin{pmatrix}2/5&6/5\\6/5&-7/5\end{pmatrix}.
\]
The eigenvalues of \(X\) are \(1,-2\), so \(\|X\|_4^4=17\).
At \(t=2\log2\), the exponential halves only the \(00\) entry.
The output fourth power is \(11186/625>17\).

Hilbert--Schmidt positivity is therefore insufficient for the
contraction-semigroup premise. Symmetric Markov results for the
generator \(I-\Phi\) cannot simply be applied to \(\Phi\).

Related primary operator-theory warnings are:

- B. Magajna, *Sums of products of positive operators and spectra of
  Lüders operators*, Proceedings of the AMS 141 (2013), 1349--1360.
  https://arxiv.org/abs/1108.4105
- V. S. Shulman and L. Turowska, *On the spectrum of multiplication
  operators* (2018), especially Problem 4.1, Corollary 4.3 and
  Propositions 5.1--5.2.
  https://arxiv.org/abs/1805.08553

Their infinite-dimensional spectral counterexamples do not by
themselves establish (1) in the normalized complete-family class.
The finite construction above supplies that additional verification.
No claim of priority for the underlying tree-of-cliques spectral
mechanism is made.

## 8. What remains possible for compatible GHZ vectors

For the family (15), the compatible GHZ flattening has additional
structure. Up to harmless row and column permutations,

\[
\mathcal M(\Gamma)
=\frac1D\bigoplus_y\left(
\sum_i A_{i,y}\otimes
|u_i^{(j(y))}\rangle\langle u_i^{(j(y))}|
\right),
\tag{19}
\]

where all \(A_{i,y}\) form one Hilbert--Schmidt orthonormal basis.
Applying a function of \(\Phi\) acts on the projector factor inside
each block. An arbitrary bad diagonal vector from Sections 2--3
does not automatically have representation (19) with this
orthonormality constraint and the required normalization.

Accordingly the weaker rational compatible-vector estimate (3)
requires a separate argument. Arbitrary-input inverse norm failure
cannot be substituted for a counterexample to (3). A later separate
argument in `RATIONAL_FILTER_NO_GO.md` rules out its uniform
polynomial-in-\(\varepsilon^{-1}\) version.

A positive result now makes this distinction explicit. In
`COMPATIBLE_DEPHASING_BOUND.md`, incomplete boundary cosets are
closed as singletons instead of grouping the boundary into further
triples. The radial residuals and polynomial inverse growth are
unchanged. For that realization, every compatible third orthonormal
family satisfies

\[
 \|h(\Phi)\mathcal M(\Gamma)\|_p
 \le 3^{1-2/p}K^{-(1/2-1/p)}
\]

for every bounded spectral multiplier \(|h|\le1\). Thus the same
maps can have a divergent arbitrary-input inverse and a uniformly
controlled compatible rational filter. The result covers this
Fourier-dephasing subclass, not general terminal families.

## 9. Diagnostics

Run:

    python3 research/seven-site-reliable-closure/resolvent_counterexample.py \
      --output research/seven-site-reliable-closure/resolvent-counterexample.json

The script checks seven cutoff radii through \(R=7\), hence
\(D=262144\), on the invariant diagonal algebra. It verifies the
exact \(103/6561\) residual formula numerically, the root-corrected
recurrence and norm scaling, and the rounded-weight perturbation
bound. A separate \(D=4,K=16\) test constructs both complete terminal
matrix families and checks their Gram matrices, the dephasing
identity, and the diagonal restriction directly.

All tests passed. The largest Gram discrepancy was
\(1.43\times10^{-15}\), and the dephasing identity discrepancy was
\(1.49\times10^{-16}\). The saved run used NumPy 2.3.5, seed
2026121403, and approximately 0.20 seconds after imports.
The script prints JSON and writes only to an explicitly supplied
output path.

The finite tests illustrate and check the written construction.
They do not replace the analytic asymptotic proof or certify a
reliable-capacity gap.
