# A compatible-vector bound for the dephasing obstruction

Working note for the seven-site reliable-capacity investigation.

## Scope

The arbitrary-input resolvent counterexample in
`RESOLVENT_OBSTRUCTION.md` has a natural finite realization for which
the proposed compatible-vector estimate nevertheless holds. In fact,
it holds uniformly for **every** bounded spectral multiplier and every
choice of the third orthonormal matrix family, with a universal constant
three. This proves a positive result for a restricted family. The
general uniform polynomial hypothesis in `COMPATIBLE_FILTER_TARGET.md`
is subsequently ruled out by `RATIONAL_FILTER_NO_GO.md`; the positive
subclass result here remains valid.

The restriction is that the dephasing bases are Fourier bases of
partitions whose distinct blocks from different partitions intersect
in at most one point. The tree-of-triangles realization satisfies this
restriction when incomplete boundary cosets are made singletons.

All Schatten norms below use the ordinary, unnormalized trace.

## 1. The structured dephasing class

Let \(\mathcal P_1,\ldots,\mathcal P_m\) be partitions of
\(\{1,\ldots,D\}\). Suppose that

\[
 |C\cap C'|\le1
 \quad\text{whenever }C\in\mathcal P_j,
 C'\in\mathcal P_k,
 j\ne k.
 \tag{1}
\]

On each block choose its discrete Fourier basis; singleton blocks
have the standard basis vector. Let \(u_i^{(j)}\), \(1\le i\le D\),
be the resulting orthonormal basis, and write

\[
 P_i^{(j)}=|u_i^{(j)}\rangle\langle u_i^{(j)}|,
 \qquad
 \mathcal E_j(Z)=\sum_iP_i^{(j)} ZP_i^{(j)}.
\]

Choose nonnegative integers \(N_j\) summing to \(D\), and set
\(w_j=N_j/D\). Assign each column label \(y\) a type \(j(y)\),
with exactly \(N_j\) labels of type \(j\). Define complete terminal
matrix families by

\[
 B_{i,y}=|u_i^{(j(y))}\rangle\langle y|,
 \qquad
 C_{i,y}=|y\rangle\langle u_i^{(j(y))}|.
 \tag{2}
\]

Both families are Hilbert--Schmidt orthonormal bases. Their associated
crossed-port map on the nontrivial matrix factor is

\[
 \Phi=\frac1D\sum_{i,y} P_i^{(j(y))}(\,\cdot\,)P_i^{(j(y))}
      =\sum_jw_j\mathcal E_j.
 \tag{3}
\]

In particular \(\Phi\) is positive and self-adjoint as an operator
on Hilbert--Schmidt space and has spectrum in \([0,1]\).

Take any Hilbert--Schmidt orthonormal basis
\(\{A_{i,y}\}_{i,y}\) of \(D\)-by-\(D\) matrices. Let
\(X_\Gamma\) be the crossed flattening of the corresponding
\(K=D^2\) dimensional GHZ state. Permuting row and column factors
puts it in the block form

\[
 X_\Gamma=\frac1D\bigoplus_y S_y,
 \qquad
 S_y=\sum_i A_{i,y}\otimes P_i^{(j(y))}.
 \tag{4}
\]

A spectral function of the crossed-port map acts on the projector
factor inside each block. This is the same compatible form as
Equation (19) of `RESOLVENT_OBSTRUCTION.md`.

## 2. Uniform compatible multiplier theorem

**Proposition.** Under the preceding assumptions, let \(h\) be any
complex-valued function on \([0,1]\), with \(|h(t)|\le1\). Only its
values on the finite spectra enter the functional calculus. Then

\[
 \left\|\frac1D\bigoplus_y
 \sum_i A_{i,y}\otimes h(\Phi)(P_i^{(j(y))})\right\|_\infty
 \le\frac3D.
 \tag{5}
\]

The same operator has Hilbert--Schmidt norm at most one. Consequently,
for every \(2\le p\le\infty\),

\[
 \|h(\Phi)X_\Gamma\|_p
 \le 3^{1-2/p}K^{-(1/2-1/p)}.
 \tag{6}
\]

In (6), the expression on the left means the intertwining action on
the compatible flattening, as in (5); it is not left multiplication
by a \(D\)-by-\(D\) matrix.

**Proof.** Write \(\mathcal D\) for pinching onto the standard
diagonal algebra. Fourier flatness gives

\[
 \mathcal D\mathcal E_j=\mathcal E_j\mathcal D,
\]

and the restriction of \(\mathcal E_j\) to that algebra is the
classical block-averaging orthogonal projection \(E_j\). Thus the
restriction of \(\Phi\) is
\(T=\sum_jw_jE_j\), a positive self-adjoint contraction on
\(\ell_2^D\).

For each fixed \(j,i\), put

\[
 d_i^{(j)}=\mathcal D(P_i^{(j)}),\qquad
 R_i^{(j)}=P_i^{(j)}-d_i^{(j)}.
\]

The matrix \(d_i^{(j)}\) is constant on the supporting block of
\(u_i^{(j)}\), so \(\mathcal E_j(R_i^{(j)})=R_i^{(j)}\).
If \(k\ne j\), (1) shows that the support of any vector from the
\(k\)-th basis intersects that block in at most one coordinate.
Since \(R_i^{(j)}\) has zero diagonal,
\(\mathcal E_k(R_i^{(j)})=0\). Therefore

\[
 \Phi(R_i^{(j)})=w_jR_i^{(j)},
\]

and spectral calculus gives the exact decomposition

\[
 h(\Phi)(P_i^{(j)})
   =\operatorname{diag}\!\left(h(T)
        \operatorname{diag}P_i^{(j)}\right)
     +h(w_j)R_i^{(j)}.
 \tag{7}
\]

Here \(\operatorname{diag}P\) denotes its vector of diagonal
entries in the inner occurrence and the diagonal matrix in the
outer occurrence. A zero \(R_i^{(j)}\) causes no difficulty, including
at singleton blocks or zero weights.

Fix a block label \(y\) of type \(j\). For a diagonal coordinate
\(x\), the coefficients of the first term in (7) are the \(x\)-th
row of \(h(T)E_j\), up to a permutation of the columns labelling
the Fourier frequencies. Since \(h(T)\) and \(E_j\) are contractions
on \(\ell_2\), this row has squared norm at most one. The
Hilbert--Schmidt orthonormality of the \(A_{i,y}\) now gives

\[
 \left\|\sum_i
   [h(T)\operatorname{diag}P_i^{(j)}]_x A_{i,y}\right\|_\infty
 \le
 \left\|\sum_i
   [h(T)\operatorname{diag}P_i^{(j)}]_x A_{i,y}\right\|_2
 \le1.
 \tag{8}
\]

Taking the direct sum over \(x\), the entire diagonal part of the
filtered \(S_y\) has operator norm at most one.

On the other hand, the mutually orthogonal \(P_i^{(j)}\) resolve
the identity, so

\[
 \|S_y\|_\infty=\max_i\|A_{i,y}\|_\infty\le1.
\]

Pinching is operator-norm contractive, whence
\(\|({\rm id}\otimes\mathcal D)S_y\|_\infty\le1\).
Consequently

\[
 \left\|\sum_i A_{i,y}\otimes R_i^{(j)}\right\|_\infty
 \le2.
 \tag{9}
\]

Combining (7)--(9), and using \(|h(w_j)|\le1\), bounds each
filtered block by three. Equation (4) proves (5).

The original compatible vector is normalized, and \(h(\Phi)\)
is a contraction on Hilbert--Schmidt space. Hence its filtered
flattening has Hilbert--Schmidt norm at most one. For a single
matrix \(Y\), the inequality
\(\|Y\|_p\le\|Y\|_\infty^{1-2/p}\|Y\|_2^{2/p}\)
then proves (6). QED.

In particular the rational function
\(h_\varepsilon(t)=t/(t+\varepsilon)\) satisfies (6) with no
dependence on \(\varepsilon>0\). There is no conflict with the
necessary exponent test in `COMPATIBLE_FILTER_TARGET.md`: its
rank-one crossed flattening is not in this dephasing subclass.

## 3. Application to the generic resolvent counterexample

There is a finite closure of the tree-of-triangles construction that
meets (1). Take the word ball of radius \(R+1\) in
\(\mathbb Z_3*\mathbb Z_3*\mathbb Z_3\), retaining every complete
generator triple in the ball. For each of the three partitions,
declare its unassigned boundary vertices to be singleton blocks.
Pad with isolated singleton vertices to
\(D=4^{R+2}\). Distinct generator triples intersect in at most one
vertex, and singletons preserve that property.

The radial counterexample is zero on the last shell and on all
padding. Replacing the earlier all-triple boundary completion by
singletons therefore leaves its residual unchanged: only complete
triples containing a nonzero entry can contribute. The exact
\(103/6561\) fourth-moment formula and the root-corrected polynomial
resolvent growth continue to hold. The rounded weights

\[
 w_1=\frac{D+2}{3D},\qquad
 w_2=w_3=\frac{D-1}{3D}
\]

are realized by the same integer column multiplicities as before.

Thus the following two statements hold for the **same** admissible
finite matrix families:

1. At a fixed positive \(\varepsilon\), the arbitrary-input norm
   \(\|(\Phi+\varepsilon I)^{-1}\|_{S_p\to S_p}\) grows as a
   positive power of \(D\), for suitable fixed \(p>2\).
2. Every compatible GHZ vector formed using those families and any
   third orthonormal basis satisfies (6), including for the rational
   multiplier \(t/(t+\varepsilon)\).

This explicitly separates the arbitrary-input obstruction from the
physical compatible-vector question. It supplies neither a proof nor
a counterexample for general terminal families outside this subclass.

## 4. Focused diagnostic

`compatible_dephasing_check.py` checks the exact decomposition (7)
against the finite superoperator, the orthonormality and intertwining
identities, and the compatible block norm bound for independently
sampled third terminal matrices. It also recomputes the original and
root-corrected radial residuals after changing the boundary closure
to singletons. The output is a finite consistency check of the
written proof, not an unrestricted reliable-capacity certificate.

The saved run in `compatible-dephasing-check.json` passed all checks.
It used NumPy 2.3.5, seed 2026121404, and approximately 0.69 seconds
after imports. At \(D=16,K=256\), the largest discrepancy between
the direct spectral superoperator and (7) was
\(7.37\times10^{-15}\). The new boundary closure retained the exact
radial fourth moment through \(D=4096\). The script prints JSON and
writes only when an explicit `--output` path is supplied.
