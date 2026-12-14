# What the compatible resolvent hypothesis would force

14 December 2026. Independent analytic derivation by the constructive agent.

**Status.** The implication below is proved, conditional only on the stated hypothesis (H) and on the source's established integer-power bounds. The separately proved compatible family in `RATIONAL_FILTER_NO_GO.md` violates its necessary condition and therefore refutes (H) for every p>2 and every finite polynomial exponent. This companion keeps the analytic implication separate so its dependencies and quantifiers can be checked directly. The reliable-capacity interval remains [23/6,4].

## 1. Setup

Let Gamma be a normalized locally isometrically encoded GHZ_K on three pairs of D-dimensional ports, let X=M(Gamma) be its crossed flattening, and put

\[
 T=(K/D)\rho_W^\Gamma,\qquad 0\le T\le I.
\]

For p in (2,infinity], put a=1/2-1/p. The source proof in `../../notes/advantage.tex`, subsection “An unrestricted finite-block converse”, gives

\[
 \|M(T^j\Gamma)\|_\infty\le K^{-1/2},\qquad
 \|M(T^j\Gamma)\|_2\le1\quad(j=1,2,\ldots).
\]

Schatten interpolation therefore gives

\[
 \|M(T^j\Gamma)\|_p\le K^{-a}\quad(j\ge1). \tag{1}
\]

Suppose there exist dimension-independent C>0 and finite s>=0 such that, uniformly over all these compatible embeddings,

\[
 \|M(f_\varepsilon(T)\Gamma)\|_p
 \le C\varepsilon^{-s}K^{-a},\qquad
 f_\varepsilon(t)=\frac{t}{t+\varepsilon},\quad0<\varepsilon\le1. \tag{H}
\]

The physical dimension restriction D=4^n is allowed throughout: all auxiliary embeddings and tensor powers below preserve it.

## 2. Extending the parameter interval without an inverse-map estimate

Use an auxiliary encoded GHZ of dimension K_0=D_0^2 with D_0=4, encoded so that it factors as GHZ_4 on the left crossed triple times GHZ_4 on the right crossed triple. Its crossed flattening has rank one and every Schatten norm equal to one. Its W marginal is I/16, hence T_0=I/4.

For the tensor-product embedding,

\[
 D'=4D,\qquad K'=16K,\qquad T'=T\otimes(I/4).
\]

Consequently

\[
 f_\varepsilon(T')\,(\Gamma\otimes\Gamma_0)
 =f_{4\varepsilon}(T)\Gamma\otimes\Gamma_0.
\]

Applying (H) at epsilon=E/4 gives, for 0<E<=4,

\[
 \|M(f_E(T)\Gamma)\|_p
 \le C4^{s-2a}E^{-s}K^{-a}. \tag{2}
\]

Combining (2) with the original hypothesis, on 0<E<=2 one may use C_* E^{-s}K^{-a}, where

\[
 C_*=C\max\{1,4^{s-2a}\}.
\]

No bound on the inverse as an operator on arbitrary matrices is used.

## 3. Renormalized Mellin formula

Let z be complex, sigma=Re z>0, and let m>=0 be an integer with sigma<m+1. If z is not one of the positive integers 1,...,m, then for every t>=0,

\[
\begin{aligned}
 t^z=\frac{\sin\pi z}{\pi}\Bigg[&
 \int_0^2 E^{z-1}f_E(t)\,dE\\
 &+\int_2^\infty E^{z-1}
 \left(f_E(t)-\sum_{j=1}^m(-1)^{j-1}t^jE^{-j}\right)dE\\
 &+\sum_{j=1}^m(-1)^{j-1}t^j\frac{2^{z-j}}{j-z}
 \Bigg]. \tag{3}
\end{aligned}
\]

For t=0 define 0^z=0. To prove (3), first use the ordinary beta-integral identity

\[
 t^z=\frac{\sin\pi z}{\pi}\int_0^\infty E^{z-1}\frac{t}{t+E}\,dE
 \qquad(0<\operatorname{Re}z<1).
\]

Split at 2, subtract the displayed m terms only on [2,infinity), and add back their integrals, which are 2^{z-j}/(j-z). The exact remainder is

\[
 f_E(t)-\sum_{j=1}^m(-1)^{j-1}t^jE^{-j}
 =\frac{(-1)^m t^{m+1}}{E^m(t+E)}. \tag{4}
\]

Both integrals in (3) then extend analytically to 0<Re z<m+1; the finite polynomial poles cancel the sine factor at integers. Analytic continuation proves the identity. At positive real integers one may instead use (1) directly.

## 4. A dimension-free bound for each complex power

Assume sigma>s. Formula (3), applied to the finite spectrum of T, produces a finite constant C_z independent of D,K and the embedding such that

\[
 \|M(T^z\Gamma)\|_p\le C_zK^{-a}. \tag{5}
\]

Indeed, the first integral is bounded by

\[
 C_*K^{-a}\int_0^2 E^{\sigma-s-1}\,dE
 =C_*K^{-a}\frac{2^{\sigma-s}}{\sigma-s}.
\]

For E>=2, the Neumann expansion of the remainder and (1) give

\[
 \left\|M\!\left[\left(f_E(T)-\sum_{j=1}^m
 (-1)^{j-1}T^jE^{-j}\right)\Gamma\right]\right\|_p
 \le K^{-a}\sum_{j=m+1}^\infty E^{-j}
 \le2K^{-a}E^{-m-1}.
\]

The second integral is therefore bounded by

\[
 2K^{-a}\frac{2^{\sigma-m-1}}{m+1-\sigma}.
\]

The finite sum is bounded by K^{-a} times sum_{j=1}^m 2^{sigma-j}/|j-z|. For example, an explicit admissible constant in (5) is

\[
 C_z=\frac{|\sin\pi z|}{\pi}\left[
 C_*\frac{2^{\sigma-s}}{\sigma-s}
 +\frac{2\,2^{\sigma-m-1}}{m+1-\sigma}
 +\sum_{j=1}^m\frac{2^{\sigma-j}}{|j-z|}\right]. \tag{6}
\]

It may grow rapidly with Im z. Its finiteness for each fixed z, and its independence of dimension, are the only properties required below.

## 5. Tensorization removes every constant

The product of two compatible GHZ embeddings is again compatible, with D'=D_1D_2, K'=K_1K_2 and T'=T_1 tensor T_2. Its crossed flattening is the tensor product of the original crossed flattenings up to row and column permutations. For Re z>0, functional calculus gives

\[
 (T_1\otimes T_2)^z=T_1^z\otimes T_2^z,
\]

including zero eigenvalues under the stated convention. Schatten norms multiply under tensor products.

Apply (5) to m copies of a fixed compatible example. Then

\[
 \left(K^a\|M(T^z\Gamma)\|_p\right)^m\le C_z.
\]

Taking m-th roots and letting m grow proves the exact necessary condition

\[
 \boxed{\quad K^a\|M(T^z\Gamma)\|_p\le1
 \quad\text{for every compatible example and every }\operatorname{Re}z>s.\quad} \tag{7}
\]

The constants C_z are not assumed uniform in z, and no exchange of z with the tensor-power limit is involved. Fix z first, then tensorize. For a real positive integer z, (7) already follows from (1).

## 6. The top-projector consequence

Let lambda>0 be the largest eigenvalue of T, and let P_max be its complete spectral projector. For any fixed real sigma>s,

\[
 \frac1{2R}\int_{-R}^{R}\lambda^{-it}T^{\sigma+it}\,dt
 \longrightarrow T^\sigma P_{\max}
 \qquad(R\to\infty). \tag{8}
\]

This follows eigenvalue by eigenvalue: the average of exp(it log(mu/lambda)) tends to zero unless mu=lambda. There is no nonresonance assumption. Zero eigenvalues contribute zero because sigma>0.

By (7), the flattened integrand applied to Gamma has Schatten p norm at most K^{-a}; the scalar lambda^{-it} has modulus one. The triangle inequality and the finite-dimensional limit therefore give

\[
 K^a\|M(T^\sigma P_{\max}\Gamma)\|_p\le1. \tag{9}
\]

If r_p=K^a||M(T P_max Gamma)||_p, this is

\[
 \boxed{\lambda^{\sigma-1}r_p\le1\qquad(\sigma>s).} \tag{10}
\]

In particular, a compatible family with lambda(theta)->1 and liminf r_p(theta)>1 would refute (H) at that p for every finite s. Establishing those family limits is separate from the Mellin argument.

For p close to two, a top-projector witness in operator norm alone need not suffice: the same projector may have scaled Schatten p norm below one. A limiting unitary phase orbit with Hilbert-Schmidt norm one, rank at most K, and nonflat singular values would instead have K^a Schatten p norm strictly above one for every p>2. Any use of that route must establish the actual compatible limiting orbit and its rank; they are not consequences of the operator-norm projector certificate alone.

## Scope

This note proves a necessary consequence of (H), not a reliable-capacity gap. It does not assert that every bounded scalar multiplier is controlled by (H). The separate arbitrary-multiplier counterexample alone therefore does not logically refute (H). The required compatible complex-power limiting-family violation is established in `RATIONAL_FILTER_NO_GO.md`; combining the two arguments refutes (H), while leaving the unrestricted reliable-capacity question open.
