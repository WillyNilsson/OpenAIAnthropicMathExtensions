# A memory inequality with an explicit finite-block defect

This section expands the memory argument in the supplied notes. It does not
use multiplicativity of positive operator tensors. That theorem is needed
only for the single-copy and two-copy consequences stated afterward.
All Hilbert spaces below are finite dimensional and logarithms are natural.

## The statement

For a positive operator $Y$ on $A\otimes B$, set
\[
h(Y)=\max_{\sigma\in\mathrm{Sep}(A:B)}\operatorname{Tr}(\sigma Y),
\qquad
h_\infty(Y)=\sup_{j\ge1}h(Y^{\otimes j})^{1/j}.
\]
The factors of a tensor power are grouped by laboratory. In particular,
$\mathrm{Sep}(A^j:B^j)$ permits arbitrary entanglement among the $A$ registers
and among the $B$ registers. Supermultiplicativity makes the supremum a limit.

Let $\theta_{AA'BB'}$ extend $\rho_{AB}$ and write
\[
\mathcal I_\theta=I(AA':BB')_\theta-I(A':B')_\theta,
\qquad d=\dim(A'B').
\]
For $Y>0$, every positive integer $n$ and every $t>h_\infty(Y)$, the argument
below proves
\[
\mathcal I_\theta\ge
\operatorname{Tr}\rho\log Y-\log t
-\frac1n\log\binom{n+d^2-1}{d^2-1}.                 \tag{M1}
\]
Consequently,
\[
\boxed{\mathcal I_\theta\ge
\operatorname{Tr}\rho\log Y-\log h_\infty(Y).}       \tag{M2}
\]
The finite-block defect in (M1) is an explicit addition to the original
presentation. It makes the order of the limits visible: the extension and
its dimension are fixed while $n$ grows, and the infimum over extensions
comes after (M2).

## The positive map and its resolvent

First suppose $\theta>0$. Put
\[
S=\theta_{AA'}\otimes\theta_{BB'},\quad
T=\theta_{A'}\otimes\theta_{B'},\quad
\tau=\theta_{A'B'}.
\]
We identify tensor factors in the order $AB:A'B'$ when writing $I\otimes X$.
Use a subscript $n$ for $n$ tensor powers. For $u\in\mathbb R$ and
$a=(1+iu)/2$, define
\[
\mathcal R_{n,u}(X)=S_n^a
\bigl[I\otimes(T_n^{-a}XT_n^{-\bar a})\bigr]S_n^{\bar a}.
                                                        \tag{M3}
\]
This map is completely positive. It preserves trace because
\[
\operatorname{Tr}\mathcal R_{n,u}(X)
=\operatorname{Tr}T_n^{-a}XT_n^{-\bar a}T_n
=\operatorname{Tr}X.
\]
The middle equality uses $\operatorname{Tr}_{A^nB^n}S_n=T_n$; the last uses
$a+\bar a=1$. Both $S_n$ and $T_n$ factor between laboratories. Therefore
$\mathcal R_{n,u}$ is a product of local channels, with the same $u$ at both
laboratories. Averaging with
\[
\beta_0(u)=\frac{\pi}{2(\cosh(\pi u)+1)},\qquad
\mathcal R_n=\int_{\mathbb R}\beta_0(u)\mathcal R_{n,u}\,du,
\]
gives a channel implementable by local operations and shared randomness.
The rotated channel is equation (53) of Sutter, Berta and Tomamichel,
*Multivariate Trace Inequalities*, and the density is equation (32);
the four-matrix trace inequality used below is equation (54),
[arXiv:1604.03023v3](https://arxiv.org/abs/1604.03023v3).

On the memory define the positive linear map
\[
\mathcal L_n(Z)=\mathcal R_n^*(Y^{\otimes n}\otimes Z).
\]
Start the memory in $I/d^n$. Apply $\mathcal R_n$ repeatedly, retaining all
fresh outputs and feeding only the memory into the next application. After
$k$ applications the joint output, including the memory, is separable
between laboratories. By the defining adjoint identity,
\[
\frac{1}{d^n}\operatorname{Tr}\mathcal L_n^k(I)
\le h(Y^{\otimes nk})\le h_\infty(Y)^{nk}.
\]
Positivity then gives
\[
\|\mathcal L_n^k(I)\|_\infty
\le d^n h_\infty(Y)^{nk}.
\]
At fixed $n$, the series
\[
Z=\sum_{k=0}^\infty t^{-nk}\mathcal L_n^k(I)           \tag{M4}
\]
converges in operator norm. It satisfies $Z\succeq I$ and
\[
\mathcal L_n(Z)=t^n(Z-I)\preceq t^n Z.                \tag{M5}
\]
The factor $d^n$ is used only to establish convergence at fixed $n$.
It is not carried into the final exponent.

## Why pinching has only a polynomial cost

Let $U_\pi$ permute the $n$ copies of the entire memory $A'B'$. Each term in
(M4) commutes with every $U_\pi$: the recovery channel is covariant, its
input $I$ is invariant, and the score $Y^{\otimes n}$ is invariant.
Choose a basis of the $d^2$-dimensional one-site matrix space. Under
conjugation by $U_\pi$, a tensor word in this basis is sent to its permuted
word. An invariant matrix is a linear combination of orbit sums. The number
of such orbits is the number of weak compositions of $n$ into $d^2$ parts,
namely
\[
N_{n,d}=\binom{n+d^2-1}{d^2-1}.
\]
Every distinct spectral projection of $Z$ is a polynomial in $Z$, so it is
invariant. Distinct nonzero spectral projections are linearly independent.
The number $r_n$ of these projections therefore obeys $r_n\le N_{n,d}$.

Let $\mathcal P_Z$ denote pinching in these projections, and put
\[
X=Z^{-1}\mathcal P_Z(\tau_n).
\]
The two factors commute and are positive definite. Thus
\[
\operatorname{Tr}(XZ)=1,\qquad
\log X+\log Z=\log\mathcal P_Z(\tau_n).
\]
The pinching inequality $\tau_n\preceq r_n\mathcal P_Z(\tau_n)$ and operator
monotonicity of the logarithm imply
\[
0\le D(\tau_n\Vert\mathcal P_Z(\tau_n))\le\log r_n
\le\log N_{n,d}.                                      \tag{M6}
\]

## The order of the four factors

Apply the four-matrix Golden--Thompson inequality, Corollary 3.3 and
equation (54) of Sutter, Berta and Tomamichel, to the logarithms of
\[
Y^{\otimes n}\otimes Z,\quad S_n,\quad I\otimes T_n^{-1},
\quad I\otimes X,
\]
in this order. With
\[
H=\log(Y^{\otimes n}\otimes Z)+\log S_n
-I\otimes\log T_n+I\otimes\log X,
\]
it yields
\[
\operatorname{Tr}e^H
\le\operatorname{Tr}(Y^{\otimes n}\otimes Z)\mathcal R_n(X)
=\operatorname{Tr}X\mathcal L_n(Z)
\le t^n.                                             \tag{M7}
\]
For clarity, the squared Hilbert--Schmidt norm in the integrand is that of
$A^aS_n^a(I\otimes T_n^{-a})(I\otimes X^a)$, where
$A=Y^{\otimes n}\otimes Z$. On multiplication by its adjoint, the two
powers of $X$ combine to $X$, and cyclicity combines the two powers of $A$
to $A$. The remaining product is exactly $A\mathcal R_{n,u}(X)$.

The Gibbs variational inequality applied to the actual state $\theta_n$
and (M6) give
\[
\begin{aligned}
n\log t&\ge \log\operatorname{Tr}e^H
\ge \operatorname{Tr}\theta_n(H-\log\theta_n)\\
&=n\operatorname{Tr}\rho\log Y-n\mathcal I_\theta
-D(\tau_n\Vert\mathcal P_Z(\tau_n))\\
&\ge n\operatorname{Tr}\rho\log Y-n\mathcal I_\theta-\log N_{n,d}.
\end{aligned}
\]
This proves (M1) for full-rank extensions. For a singular extension,
apply (M1) to
$\theta_\epsilon=(1-\epsilon)\theta+\epsilon I/\dim(AA'BB')$ and let
$\epsilon$ decrease to zero at fixed $n$ and $t$. Its $AB$ marginal
converges to $\rho$, entropy is continuous in these fixed dimensions, and
$\log Y$ is bounded. Thus (M1) holds for every extension. Since
$\log N_{n,d}=O_d(\log n)$, now let $n$ grow with the extension fixed and
then let $t$ decrease to $h_\infty(Y)$. This proves (M2) for every
extension. The proof with products of all local marginals applies to any
fixed finite number of laboratories.

## Relation to the closest previous result

Berta and Tomamichel, *Entanglement Monogamy via Multivariate Trace
Inequalities*, Communications in Mathematical Physics **405**, 29 (2024),
[doi:10.1007/s00220-023-04920-5](https://doi.org/10.1007/s00220-023-04920-5),
already use these recovery maps for CEMI. Their Theorem 9 bounds CEMI by
one half of a regularized relative entropy of entanglement with
**separable measurements**. The subscript SEP there restricts the
measurement, in addition to the separability of comparison states.
Equation (M2) allows an arbitrary positive global score $Y$ and pays for it
through $h_\infty(Y)$. The resolvent construction and the subsequent
pinching are the proposed additional steps; the recovery channel and
multivariate trace inequality are imported tools.

## Consequences that use the tensor theorem

Assume the positive-tensor theorem established in the tensor section. Its
purification consequence is
\[
h_\infty(Y)\le h(Y\otimes\bar Y)^{1/2}\le h(Y^2)^{1/2}.             \tag{M8}
\]
For $\delta=\inf_{\sigma\in\mathrm{Sep}}\|\rho-\sigma\|_1$, convex
minimax supplies an effect $0\preceq M\preceq I$ with
$q-s=\delta/2$, where $q=\operatorname{Tr}\rho M$ and $s=h(M)$.
For $v>0$, take $Y=I+(e^v-1)M$. Functional calculus gives
$\log Y\succeq vM$ and $Y^2\preceq I+(e^{2v}-1)M$. Combining (M2) and
(M8), optimizing over $v$, and using binary Pinsker in nats gives
\[
\mathcal I_\theta\ge\tfrac12D_{\rm bin}(q\Vert s)
\ge(q-s)^2=\delta^2/4.
\]
The definition $E_I(\rho)=\tfrac12\inf_\theta\mathcal I_\theta$ therefore
gives $E_I(\rho)\ge\delta^2/8$. The dimension-free question is explicitly
posed in Lancien and Winter, *Flexible constrained de Finetti reductions
and applications*, Remark 4.7,
[arXiv:1605.09013v2](https://arxiv.org/abs/1605.09013v2).

To apply (M2) to a singular projector, first note that for any $P\succeq0$
and $\epsilon>0$,
\[
h_\infty(P)\le h_\infty(P+\epsilon I)
\le h_\infty(P)+\epsilon.
\]
Indeed, expand $(P+\epsilon I)^{\otimes n}$. The marginal on any $j$
selected sites of a state separable between the laboratories is still
separable between the laboratories. Each corresponding term therefore
has expectation at most $h(P^{\otimes j})\le h_\infty(P)^j$, with the
$j=0$ term equal to one. The binomial sum is at most
$(h_\infty(P)+\epsilon)^n$; the lower bound follows from monotonicity.
For $P=P_-$ and the normalized antisymmetric state $\alpha_d$,
$\operatorname{Tr}\alpha_d\log(P_-+\epsilon I)=\log(1+\epsilon)$.
Apply (M2) to $P_-+\epsilon I$ and let $\epsilon$ decrease to zero.
The repeated-projector formula then gives
\[
E_I(\alpha_d)\ge\tfrac14\log\frac{2d}{d-1}.
\]
Christandl, Schuch and Winter's antisymmetric extension gives, for even $d$,
$E_{\rm sq}(\alpha_d)\le\log((d+2)/d)$
([arXiv:0910.4151](https://arxiv.org/abs/0910.4151)). At $d=10$ these bounds
already separate the measures:
\[
E_I(\alpha_{10})\ge0.19962692405\ldots
>0.18232155679\ldots\ge E_{\rm sq}(\alpha_{10}).       \tag{M9}
\]
The strict comparison is exact: $20/9>(6/5)^4$, since
$12500>11664$. Among the even dimensions at least two, ten is the first
where these particular bounds give a separation. This is a consequence
of the proposed tensor theorem, not an independently formalized result.

## Computational scope

The accompanying `memory_check.py` reconstructs noncommuting examples of
the recovery map, its adjoint, the resolvent and the pinching. It checks 24
random full-rank extensions and 120 four-factor identities, with a fixed
seed. The channel integral is approximated by positive quadrature weights.
These are finite numerical diagnostics of the formulas and conventions;
the proof above uses the exact integral and its cited theorem.
