# A general modular-rank obstruction extracted from the four-cycle proof

Research note, 15 December 2026. Mathematical derivation by ChatGPT for the user's Alpöge research project. This is an independently derived extension and explanation of a supporting argument in the Alpöge–Anonymous–Claude source. It is not a claim of literature novelty or a new proof of their four-cycle theorem.

## The original argument we located

In `Arithmetic/project-zeros/src/P/M48715.lean`, namespace `w357961.v810778.w152346`, the lemmas `w761184`, `w142693`, and `w056803` prove an arithmetic obstruction to low-rank approximation. If an n by n rational matrix A has entries of absolute value at most 2^h and every entry is within 1/(16n), modulo an integer, of the corresponding entry of I/2, then

\[
4^n\le (16n\,2^h)^{\operatorname{rank}A}.
\]

The named endpoint weakens this to

\[
n\le\operatorname{rank}A\,[h+\lfloor\log_2 n\rfloor+8].
\]

`P/M02841.lean:w522606` exposes this lemma to the tensor compiler. `P/M76981.lean:w415100` uses it for the final contradiction. The mechanism is that `I-2Z` has odd determinant for every integer matrix Z. Rank bounds and a small real perturbation cannot produce the determinant forced by that integrality condition.

Primary source: [original verified archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html). Convenient mirror locator: [M48715](https://github.com/Deicyde/alpoge-dec14/blob/main/Arithmetic/project-zeros/src/P/M48715.lean). The actual research inspection used the original SHA256-verified archive extracted by the parent research process. No source license is presumed.

## General theorem: real matrices, arbitrary rational modular targets

Let n be a positive integer, q be an integer with q >= 2, and R an n by n integer matrix. Assume q does not divide det(R). Write

\[
d=\min_{z\in\mathbb Z}|\det R-qz|>0.
\]

Thus d is an integer; it is at least 1. Coprimality of det(R) and q is a sufficient condition, but the weaker nondivisibility condition is enough.

Let A be an n by n real matrix of rank r. Suppose B, epsilon are nonnegative and

\[
|A_{ij}|\le B,\qquad
\operatorname{dist}\left(A_{ij}-\frac{R_{ij}}q,\mathbb Z\right)\le\varepsilon
\quad\text{for all }i,j.
\]

Then

\[
\boxed{\quad
\frac{d}{q^n}
\le n!\sum_{k=0}^{r}\binom nk B^k\varepsilon^{n-k}.
\quad} \tag{1}
\]

By the row form of Hadamard's inequality, one also has

\[
\boxed{\quad
\frac{d}{q^n}
\le n^{n/2}\sum_{k=0}^{r}\binom nk B^k\varepsilon^{n-k}.
\quad} \tag{2}
\]

Both inequalities hold over real matrices: rationality of A is unnecessary. One may use the smaller of the two prefactors. If epsilon is zero, they force r=n.

### Complete proof

For each entry choose an integer Z_ij so that

\[
E=\frac Rq-A-Z,\qquad |E_{ij}|\le\varepsilon.
\]

Then q(A+E)=R-qZ. Taking determinants gives

\[
|\det(A+E)|=q^{-n}|\det(R-qZ)|.
\]

The integer det(R-qZ) is congruent to det(R) modulo q. It therefore has absolute value at least d. This proves the lower bound

\[
|\det(A+E)|\ge d/q^n. \tag{3}
\]

Expand det(A+E) by multilinearity in its rows. For each subset S of the row indices, the corresponding determinant uses rows from A on S and rows from E elsewhere. If |S|>r, those rows from A are linearly dependent, so that determinant vanishes. For |S|=k<=r, the Leibniz expansion bounds its absolute value by n! B^k epsilon^(n-k). There are binomial(n,k) choices of S. Summing proves (1).

Alternatively, each selected row from A has Euclidean norm at most sqrt(n) B and each selected row from E has norm at most sqrt(n) epsilon. Hadamard's inequality bounds the same determinant by n^(n/2) B^k epsilon^(n-k). Summing proves (2). This completes the proof.

### Explicit rank-versus-magnitude-versus-precision bound

If B>epsilon>0, the elementary estimate

\[
\sum_{k=0}^r\binom nk(B/\varepsilon)^k
\le2^n(B/\varepsilon)^r
\]

and n!<=n^n imply

\[
r\ge
\frac{\log d-n\log(2qn\varepsilon)}{\log(B/\varepsilon)}. \tag{4}
\]

The Hadamard version improves this to

\[
r\ge
\frac{\log d-n\log(2q\sqrt n\,\varepsilon)}{\log(B/\varepsilon)}. \tag{5}
\]

These are useful when their numerators are positive. Otherwise the nonnegative rank bound remains available. The primary inequalities (1) and (2) avoid logarithm edge cases.

Setting q=2, R=I, B=2^h and epsilon=1/(16n) in (1), and using n!<=n^n, recovers the source's stronger intermediate inequality 4^n<=(16n 2^h)^r.

### Rectangular version

If a rectangular integer target R has an m by m minor whose determinant is not divisible by q, apply (1) or (2) to that minor of A. Since the minor rank is at most the rank of A, the same lower bounds hold with n=m and r replaced by rank(A), or trivially if rank(A)>=m. For prime q, m may be the rank of R over the finite field F_q.

## A rigorous limitation: a magnitude bound is essential

For any integer q>=2 and any positive integer M, consider

\[
A_M=\begin{pmatrix}
1/q&M\\[2pt]
1/(q^2M)&1/q
\end{pmatrix}.
\]

Its determinant is zero, and it has rank one. Modulo integers it approaches I/q entrywise: the sole error is 1/(q^2 M) in the lower-left entry, while the upper-right entry M is an integer. Thus a rank-one matrix can approximate a full-rank modular target arbitrarily closely if its magnitude is allowed to grow.

For n=2m, placing m copies of this block on the diagonal gives a rank-n/2 matrix with B=M and epsilon=1/(q^2 M). As M tends to infinity with n and q fixed, (4) and (5) approach the lower bound r>=n/2. Consequently the leading asymptotic dependence on magnitude and precision in this family is attained. This is a limitation on any attempted magnitude-free strengthening, not a counterexample to the source theorem.

This example is especially relevant to extensions from signed/dyadic tensor networks to real or complex local tensors: a norm bound, an explicit bit-complexity bound, or an equivalent control on cancellation must remain in the statement.

## How it fits the four-cycle proof

The huge proof does not obtain a contradiction merely by flattening the original four-party tensor. It assumes efficient cycle approximations, builds a more elaborate modular network calculus, and then obtains a matrix approximating I/2 modulo integers with incompatible rank, magnitude, and accuracy bounds. The endpoint can be compressed to the one-page determinant argument above; the network amplification is the difficult preceding construction.

This note generalizes that endpoint, not the full network amplification. It does not by itself yield a constant-error physical network capacity gap, a uniform-in-size lower bound, or a new arithmetic theorem. Those require separate bridges.

## Computational checks

`experiments/erh_modular_rank/check_modular_rank.py` checks the rational specialization of (1) exactly using Python `Fraction` arithmetic and SymPy determinants/ranks. It includes the rank-one obstruction family, block-diagonal families, full-rank targets with small errors, and deterministic random low-rank matrices. It also checks the elementary modulus lower bound and the determinant row expansion term by term. These finite checks support implementation correctness; the proof above establishes the theorem.

## Novelty and next work

The determinant method is elementary and belongs naturally to arithmetic matrix rigidity. We have not established priority for this generalization. Its immediate contribution to this project is a compact, reusable statement with full assumptions and a demonstrated obstruction to removing the magnitude hypothesis.

A closely related, stronger result under a different error model appears in the December 11 manuscript [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), in the section “A rank bound with two errors” (theorem label `thm:robust-cut-rank`). There a tensor is decomposed into a dyadic term of controlled denominator, an integer term divisible by a large power of two, and a small relative Frobenius error. The proof again compares a nonzero minor's divisibility lower bound with a real norm upper bound, using rank to eliminate terms in a row expansion. That denominator control is different from the entry-magnitude control in this note. The existing manuscript is important attribution and context: the present general-modulus formulation should not be portrayed as the creation of a new arithmetic tensor theory.

Promising follow-up: isolate the precise norm and precision losses in the source's modular tensor compiler, use the generalized lemma for targets other than crossing identity tensors, and determine whether a choice of modulus or modular rank can improve any existing quantitative separation. Any such claim should be checked against the exact compiler before publication.
