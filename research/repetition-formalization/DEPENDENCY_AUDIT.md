# Independent AI audit of the positive-operator tensor argument

Source: `WillyNilsson/OpenAIAnthropicMathExtensions`, base commit
`aa8d588612f2f24338605ac7244ff4e3065bc9f3`, `notes/repetition.tex`,
Section 2, manuscript labels `tn:selection` through `tn:schmidt`.
Audit date: 14 December 2026. ChatGPT performed this analysis under Willy
Nilsson's direction. This is an independent AI reasoning pass, not an
independent human expert review and not a completed Lean verification.

## Finding

I found no mathematical counterexample or invalid step in the central
argument on this pass. I checked the actual index orientation in the
disjoint-block contraction independently. This positive assessment is
limited to the argument examined; it does not certify the full manuscript.
The proof depends on substantial finite-dimensional analysis, finite Ramsey
theory and limiting arguments that still need their own formal proofs.

## Dependency chain and checked obligations

1. **Positive restriction of the complex injective Hilbert norm.** For a
   globally positive matrix `Omega`, the polar decomposition of a product
   matrix `X` and Hilbert-Schmidt Cauchy-Schwarz give
   `|Tr(Omega X)|² <= Tr(Omega |X|) Tr(Omega |X*|)`. The two absolute
   values factor over laboratories and preserve every local HS norm.
   This step does not assume that `Omega` is separable. Compactness gives
   positive optimizers. The identity test proves `b(Omega)>0` for nonzero
   positive `Omega`, which is needed before ratios and logarithms.

2. **Common approximately independent-mixture marginals.** Finite Ramsey
   selection makes all increasing ordered `r`-site marginals close and,
   separately, all two-site marginals close. The variance computation uses
   only equal-outcome events. Those events are invariant under exchanging
   the two positions, so no unproved permutation symmetry is inserted.
   Conditioning on the first block's classical outcome frequency gives a
   genuine conditional quantum state on the second block; averaging its
   one-site marginals realizes `W=E[V_2|V_1]`. Thus the mixture reconstructed
   from `W` consists of actual density matrices, not arbitrary classical
   probability vectors. Tomographic reconstruction and telescoping give
   the displayed finite error. The Ramsey threshold may depend on all
   fixed dimensions, `r`, and tolerance, but is uniform over input states.

3. **Universal covariance.** Partial tracing the normalized symmetric
   projector proves `sigma^k <= C D`. Choosing `sigma=I/d` makes `D`
   strictly positive. Its permutation formula makes it real symmetric and
   ensures commutation with every `sigma^k`. Joint diagonalization gives
   `sqrt(sigma^k) >= sigma^k D^(-1/2)/sqrt(C)`. Averaging gives the claimed
   square-root domination. The exact polynomial
   `C=choose(k+d²-1,d²-1)` and its subexponential growth matter later.

4. **Prefactor.** Tensoring the covariance square-root bound preserves the
   positive order. The positive trace against `Omega^k` is an integral of
   the `k`th powers of genuine one-copy product tests. The local tests
   `sqrt(sigma_i)` have HS norm one. This proves the prefactor without
   already assuming the desired multiplicativity.

5. **Weighted averaged Gram estimate.** All insertion maps send the same
   block purification `t` to the same vector. Apply the HS domination of
   operator norm to `Vbar sqrt(J')` and `(J')^(-1/2)t`. This gives the
   prefactor times the averaged pairwise Gram trace. No independence of
   insertion maps or orthogonality of their images is assumed.

6. **Disjoint-block index contraction.** For one selected physical block
   with indices `a,b`, a complement with index `u`, block purification
   `T`, and complement purification `U`, direct matrix multiplication gives
   the summand
   `J[b',a] (TT*)[a',b] (UU*)[u',u] X[(a,b,u),(a',b',u')]`.
   This agrees with `tn:cross`, including the orientation of `Omega`.
   No partial transpose, conjugate state, or omitted transpose is needed.
   Contracting `a,b'` defines an actual remaining matrix `Z`; the result
   is `Tr((Omega_block tensor Omega_complement) Z)`. When `X` and `J`
   factor by laboratory, so does `Z`. The complex injective norm, not a
   positive-only hypothesis on `Z`, supplies the residual bound.

7. **Vectorized marginal bound.** The squared HS norm of the actual local
   contraction `Z_i` is an expectation of the rank-one operator of
   `vec(J_i)` in the appropriate reduced state of `vec(X_i)`. The retained
   row and column coordinates come from disjoint paired sites; therefore
   the selected tensor-power mixture reduces to a mixture of
   `sigma_row^k tensor sigma_col^k`. It does not assert independence of
   row and column within one paired site. The central covariance bounds
   each term by `C_i² D_i tensor D_i`. Since `D_i,J_i` are real symmetric,
   the vectorization expectation is exactly `Tr(J_i D_i J_i D_i)=1`.
   Trace-norm error costs `eta ||J_i||_2²`, as stated.

8. **Diagonal terms.** Tracing the selected auxiliary register contributes
   exactly `(dim R)^k`. HS contraction bounds the local partial trace by
   `||J_i||_2 ||X_i||_2`. Positivity of the weighted diagonal Gram trace
   follows from positivity of both factors.

9. **Limits and finite powers.** Fix `k,L`, make the marginal tolerance
   arbitrarily small through the uniform eventual bound, then let `L`
   increase. Only afterwards let `k` increase. This order removes the
   possibly large fixed auxiliary and inverse-covariance factors before
   varying `k`. Iterating the eventual `k`-step ratio bound in each residue
   class and using `log C/k -> 0` bounds exponential growth. Product tests
   make the sequence supermultiplicative; any strict finite-power gain
   would repeat indefinitely and violate that growth bound.

10. **Different tensors.** Local Schmidt expansions and weighted Cauchy-
    Schwarz give `epsilon(U tensor V)² <= epsilon(U tensor conjugate(U))
    epsilon(V tensor conjugate(V))`. The local vectors in the latter
    contractions have norm one because their Schmidt coefficients have
    squared sum one. A local Hermitian orthonormal operator basis makes
    every coefficient tensor of a Hermitian operator real. The already
    proved identical-power theorem then yields mixed multiplicativity.

## Formalization priorities

The weighted Gram inequality and exact disjoint-block contraction are
valuable first components because they involve the actual operators and
quantifiers of the central proof. They should be followed by the
vectorized-marginal identity, positivity/complex-norm bridge, and the
universal covariance construction. Finite Ramsey selection and its
conditional tomography proof are a major independent dependency.
Proving only the final scalar recurrence would not establish this tensor
theorem or its operational repetition consequence.

The operational statements additionally need an actual definition of
separable states, the purification-to-support-function bridge, and
tensor-power regrouping. Nothing in this audit closes the memory,
type/entropy, or Werner-relative-entropy results.

## Diagnostics

A separate probe optimized 215 random rank-one positive tensors and their
doubles using alternating positive local HS updates. It found no reported
violation. These are local numerical optimizations with no global upper
certificates, so they do not prove the theorem. The byte-for-byte original
scripts and results are preserved in [diagnostics/](diagnostics/README.md),
with a hash manifest and explicit limits on their interpretation.

## Simpler verified route from eventual ratios to finite-power rigidity

The main agent identified a useful simplification of item 9, and I checked
it independently. It preserves the manuscript's parameter order while
avoiding residue-class iteration and logarithmic limsup calculus.

For fixed `k>=1` and every `n>=k`, product tests give
`a_n >= a_k a_(n-k)`. Since `a_(n-k)>0`, this implies
`a_k <= a_n/a_(n-k)`. The manuscript's eventual ratio bound therefore
immediately implies `a_k <= B_k = b^k product_i C_i(k)^(3/2)`:
for any positive epsilon, use one sufficiently large `n` for which the
ratio is at most `B_k+epsilon`, and then send epsilon to zero.

Suppose a fixed `N` had `a_N>b^N`. Supermultiplicativity would imply
`a_(jN)>=a_N^j`, while the finite bound just proved gives
`a_(jN)<=b^(jN) product_i C_i(jN)^(3/2)`. Dividing by `b^(jN)>0`
would make a fixed exponential gain at most a polynomial in `j`, which
is impossible as `j` grows. Thus `a_N=b^N` for every `N`.

This is an alternative proof route for formalization, not a change to the
published manuscript or an independent proof of the preceding ratio
bound. It still requires the positive-state selection, covariance,
contraction and uniform approximation arguments.
