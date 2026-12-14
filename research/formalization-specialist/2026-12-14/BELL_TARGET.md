# Alternative target: exact finite Bell assistance

Priority follows the four-laboratory request #12. This is a proposed proof contract, not compiled evidence. It derives from central source `d46a1f3f0434c0e4d12136185bb63db344d99f40`.



Suggested new files are `Extensions/RankDistance.lean`, `Extensions/FlowConverse.lean`, and a scope/evidence note. These names are proposals; no source files or remote reservations were created in this audit.

### Operational theorem to deliver

The intended statement is the following mathematical contract, using existing names. This is an uncompiled proposed signature, not checking evidence:

```lean
-- All A B H O S T have Fintype instances; A B H have DecidableEq.
-- k is positive and Protocol's target alphabet is Fin k.
theorem rectangle_converse
    (k : Nat) (hk : 0 < k)
    (P : FlowAchievability.Protocol A B H (Fin k) O S T)
    (psi : A × B -> H -> Complex)
    (flag : O -> S -> T -> Bool)
    (exact : FlowAchievability.ExactSuccess P psi flag
      (FlowAchievability.bell (Fin k)))
    (C : Finset A) (D : Finset B)
    (hcut : C.card + D.card < k) :
    ((k : Real) - C.card - D.card) *
      FlowAchievability.successProbability P psi flag <=
    k * (sum a, sum b,
      if a ∉ C ∧ b ∉ D then
        sum h, Complex.normSq (psi (a, b) h)
      else 0)
```

The raw theorem should require no diagonal reduced state and no normalization. It is homogeneous in the actual input amplitude and uses exact flagged branches, including zero-probability branches. A corollary with `PurificationTransport.Purifies p psi` rewrites the right-hand side using its existing `row_mass` theorem. Adding `p >= 0` and `sum p=1` gives the normalized manuscript interpretation. A finite exact theorem for this concrete class is valuable but must be labelled helper-first; arbitrary adaptive LOCC is a later scope extension.

### Dependency graph and proof plan

1. **Entrywise distance lemma.** For finite `I,J`, scalar `alpha : Complex`, `U : Matrix I J Complex`, and `V : Matrix J I Complex`, prove

   \[
   (|I|-|J|)|\alpha|^2\le
   \sum_{i,j}\left|\alpha\delta_{ij}-(UV)_{ij}\right|^2.
   \]

   Use real subtraction in the public formula, or explicitly justify a natural truncated subtraction. No Hermitian, PSD, normality or bounded-entry hypothesis is needed. When `|J|>=|I|`, the real-left-hand side is nonpositive. Otherwise let `W=ker(V)` inside Euclidean space, obtain `dim W >= |I|-|J|`, choose an orthonormal basis, and apply finite Bessel row by row to `alpha I-UV`. On `W`, this matrix acts as `alpha I`. The public norm must be the displayed entrywise `Complex.normSq` sum.

2. **Actual cut factorization.** Mask the input by `a notin C` and `b notin D`. At each helper outcome, its coefficient matrix is `(1-P_C) M (1-P_D)`. Prove, rather than assume, the factorization of `M-M_rectangle` through the index `C disjoint-union D`. Left and right terminal maps preserve that factorization. Existing `localAction` uses a transpose on the right, not an adjoint; keep this convention explicit.

3. **Branch inequality.** An exact flagged output is `c * bell_k`. Apply the distance lemma with `alpha=c*sqrt(1/k)` to the difference between that output and its bad-rank part. The residual is exactly the output of the unchanged protocol on the masked input. Derive `(k-r) normSq(c) <= k * residual_mass`.

4. **Protocol composition.** Sum over flags, enlarge to all branches by nonnegativity, then use existing `FlowAchievability.protocol_total_mass` on the unnormalized masked input. Bell normalization identifies `normSq(c)` with actual success mass. Use `PurificationTransport.row_mass` only for the final normalized-table corollary.

5. **Next distinct milestone.** Prove all rectangular cuts imply existence of the numerical feasible flow. Compose with `flow_achievable` and the converse to identify the finite helper-first exact-success optimum, including zero flow and target dimension exceeding a terminal dimension. Adaptive LOCC reduction and fidelity remain separately tracked.

### Existing pinned Mathlib infrastructure

I inspected the actual local dependency checkout at `/workspace/scratch/f8e3ea10ccef/work/lean_release/.lake/packages/mathlib` and verified its git head is `0df444a360eaa60ab8c11dca51a86af692955474`, the portfolio pin. Source search found no ready Eckart–Young/Frobenius rank-distance theorem and no max-flow/min-cut declaration. This is a source-search finding, not a proof of absence under every possible name.

| Need | Existing declaration and source |
|---|---|
| Matrix as a map on Euclidean space | `Matrix.toEuclideanLin`; use current `Matrix.toLpLin_apply` and `Matrix.ofLp_toLpLin` rewrite lemmas in `Mathlib/Analysis/Normed/Lp/Matrix.lean`. Older Euclidean aliases are deprecated and would trip strict warnings. |
| Rank-nullity | `LinearMap.finrank_range_add_finrank_ker`, `Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean`. |
| Bound range by codomain dimension | `Submodule.finrank_le`; `finrank_euclideanSpace` / `finrank_euclideanSpace_fin` in `Mathlib/Analysis/InnerProductSpace/PiL2.lean`. |
| Orthonormal basis of the kernel | `stdOrthonormalBasis`, `PiL2.lean`; submodules have an induced inner-product space. |
| Include that basis into the ambient space | `Orthonormal.comp_linearIsometry` with the kernel's `subtypeₗᵢ`, `Mathlib/Analysis/InnerProductSpace/Orthonormal.lean`. |
| Finite Bessel inequality | `Orthonormal.sum_inner_products_le`, same file. It states the finite sum of squared inner-product norms is at most the squared ambient norm. |
| Identify coordinate squared norm | `EuclideanSpace.norm_sq_eq` and `PiLp.inner_apply`, `PiL2.lean`. Complex conjugation must match row multiplication. |
| Optional matrix-rank interface | `Matrix.rank_mul_le_left`, `rank_mul_le_right`, `rank_le_card_width`, `rank_le_card_height`, `Mathlib/LinearAlgebra/Matrix/Rank.lean`. |
| Explicit Frobenius norm if desired | `Matrix.frobenius_norm_def` and scope `Matrix.Norms.Frobenius`, `Mathlib/Analysis/Matrix/Normed.lean`. The default matrix norm is not implicitly Frobenius. |

A convenient Bessel orientation is to use the conjugated matrix row as the test vector: its inner product with a kernel basis vector is the conjugate of the corresponding matrix-product coordinate, so squared absolute values agree. This avoids an unnecessary full singular-value decomposition and orthonormal-basis extension.

