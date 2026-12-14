# Covariance square-root comparison and prefactor

`Extensions/RepetitionSquareRoot.lean` derives the finite-ensemble square-root
comparison from actual positive complex matrices. The main assumptions are
`D.PosDef`, nonnegative weights, a literal barycenter `D = sum p_s A_s`,
commutation of each `A_s` with `D`, and `A_s <= C • D`. The conclusion is
`sqrt D <= sqrt C • sum p_s sqrt A_s`. No separate weight-normalization
assumption is needed for this algebraic statement.

The proof uses operator monotonicity of the positive square root, multiplication
by commuting positive matrices, finite summation, and cancellation by the actual
matrix inverse of `sqrt D`. It proves the square-root factorization of literal
finite matrix tensors and gives the corresponding tensor-power specialization.

`Extensions/RepetitionPrefactor.lean` defines the actual copied operator with
entries `product_i Ω (fun l => x l i) (fun l => y l i)`. It proves its positivity,
the copy/laboratory regrouping, exact trace factorization, tensor Loewner
monotonicity, and expansion of independent finite local ensembles with possibly
different alphabets. The concluding `covariance_prefactor` derives

`rt(copies Ω * product_l sqrt D_l) <= positiveLocalNorm Ω ^ card K * product_l sqrt C_l`.

This uses normalized actual one-site densities, literal local covariance
barycenters, commutation and domination. The covariance construction is not
assumed completed by this theorem; its supplied objects and all hypotheses are
visible in the type.

The final `purification_covariance_prefactor` also constructs actual copied
rectangular purifications and proves their Gram identity. Its quadratic form
uses column vectorization with the auxiliary index first, so the operator is
`1_aux ⊗ product_l sqrt D_l`. It has no normalization assumption on the input
purification. Thus the first equality and the inequality in manuscript
`tn:prefactor` are both covered for finite ensembles.

Both files passed strict compilation and `lake build` under the pinned project.
The printed key theorem axioms are only `propext`, `Classical.choice`, and
`Quot.sound`. Combined auditing and fresh replay remain the root integrator's
gate. The existing universal covariance construction, ensemble existence,
selection and final tensor theorem are not inferred from these statements.
