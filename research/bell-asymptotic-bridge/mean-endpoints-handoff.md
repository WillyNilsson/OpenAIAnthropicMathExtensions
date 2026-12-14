# Endpoint and closed-interval mean-cost identity

`Extensions/BellMeanEndpoints.lean` proves both deterministic endpoints and combines them with the interior mean-cost theorem. The final statements cover every real probability `0 <= p <= 1`.

The endpoint argument acts on the actual finite Boolean law. A nonnegative normalized law whose plus-count mean is zero is supported on the all-true word; mean equal to the word length forces support on the all-false word. Normalization identifies each law with the corresponding point mass. Every admissible nonempty endpoint `MeanBlock` therefore has Fourier budget `2^m` and rate `log 2`, and an explicit size-one product block shows that the infimum is nonempty. Thus `meanCost_zero` and `meanCost_one` both equal `log 2`.

For any real word law approximating a point mass, `transform_abs_lower_of_pointLaw` proves that every literal Walsh coefficient has magnitude at least `1 - 2*TV`. Summing gives budget at least `2^n*(1 - 2*TV)`. For a genuine `FourierApproximation` with vanishing total variation, `TV < 1/4` eventually, so `2^n <= 2*B` eventually. The previously proved factor-two rate lemma gives rate at least `log 2`; the normalized-law dimension bound supplies the reverse inequality. This establishes the endpoint product-target Fourier costs without assuming any rate conclusion or asymptotic Fourier bound.

The final public interfaces are:

- `BellMeanEndpoints.meanCost_eq_fourierCost hp hp1`: the infimum of normalized positive-length block rates with exact plus-count mean equals the infimum of actual limsup Fourier rates of vanishing-total-variation approximations to the product target.
- `BellMeanEndpoints.iid_quantumCost_eq_meanCost hp hp1`: the corresponding cost identity for the actual grouped i.i.d. Bell matrices and CP/TP/PPT preparations, using the established operational/Fourier theorem.

Rates use natural logarithms and the extended-real limsup. The minimum-attainment reformulation at each fixed block size is a separate compactness component. The quantitative manuscript schedules and potential-theory extremal curve remain separate claims; the final cost identity does not assert them.

All 28 public theorems have actual printed-type and axiom audits in `mean_endpoints_audit.txt`; strict source checking and module building succeeded. Exact hashes and observed checks are in `mean_endpoints_verification.json`. The final combined fresh replay belongs to the coordinating agent's integration gate.

Willy Nilsson directs the research. ChatGPT performed the endpoint formalization and component audit, using the independently assigned interior construction and converse. No independent human review or scientific priority conclusion is asserted.
