# Actual repeated-block concentration: component handoff

`Extensions/BellBlockConcentration.lean` begins with finite-sum proofs of independent product means and variances, Popoviciu's bounded-variable variance estimate, and a finite-support center-atom argument. The continuation transfers these results through `BellBlockLaws.blockEquiv` to the actual Boolean repeated-block law and through `plusMass_expectation` to the manuscript's plus-count law.

For a nonnegative block weight `mu : Word m -> R` of total mass one, the actual repeated law has mean `k * mean(mu)` and variance exactly `k * variance(mu)`. The coordinate count lies in `[0,m]`, so its repeated variance is at most `k*m^2/4`. Under the exact mean condition `sum_s mu(s)*plusCount(s) = m*p`, the word-law and plus-mass versions are centered at `k*m*p`.

`exists_repeatLaw_center_atom` assumes `d>0` and `k*m^2/4 <= d^2/2`. It supplies an actual `j : Fin(k*m+1)` with `abs(j-k*m*p)<d` and `plusMass(repeatLaw mu k)(j) >= 1/(2*(k*m+1))`. A second entry point uses any proved second-moment bound for the actual repeated law, without imposing the Popoviciu bound. This atom can be passed directly to the concrete filter's normalizer lower bound.

All 27 public theorems have actual printed-type and axiom audits in `block_concentration_audit.txt`. The source and audit hashes, successful strict source check, and observed build are recorded in `block_concentration_verification.json`. The final combined fresh replay belongs to the root integration gate.

This module closes the bounded independent-block concentration and center-selection dependency. It does not choose every-length asymptotic parameters or independently construct the reserve/permutation/channel composition. Those are downstream modules.

Willy Nilsson directs the research. ChatGPT's coordinating agent proved the generic moment and center lemmas; the Bell filter agent transferred them to the concrete block and count laws. No independent human review or scientific priority conclusion is asserted.
