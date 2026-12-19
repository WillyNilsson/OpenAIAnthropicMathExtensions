# Independent review: bounded real cycle transfer

Reviewer: the abc-audit agent, independently of the authoring root agent. 15 December 2026. Read-only review of the proposed corollary, its Python implementation, and upstream `w357961.w026558` in original `P/M32970.lean`.

**Verdict: the written transfer argument is mathematically correct in its stated bounded-table model and agrees with the inspected upstream proposition. No substantive defect found.** This is a reviewed written proof, not a Lean formalization or a fresh verification of the upstream obstruction. The 52 finite checks are not a proof of the general or asymptotic statements.

Reviewed hashes:

- `notes/bounded_real_cycle_transfer.md`: `ca2e93454dfe7dd89036c0534b8ab2539e7c4604b27f7adf3fcce16047878c85`
- `scripts/dyadic_cycle_transfer.py`: `2ba5d955063d1959eaebf0c80067af0da46d5cc16b173d09d0cbbd0631b89b03`

## Checked mathematical steps

1. **Signs and bit positions.** With integer precision r>=0 and s=ceil(log2 B), the rounded numerator has absolute value at most 2^(r+s). Positions -r through s inclusive therefore suffice, including an entry exactly equal to +B or -B when B is a power of two. Each bit plane takes values in {-1,0,1}; applying the sign of the entry to each magnitude bit is valid. Python `int(Fraction(...))` rounds towards zero, as required.

2. **Integer absorption.** Each expanded contraction of sign tables is integer-valued before scaling. A total bit exponent e<=0 gives the allowed denominator 2^(-e), with a natural denominator exponent. If e>0, the contribution is integer-valued and can be put in the unrestricted integer correction. With the upstream residual written as target minus network minus Z, the new correction is Z_old plus the discarded integer contribution. This preserves the residual for the rounded network exactly. The e=0 terms could also be absorbed, but retaining them as h=0 terms is harmless.

3. **Uniform rounding bound.** The four-factor telescoping identity gives at most 4 B^3 2^(-r) per internal tuple. Both original and truncated entries remain bounded by B. The number of internal tuples is (2^p)^2 (2^(N-p))^2 = 2^(2N), using 0<=p<=N. Summing over L contractions produces exactly the stated 4 L 2^(2N) B^3 2^(-r) bound. Different p values in different summands do not affect it.

4. **Term count and graph.** Expanding four local bit-plane choices introduces at most (r+s+1)^4 terms per original summand. Each retains the same cycle incidence and the same p. Flattening all lists gives a legitimate upstream `Fin J` family; the count is independent of the external input. Empty lists describe a zero contribution and allow J=0.

5. **Asymptotic constants.** With L<=2^(delta N/2), B=2^(kappa N), and the proposed ceiling for r, the rounding contribution is at most

   4 * 2^((delta/2+2+3kappa)N) * 2^(-(2C+2+3kappa+delta/2)N-3)
   = 2^(-2CN)/2.

   Adding the assumed approximation error epsilon_N/2 gives the upstream permitted error epsilon_N. Its obstruction forbids error <=epsilon_N, so equality at the boundary creates no gap. Since r+s+1=O(N) for fixed constants, its fourth power is eventually at most 2^(delta N/2). Intersecting that eventual tail with the upstream frequently-atTop set preserves infinitely many sizes. The conclusion correctly remains infinitely often.

## Signal scale and necessary reading

The target signal is theta_N=2^(-CN); requested error is theta_N^2/2. Thus the relative error tends to zero exponentially. The corollary does not provide a constant-error lower bound for an unscaled target or a physical state distance. The source witness C is syntactically natural, but any actual witness must satisfy C>=1: if C=0, J=0 and Z=D_N give exact approximation and contradict the obstruction. For large sizes the zero network alone consequently does not meet the requested tiny tolerance.

## Minor clarifications recommended

- State r is a nonnegative integer in the finite lemma. The asymptotic choice already satisfies this.
- Interpret a real cycle contraction as the indicated unweighted contraction of bounded local tables. Any additional outer scalar must be absorbed into a local table and included in its bound; an uncontrolled outer coefficient is outside the proved model.
- The Python code is a test harness with trusted size/bound inputs. Its functions do not validate arbitrary caller preconditions. Its checked examples use single contractions; the extension to L summands is established by the written triangle-inequality argument.

The rank-one modular matrix example is also correct: its determinant vanishes, and subtracting the appropriate integer off-diagonal entry leaves entrywise error 1/(q^2 M). Its claimed limited role in warning about uncontrolled magnitudes is accurate.

## Final review addendum

The later transfer-note revision with SHA-256 `72a4aabc25d0709d0e08c66e5e87c28d62d998f44023c654d68af2b896b49d67` was also inspected. It incorporates the nonnegative integer precision, controlled outer coefficient, and signal-scale clarifications. The mathematical verdict is unchanged: no substantive defect found.
