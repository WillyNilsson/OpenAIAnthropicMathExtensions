# Independent review of the proposed extension artifacts

15 December 2026. Reviewer: the ERH/source-audit branch of the project. This is a mathematical scope review, not a second local compilation of the Lean files.

Reviewed:

- `notes/research_extensions.md`, especially moving coefficients, the effective modulus, the explicit square-root/logarithm cutoff, and the halting reduction.
- `extensions/EffectiveCancellation.lean` and its visible assumptions.
- Original `project-03/src/P/M35475.lean`, which states the upstream pair-height inequality.
- `notes/bounded_real_cycle_transfer.md`, including the finite bit-plane reduction, asymptotic constants, and interpretation relative to the four-laboratory programme.

## Verdict

I found no mathematical error in the requested moving-coefficient theorem, qualitative-sublinear undecidability counterexample, or bounded-real cycle transfer. Their main scope qualifications are present and appropriate. None should be described as a new independent foundational theorem or as a completed physical protocol converse. Their novelty remains unestablished, as the notes say.

## 1. Moving coefficients

The original source's `w864747` quantifies over arbitrary coefficient vectors `c`, nonzero base vectors, and arbitrary integer exponents. It only requires the coefficient vector to be nonzero and the exponential sum to vanish. Consequently it can be instantiated separately at every natural-number index with `c = c(n)`. There is no polynomial-dependence hypothesis to preserve. The proposed moving-coefficient extension is therefore a valid direct consequence of this source interface.

For at least two bases with no root-of-unity quotient, a positive effective lower bound \(\delta\) on all pair heights gives

\[
 \delta n\le C H(n)+D
\]

at each nontrivial zero. The notes explicitly exclude cancellation at an all-zero coefficient vector; this is essential. The case of at most one base is correctly separated.

For an effective sublinear modulus, choosing positive rational \(\varepsilon\le\delta/(2C)\) gives \(CH(n)\le\delta n/2\) once the modulus threshold is reached. Combining this with the cancellation inequality forces \(n\le2D/\delta\). Thus an exact finite search is valid when the coefficient-computation procedure, number-field representation, and certified modulus are part of the input. The written note identifies these requirements.

For a fully explicit implementation, one should choose a rational certified upper bound for \(D\) and a rational certified lower bound for \(\delta\), then take an integer cutoff above both thresholds. This is an implementation clarification, not a defect in the theorem.

The square-root/logarithm estimate is also correct. From \(\log(n+1)\le2\sqrt n\), \(b\ge0\), and \(C\ge0\), it reduces to \(\delta n\le A\sqrt n+B\). The inequality \((\delta\sqrt n-A)^2\ge0\), together with \(\delta>0\), gives \(\delta^2n\le A^2+2\delta B\). No unstated positivity assumption on \(a\) or \(c\) is needed. The Lean file states the arithmetic cancellation estimate as an explicit hypothesis, matching the note's limited formal-verification claim.

## 2. Why qualitative sublinearity cannot replace a supplied modulus

The halting reduction is valid. For a program \(P\), simulating its first \(n\) steps determines whether it halts for the first time at step \(n\); hence the coefficient sequences are uniformly computable. With bases \(2\) and \(3\), coefficients \((3^n,-2^n)\) at that one index give exact cancellation. Coefficients \((1,1)\) at all other indices give a strictly positive sum. The vector never vanishes.

Both heights are zero away from at most one exceptional index, so \(H(n)=o(n)\) for every program, whether it halts or not. A uniform zero-decision algorithm on these presentations would decide halting. The non-torsion assumption remains satisfied because \(2/3\) is not a root of unity.

One useful nuance: each individual coefficient sequence in this construction has some computable modulus—after the exceptional index, the height is identically zero. What is unavailable is a way to compute a suitable modulus uniformly from the program presentation, or a modulus supplied as certified input. Thus the counterexample concerns effective access to the modulus, not the mere existential assertion that a computable modulus exists. The note's current language is compatible with this; stating the nuance explicitly would make the distinction especially clear.

## 3. Bounded-real cycle transfer

The finite reduction is sound. Rounding toward zero keeps every factor within the original magnitude bound \(B\), so the four-factor telescoping estimate is at most \(4B^3 2^{-r}\). The specified four-cycle has exactly \(2^{2N}\) internal assignments for every choice of \(p\). Summing over \(L\) contractions gives the claimed error \(4L2^{2N}B^3 2^{-r}\).

A rounded real entry has a signed binary expansion with at most \(r+s+1\) bit positions for \(s=\lceil\log_2 B\rceil\). Expanding four local tables gives at most \((r+s+1)^4\) signed contractions. Every coefficient is an integer power of two. Nonpositive exponents are permitted dyadic scales; positive exponents produce integer-valued contractions and may be absorbed into the arbitrary integer correction. This absorption is justified only because the upstream approximation is modulo an unrestricted integer-valued tensor, exactly as stated.

The asymptotic choice

\[
 r=\left\lceil(2C+2+3\kappa+\delta/2)N+3\right\rceil
\]

makes the rounding error at most \(\varepsilon_N/2\), including the factor of four. The polynomial bit-plane overhead fits inside the unused factor \(2^{\delta N/2}\) for all sufficiently large \(N\). Removing finitely many indices from the upstream infinite set preserves infinitude. Hence the stated real-coefficient corollary has the correct constants and quantifiers.

If an extra dyadic prefactor \(2^{-h}\) is included in a real contraction, it can be absorbed into one local table without increasing its bound. Arbitrary external real prefactors require the same magnitude accounting. The present note's table-bound formulation is sufficient and does not license unrestricted rescaling.

## 4. Physical interpretation and novelty

The note correctly distinguishes a scalar tensor approximation modulo integers from positive normalized quantum states, channels, trace distance, Bell-conversion fidelity, and unknown-frame quantifiers. It says that a protocol-to-cycle compilation with controlled norms, error, and success normalization is still needed. This is the appropriate scope statement. The real transfer alone does not establish a constant-error rate gap, a positive-probability conversion theorem, or an all-sufficiently-large-sizes result.

The modular matrix counterexample is used correctly: it demonstrates the necessity of size information in the matrix argument, while explicitly declining to disprove every unbounded tensor theorem. The comparison with the existing *Arithmetic tensor geometry* manuscript appropriately prevents a premature novelty claim for bit-plane reduction or two-error arithmetic rank methods.

Recommended editorial refinement: retain “corollary of the upstream obstruction,” “novelty unestablished,” and the unproved physical bridge prominently in any public summary. A concise theorem statement should include the exponentially small target and error, the coefficient bound, and the infinitely-often quantifier together.

