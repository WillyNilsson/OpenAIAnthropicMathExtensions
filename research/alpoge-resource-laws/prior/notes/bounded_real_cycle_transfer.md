# From signed dyadic cycles to bounded real tensor networks

Research direction: Willy Nilsson. Mathematical derivation and implementation: ChatGPT. 15 December 2026.

**Status:** rigorous written corollary of the upstream cycle obstruction; exact finite compiler checks; no complete Lean formalization. Novelty is unestablished. Bit-plane reduction is a standard device. OpenAI's existing *Arithmetic tensor geometry* manuscript contains broader related two-error methods and must be considered before any publication claim.

## The upstream theorem and its precise scope

In `project-zeros/src/P/M32970.lean`, `w357961.w026558` asserts existence of constants delta>0 and a natural C such that, for infinitely many N, the crossing-equality tensor

\[
D_N(x_0,x_1,x_2,x_3)=\mathbf1_{x_0=x_2}\mathbf1_{x_1=x_3},\qquad x_i\in\{0,\ldots,2^N-1\},
\]

scaled by theta_N=2^{-CN}, cannot be uniformly approximated modulo arbitrary integer-valued tensors to error epsilon_N=2^{-2CN} using at most 2^{delta N} signed dyadic cycle contractions. A contraction chooses p in [0,N], four tables with entries in {-1,0,1}, and a denominator 2^h. Its internal variables a,b have dimension 2^p; c,d have dimension 2^{N-p}; the factors are T0(x0,a,c), T1(x1,a,d), T2(x2,b,d), T3(x3,b,c). The proof endpoint is `w357961.v810778.w423685` in `P/M91195.lean`. Original authors: Alpöge, anonymous collaborator and Claude; the external verification is Sutherland's.

The definitions are inspected from SHA-256-verified original archives. The source is not redistributed in this package. This theorem concerns entrywise approximation modulo integers, with exponentially small signal and error, on infinitely many sizes. It is not automatically a statement about trace distance, Bell fidelity, complete quantum channels or all sufficiently large sizes.

## Finite transfer lemma

Consider L real cycle contractions of the same dimensions, allowing a different p in each term. Suppose every table entry has absolute value at most B>=1. Choose a nonnegative integer r and round every entry towards zero to a multiple of 2^{-r}. Any outer scalar coefficient is first incorporated into a local table and included in the magnitude bound. Both the original and rounded entries have magnitude <=B. Telescoping a product of four factors gives

\[
|a_0a_1a_2a_3-\widetilde a_0\widetilde a_1\widetilde a_2\widetilde a_3|
\le 4B^3 2^{-r}.
\]

Each contraction sums exactly 2^{2N} such products, independently of p. Therefore the sum of L contractions changes pointwise by at most

\[
4L\,2^{2N}B^3\,2^{-r}. \tag{1}
\]

Let s=ceil(log2 B). A rounded entry admits a signed binary expansion using exponents -r,...,s. Use one sign table for each bit position. Multilinearity expands a rounded contraction into at most (r+s+1)^4 signed contractions, each multiplied by 2^e for an integer e. If e<=0 this is exactly an allowed dyadic denominator. If e>0 the entire contribution is integer-valued and can be absorbed into the arbitrary integer correction tensor. Consequently a real-network approximation of error eta yields an upstream signed-network approximation with at most

\[
J\le L(r+s+1)^4
\]

terms and error at most eta plus (1). Zero bit planes may simply be omitted. Negative table values cause no problem: their signs belong in the sign tables. No assumption of positive coefficients is made.

## Asymptotic corollary

Fix kappa>=0. Let delta,C be the upstream constants. For infinitely many N, there is no sum of at most 2^{delta N/2} real cycle contractions with entries bounded by 2^{kappa N} that approximates theta_N D_N, even modulo arbitrary integers, to error epsilon_N/2.

**Proof.** Set

\[
r=\left\lceil(2C+2+3\kappa+\delta/2)N+3\right\rceil,
\qquad s=\lceil\kappa N\rceil.
\]

Equation (1) is at most epsilon_N/2. The signed representation therefore has error at most epsilon_N. Since r+s+1 grows linearly with N,

\[
2^{\delta N/2}(r+s+1)^4\le 2^{\delta N}
\]

for all sufficiently large N. Removing finitely many N from the upstream infinite set leaves an infinite set. The signed representation contradicts the upstream obstruction on those N. QED.

The error is theta_N squared divided by two, hence its ratio to the signal tends to zero exponentially. The upstream witness necessarily has C>=1: with C=0, J=0 and Z=D_N would be an exact allowed representation.

This gives a continuous-coefficient interpretation without pretending that arbitrary magnitude or normalization is harmless. It preserves the exact graph, exponentially small accuracy, and infinitely-often quantifier.

## Why the magnitude hypothesis matters

The modular matrix analogue already fails without size control. For any integer q>=2 and positive integer M,

\[
A_M=\begin{pmatrix}1/q&M\\1/(q^2M)&1/q\end{pmatrix}
\]

has rank one, yet its distance entrywise from I/q modulo integers is at most 1/(q^2M), tending to zero. Large coefficients can hide nontrivial modular information. This example does not by itself disprove every unbounded tensor version; it blocks an unrestricted inference from the magnitude-sensitive matrix argument.

## Relationship to Willy's four-laboratory programme

The current four-laboratory work concerns actual positive normalized quantum states, persistent unknown local frames, equal low-copy Haar averages, and high-versus-low Bell-conversion fidelity for the same states. Those quantifiers differ from the scalar modular cycle approximation here. The real transfer lemma provides a concrete algebraic bridge target: encode a relevant physical protocol or invariant as these bounded cycle contractions with controlled approximation and success normalization. That bridge has not been proved. A drawing with four vertices is insufficient.

The closer immediate connection is to the existing Euclidean tensor-price and resource-network programme. The source's planar tensor monotones, arithmetic comparison and binary-entropy-controlled degree provide additional structure that may strengthen resource monotones. Known entropy or tree-price obstructions alone should not be assumed to reproduce the new arithmetic invariant.

## Reproducible checks and retained limitations

Run `python scripts/dyadic_cycle_transfer.py`. The program uses exact rational arithmetic, compiles signed bit planes, explicitly retains integer contributions, and checks both reconstruction and the uniform rounding bound. It checks all external inputs for two N=1 cases and sampled inputs for N=2,3. The general proof is the algebra above; the finite computation validates implementation conventions.

Unfinished: a Lean proof of the complete compiler; complex coefficient transfer with conjugation conventions; direct protocol-to-cycle compilation; a constant-error or all-large-N strengthening; a comparison with the full OpenAI two-error theorem sufficient to assess novelty.

## Primary sources

- [Original verified archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
- [Exact cycle statement](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M32970.lean).
- [Proof endpoint](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M91195.lean).
- [OpenAI, Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md).
- [Current four-laboratory claim map](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/main/research/four-lab-converse/CLAIM_MAP.md).
