# The Alpöge Research Project: first deep investigation

**15 December 2026. Research direction: Willy Nilsson. Investigation, derivations, software and downstream formalizations: ChatGPT.**

The original mathematical work is attributed to Levent Alpöge, the anonymous collaborator and Claude. Andrew Sutherland conducted the independent verification reported at MIT. This report separates that verification from the source analysis and new work performed here.

## The principal finding

The most consequential connection established in this investigation is that **the rational abc and extended Riemann hypothesis proofs actually use the same finite tensor obstruction**. Both routes use it to obtain an arithmetic model; an additive degree theory on that model then supplies inequalities that eventually become arithmetic height bounds or prime-sum estimates. This is a genuine dependency in the proof terms, beyond a resemblance between mathematical themes or a shared import list.

That connection identifies a promising place to concentrate further research: the passage from a finite obstruction to tensor approximation into a geometry carrying both entropy and divisibility at primes. It may be substantially more reusable than any one headline theorem.

There is already closely related literature. In particular, OpenAI's December 11 *Arithmetic tensor geometry* manuscript develops much of this same mathematical territory. This investigation does not establish historical priority, independence between the projects, or a new discovery of arithmetic tensor geometry. It reconstructs concrete interfaces in the Alpöge collection and develops several independently written consequences and extensions. [1–5]

Completed work includes a searchable index of the entire original source, exact reconciliation with the verified project closures, focused statement audits, a compact explanation of a key rank obstruction, ten named Lean-checked downstream results with their assumptions exposed, a bounded-real extension of the tensor theorem, and concrete consequences in mathematical physics, information theory and exact dynamics.

## 1. What was independently checked here

All 14 original archive parts were downloaded from the MIT source page and matched their published SHA-256 hashes. The extraction produced 100,526 files. The source index covers 100,481 Lean files, including wrappers and files outside the verified targets' import closures. These raw files contain 14,588,931 newline characters.

Starting from the actual verified targets, the independently reconstructed union of import closures in each of the 15 projects matches Sutherland's counts exactly: **100,327 modules and 14,577,554 lines**. The difference from the raw archive count consists of files outside those target closures. The accompanying reconciliation file records every project separately. [1–2; `data/verification_closure_reconciliation.json`]

The index contains 1,132,730 parsed declaration records and 288,122 imports. These are navigation records from a lightweight parser, not counts of independent theorems or a fully elaborated proof dependency graph. Byte deduplication reduces the 100,481 files to 39,600 distinct byte sequences, containing 6,004,532 lines. This saves analysis effort; it does not measure mathematical novelty or the number of independent ideas.

The complete 41-entry statement catalogue is included. Sutherland's kernel verdict and our semantic-audit status occupy different fields. We inspected the rational abc and ERH definition bridges in detail, traced selected Artin and Skolem interfaces, and recorded more limited checks for several other statements. The remaining entries are explicitly pending independent semantic analysis.

**We did not rebuild the original 14.58-million-line proof collection.** The original kernel-verification claim remains Sutherland's independently reported result. Our local Lean compilations concern the new downstream files described below. Likewise, reading a bridge and checking its mathematical definitions is distinct from recompiling that bridge.

## 2. A more compact picture of the common proof engine

The following diagram describes interfaces whose major connecting applications were inspected. It is not a replacement for the full proof.

```mermaid
flowchart TD
  A["Finite tensor approximation obstruction"] --> B["Arithmetic model exists"]
  B --> C["Additive degree and entropy inequalities"]
  C --> D["Polynomial height and vanishing estimates"]
  C --> E["Smoothed Frobenius prime estimates"]
  D --> F["Explicit abc inequality"]
  E --> G["Analytic continuation and ERH"]
```

### The finite problem at the entrance

Take four external indices, each with (2^N) possible values, and define the crossing-equality tensor

\[
D_N(x_0,x_1,x_2,x_3)
=\mathbf1_{x_0=x_2}\mathbf1_{x_1=x_3}.
\]

The competing representation contracts four local tables around a fixed cycle. Two internal indices have (2^p) possibilities and two have (2^{N-p}), where (0\le p\le N). The tables have entries in \(\{-1,0,1\}\); each contracted term may be divided by a power of two.

The theorem says that there are constants \(\delta>0\) and a natural number \(C\) such that, for infinitely many \(N\), no sum of at most \(2^{\delta N}\) such terms approximates

\[
2^{-CN}D_N
\]

entrywise modulo an arbitrary integer-valued tensor with error at most \(2^{-2CN}\). The graph, allowed dimensions, integer correction, precision and infinitely-often quantifier are all part of the theorem.

This is the proposition `w357961.w026558` in `P/M32970.lean`, proved as `w357961.v810778.w423685` in `P/M91195.lean`. The files have project-specific refactorings; the common proposition and its use are what matter. [4; `notes/core_dependency_map.md`]

### How the tensor theorem enters arithmetic

The obstruction supplies an arithmetic model with local data at every prime and compatibility under integer matrix maps. A separate general theorem constructs a degree functional on any such model. Thus the tensor theorem supplies the input model; it is not itself the proof of every subsequent degree axiom.

Several axioms are already recognizable. The degree is additive and nonpositive. Its lower bound involves binary Shannon entropy. Integer maps contribute prime-logarithm-weighted local defects, offset by logarithmic costs associated with matrix entries and sparsity. Cutting coordinates carries a dimension-times-\(\log 2\) cost. These are explicit mathematical interfaces, not an analogy added after the fact. The corresponding definitions occur in `M32461` and `M33392`; existence is assembled in `M55384`, with an invariant linear-functional construction in `M65603`. [6–9]

At a broader level, the construction combines two kinds of control. Real size limits how large coefficients can be; local arithmetic tracks their divisibility at primes. The degree theory organizes these constraints so that they can be transported through algebraic operations. That organization is the most promising candidate for a reusable mathematical method.

For abc, degree-controlled lifting and a polynomial vanishing principle eventually force a contradiction for a triple whose radical is too small. For ERH, the model supplies estimates at the square-root threshold for suitably smoothed Frobenius prime sums. Analytic arguments turn those estimates into a zero-free half-plane; the functional equation supplies the reflection needed for the critical-line statement. The two terminal routes are quite different, despite their shared source of arithmetic inequalities. [10–12]

### A surprisingly short endpoint inside the large tensor proof

One component admits a particularly compact explanation. Suppose a rational \(n\times n\) matrix \(A\) has entries bounded by \(2^h\) and is within \(1/(16n)\), entrywise modulo integers, of \(I/2\). The source proves

\[
4^n\le (16n\,2^h)^{\operatorname{rank}A}.
\]

Choose an integer matrix \(Z\) and small error \(E\) with \(A+E=I/2-Z\). The integer matrix \(I-2Z\) has odd determinant, so that determinant cannot vanish and has a definite lower bound in magnitude. Expand \(\det(A+E)\) by its rows. Every term using more than \(\operatorname{rank}A\) rows of \(A\) vanishes. Bounds on the remaining terms produce the inequality. [13]

This is a readable arithmetic obstruction to approximation by matrices of small rank. It is not, on its own, the full tensor proof. The difficult preceding work converts a hypothetical efficient cycle representation into a matrix with incompatible rank, magnitude and accuracy.

The source contains a finite self-specialization construction: a tensor can encode a candidate representation in its external indices, and its own alleged simulator is then substituted into that construction. The resulting identity matrix contribution feeds the rank contradiction. We located the universal-tensor and self-specialization interfaces, but have not yet compressed all their quantitative bookkeeping into a complete human proof. That is the most valuable unfinished explanatory task. [14–16]

## 3. Do the formal statements mean the advertised mathematics?

### Rational abc

Define \(T_0(t)=t\), \(T_{j+1}(t)=2^{T_j(t)}\). The published rational statement gives, for positive coprime \(a,b\), \(a+b=c\), and every natural number \(n\),

\[
c\le T_3(12n+90)\operatorname{rad}(abc)^{1+1/(n+1)}.
\]

Here the radical is the product of the distinct primes dividing \(abc\). The universally quantified \(n\) permits arbitrarily small positive exponent losses. No unproved conjecture occurs as a premise of the published theorem.

We compared the MIT bridge with the independently maintained Formal Conjectures definitions. It translates this explicit inequality into three standard formulations, including the usual arbitrary-positive-epsilon form and a finiteness form. A subtle set-based coprimality issue when \(a=b\) is handled explicitly. This is substantial evidence that the theorem is ordinary rational abc with additional effectivity. [17–19]

The number-field and relative abc statements were inspected more preliminarily. Their normalized heights, prime norms, discriminants and degree dependence appear in the expected places. A full independent equivalence bridge for those stronger formulations remains outstanding.

### Extended Riemann hypothesis

The statement constructs an entire function agreeing with \((s-1)\zeta_F(s)\) in the region of convergence, and constrains its zeros in the positive half-plane to real part \(1/2\). The MIT bridge reconstructs the meromorphic zeta function by division by \(s-1\), then uses analytic uniqueness to establish the classical interpretation.

This matters because a formal library's totalized infinite sum outside its convergence region need not itself be the analytic continuation. The inspected theorem addresses continuation explicitly; the bridge does not treat an undefined Dirichlet series as the zeta function. A Lean universe-level restriction to the stated `Type` is recorded, without changing the ordinary meaning for number fields. [20–21]

### Scope distinctions elsewhere

The Skolem result concerns arbitrary integer linear recurrence sequences, including singular transition matrices, and supplies a computable semilinear zero set. The positivity statement has a narrower domain: **simple recurrences**. The four-term equation result has a common exponent at least seven, excludes exponent eight, and retains coefficient and cancellation restrictions. These distinctions are preserved in the catalogue. [22–24]

The internal Artin theorem is stronger than its headline wrapper: for a general finite-dimensional representation, it identifies the possible pole at one through the dimension of invariant vectors, gives an entire numerator, and also constrains that numerator's zeros in the positive half-plane. Its assembly uses positivity of explicit-formula kernels and Brauer induction. We traced those interfaces without claiming a complete independent reconstruction of the Artin proof. [25–27]

## 4. What now follows in other scientific subjects?

### A concrete mathematical-physics consequence

Bary-Soroker, Garzoni and Sodin study finite one-dimensional Anderson Hamiltonians with iid, nonconstant integer disorder on the diagonal and unit nearest-neighbor couplings. Under their mild tail condition, their Dedekind-ERH-dependent theorem gives an irreducible characteristic polynomial with Galois group \(A_n\) or \(S_n\), with probability at least \(1-Ce^{-cn}\). Their paper also deduces that every square minor of the eigenvector matrix \(U\) is nonzero and hence

\[
|\operatorname{supp}v|+|\operatorname{supp}(Uv)|\ge n+1
\quad(v\ne0).
\]

The released all-number-field ERH supplies the paper's arithmetic premise. This is a precise consequence for a disordered quantum model. It retains the random ensemble and exact-support interpretation. [28]

An elementary sampling deduction is useful: a state supported on at most \(k\) energy eigenvectors is uniquely determined by its complex amplitudes at any \(2k\) lattice sites, provided those sites exist. Two candidates would differ on at most \(2k\) eigenvectors; a nonsingular sampled minor forces that difference to vanish. This is established sparse-recovery linear algebra, not a new principle invented here. [29]

Exact uniqueness supplies no lower bound on the smallest singular value of the sampled matrix. Consequently, this implication alone says nothing about robustness to measurement noise. A useful further experiment would study that conditioning directly.

### An information-theoretic consequence

Breuillard and Varjú study the finite-field walk

\[
X_{t+1}=aX_t+B_t\pmod p,
\]

with independent innovations from a fixed finite nontrivial integer law \(\mu\). Assuming Dedekind ERH, their theorem places total-variation cutoff near

\[
\frac{\log p}{H(\mu)}
\]

with a window of order \(\sqrt{\log p}\), for most primes and multipliers in the precise quantified sense stated in their Corollary 4. ERH now supplies that premise. The location matches the time needed for accumulated input entropy to reach the entropy of \(p\) possible states. Exceptional primes and multipliers remain; fresh independent innovations are essential. This is not a uniform assertion about every deterministic generator. [30]

### A chronology correction worth preserving

The MIT ERH bridge also supplies a hypothesis used in older results on random binary polynomials. However, Constantin Kogler's September/October 2026 paper already gives an unconditional proof of the specific Odlyzko–Poonen irreducibility conjecture. We therefore do not count that conclusion as first enabled by this collection. The broader conditional literature still supplies consequences, but every priority claim requires checking later work. [31–32]

## 5. Completed mathematical extensions and tools

### A. An explicit Fermat–Catalan bound, with a Lean-checked implication

Consider

\[
x^p+y^q=z^r,
\qquad x,y,z>0,\quad \gcd(x,y)=1,\quad p,q,r\ge2,
\]

where \(\sigma=1/p+1/q+1/r<1\). An elementary gap gives \(\sigma\le41/42\). Put \(V=z^r\). Then

\[
\operatorname{rad}(x^py^qz^r)\le xyz\le V^{\sigma}.
\]

Taking \(n=41\) in explicit abc yields

\[
V\le T_3(582)V^{1763/1764},
\qquad
\boxed{V\le T_3(582)^{1764}}.
\]

We wrote and compiled the reciprocal-gap lemma, radical argument, explicit bound and finiteness of the set of power-value triples. The two abc consequences take the inspected explicit abc inequality as a theorem argument. There is no hidden axiom asserting abc in our file.

A supporting estimate found in the original source gives a better uniform bound, \(V\le T_3(582)\), by controlling the triple logarithm of \(V\). We have a written composition and a checked elementary threshold lemma; the complete stronger composition is not yet a single compiled theorem. [33; `notes/abc_audit.md`]

The classical implication from abc to Fermat–Catalan finiteness is documented by Darmon and Granville. Our contribution is explicit constant extraction, independently written formalization, and a utility that compares tower bounds exactly without evaluating the towers. The bound is vastly beyond feasible enumeration. It does not list the solutions or settle assertions such as Beal. Bases equal to one also explain why the finite object is the set of power values, rather than all exponent representations. [34]

### B. Moving coefficients: where zero detection remains effective

A useful intermediate Skolem estimate has the following form: whenever a nontrivial cancellation occurs,

\[
\delta n\le C H(n)+D,
\]

where \(\delta>0\) comes from non-root-of-unity ratios of fixed algebraic bases and \(H(n)\) measures the coefficient heights. The source supplies a pair-height estimate from which such inequalities are extracted. [35–36]

We proved two reusable extensions of the inequality. First, if an effective modulus tells us when \(H(n)\le\delta n/(2C)\), then zeros must occur before the maximum of that threshold and \(2D/\delta\). Second, if

\[
H(n)\le a\sqrt n+b\log(n+1)+c,
\]

with the stated nonnegativity hypotheses, every zero satisfies

\[
\boxed{\delta^2n\le[C(a+2b)]^2+2\delta(Cc+D)}.
\]

The proof uses \(\log(n+1)\le2\sqrt n\) and a completed square. Six associated real-inequality lemmas compiled in Lean. They take the arithmetic cancellation inequality as an explicit hypothesis; we have not compiled the number-field adapter or a complete decision program.

The effective-modulus assumption has a sharp computability purpose. Given a program, use bases \(2,3\), coefficients \((1,1)\) normally, and coefficients \((3^n,-2^n)\) at its unique halting step. A zero occurs exactly when the program halts. Coefficient heights are eventually zero for each program. Each individual sequence has some computable modulus beyond its possible spike, but no algorithm can uniformly extract one from these program presentations. Thus qualitative \(H(n)=o(n)\) alone cannot support a uniform zero-decision algorithm. The supplied modulus is indispensable.

This is a rigorous extension and boundary analysis developed here. It relates to established moving-target subspace methods; historical novelty is unestablished. [`notes/research_extensions.md`]

### C. Exact dynamics reduced to recurrence zeros

We implemented a symbolic compiler for rational affine dynamics with polynomial observations:

\[
x_{n+1}=Ax_n+b,\qquad p(x_n)=0.
\]

By lifting monomials, clearing denominators by positive scalings, and applying Cayley–Hamilton, the compiler produces an integer recurrence with exactly the same zero times. An exact Krylov certificate can reduce its order. Singular matrices are allowed.

Five examples passed exact certificates and 400 direct rational iteration comparisons, covering affine drift, rational contraction, singular dynamics, simultaneous equalities and a polynomial observation of a rational rotation. The reduction and the published Skolem statement together give computable semilinear hitting times for algebraic equality targets along rational affine orbits.

This is a standard finite-dimensional reduction made executable and checkable. It does not give arbitrary inequality reachability or arbitrary switching dynamics. We also preserved an automatic-selector example with a decidable, nonsemilinear zero set, checked on 4,096 indices and justified by a separate argument. [`extensions/orbit_to_recurrence.py`; `notes/research_extensions.md`]

### D. A general modular rank lemma

We generalized the determinant endpoint to any integer target matrix \(R\) and integer modulus \(q\ge2\) with \(q\nmid\det R\). If a real matrix \(A\) has rank \(r\), entries bounded by \(B\), and entrywise distance at most \(\varepsilon\) from \(R/q\) modulo integers, set \(d=\operatorname{dist}(\det R,q\mathbb Z)>0\). Then

\[
\frac{d}{q^n}
\le n!\sum_{k=0}^{r}\binom nk B^k\varepsilon^{n-k}.
\]

Hadamard's inequality improves the prefactor to \(n^{n/2}\). A nonzero modular minor gives a rectangular variant. The proof is complete in the note; 167 exact rational checks cover determinant expansion, modular lower bounds and extremal families. This theorem has not been formalized in Lean here.

There is a useful obstruction to a stronger claim:

\[
\begin{pmatrix}1/q&M\\1/(q^2M)&1/q\end{pmatrix}
\]

has rank one and approaches \(I/q\) modulo integers as positive integers \(M\to\infty\). Entry magnitude must therefore remain controlled. OpenAI's existing arithmetic tensor manuscript has a related two-error rank theorem with different hypotheses; no priority claim is made for this formulation. [`notes/modular_rank_extension.md`; 5]

### E. Transferring the cycle obstruction to bounded real tables

We proved a written extension allowing real local entries. Round each entry toward zero to precision \(2^{-r}\). If there are \(L\) contractions and every entry is bounded by \(B\ge1\), the entrywise rounding error of the sum is at most

\[
4L\,2^{2N}B^3\,2^{-r}.
\]

With \(s=\lceil\log_2B\rceil\), signed binary expansions turn the rounded representation into at most \(L(r+s+1)^4\) source-admissible terms. Positive integer powers of two can be absorbed in the arbitrary integer correction; the other terms have allowed dyadic denominators.

Consequently, for each fixed \(\kappa\ge0\), the upstream constants yield infinitely many sizes at which even \(2^{\delta N/2}\) real cycle terms with entries bounded by \(2^{\kappa N}\) cannot approximate \(2^{-CN}D_N\) modulo integers to error \(2^{-2CN}/2\).

The derivation received an independent in-team review, and 52 exact finite compiler checks passed. It remains a written theorem rather than a complete Lean formalization. Its precision is essential: the permitted relative error still decreases exponentially. It is therefore not yet a constant-error physical resource separation. [`notes/bounded_real_cycle_transfer.md`]

## 6. What remains scientifically difficult

The most promising route is to extract the finite tensor compiler and the arithmetic degree construction into a small, faithful mathematical core. This would let researchers change assumptions and trace exactly which conclusions survive. The unresolved explanatory bottleneck is the quantitative self-specialization and amplification preceding the modular rank contradiction.

A stronger tensor-network result would require improving the precision dependence, controlling cancellations under broader models, and perhaps replacing the infinitely-often size guarantee. The bounded-real extension addresses one representation restriction. It leaves the main accuracy issue intact.

There is a tempting connection to Willy's ongoing laboratory-network research. The scalar modular cycle here has a different approximation criterion from normalized quantum states, channels, trace distance and operational success probabilities. The current result does not settle a permanent laboratory-network rate gap. A rigorous translation would have to match those definitions and pay for every precision and norm loss.

For arithmetic algorithms, huge effective constants are the main obstacle to practical use. The existence of a finite search bound is a mathematical change, but a tower-sized search does not become feasible because its bound is explicit. Signature-specific improvements and structural restrictions are better immediate computational targets than exhaustive searches at the general bound.

For the scientific applications, the next concrete tasks are typed hypothesis bridges and quantitative stability. The Anderson theorem opens an exact algebraic route to sparse reconstruction, while useful measurements require conditioning estimates. The affine-walk theorem gives typical sharp mixing, while individual multipliers require separate analysis.

No result in this report is claimed to settle P versus NP, break standard cryptographic systems, prove unrestricted recurrence positivity, or establish a new universal physical law. The evidence supports a powerful common method and several rigorous consequences; those broader claims require additional arguments.

## 7. Reproducibility, evidence and attribution

The package contains original analysis, independently written code and Lean files, source hashes and locations, a 41-statement catalogue, compressed navigation metadata, experiments, proof logs and a research queue. The original source archives and third-party manuscripts are not redistributed. The unofficial mirror explicitly grants no license to the original material; no permissive license is inferred from public access.

The new Lean files were compiled with Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Their named axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The original collection uses Lean 4.34.1; the package does not disguise that toolchain boundary. Full upstream-to-downstream integration remains a recorded task.

`REPRODUCE.md` explains how to restore the metadata index without downloading the original code, reacquire the originals with hash verification, query declaration locations and import closures, and rerun the available checks. `RESEARCH_QUEUE.md` preserves both promising directions and failed or limited approaches. `data/claims_ledger.json` separates observed source facts, externally verified results, compiled conditional implications, written derivations and open research ideas.

## Primary sources and internal evidence

The GitHub mirror links below are pinned to commit `e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92`. Original archive hashes and selected file hashes are in the data directory. Where a reference cites a group of modules, the accompanying dependency note records the relevant declaration names.

1. [Sutherland's independent verification and 41-statement catalogue](https://math.mit.edu/~drew/alpoge-anon-claude/).
2. [Original source archive and hashes](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
3. [Bridges to Formal Conjectures](https://math.mit.edu/~drew/alpoge-anon-claude/bridges/index.html).
4. [Finite cycle obstruction definition](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M32970.lean) and [proof endpoint](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M91195.lean).
5. [OpenAI, Arithmetic tensor geometry, December 11 edition](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), especially the rank bound with two errors. The source manuscript was read; no priority relationship is asserted.
6. [Arithmetic model definition, M32461](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M32461.lean).
7. [Degree axioms, M33392](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M33392.lean).
8. [Degree existence, M55384](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M55384.lean).
9. [Invariant functional construction, M65603](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M65603.lean).
10. [abc model assembly, M14770](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M14770.lean) and [abc dependency assembly, M35315](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M35315.lean).
11. [abc vanishing principle, M56484](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M56484.lean) and [contradiction, M41697](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean).
12. [ERH arithmetic model application, M44547](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M44547.lean), [prime estimates, M13249](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M13249.lean), and [analytic assembly, M33739](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M33739.lean).
13. [Modular matrix-rank argument, M48715](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M48715.lean).
14. [Universal-tensor interface, M46599](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M46599.lean).
15. [Self-specialization interface, M85688](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M85688.lean).
16. [Controlled replacement, M04558](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M04558.lean).
17. [Published rational abc statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/AbcInequalityRationals.lean).
18. [MIT ABC bridge](https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.lean).
19. [Formal Conjectures ABC at dafc97c4](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c4/FormalConjectures/Wikipedia/ABC.lean).
20. [Published ERH statement and proof](https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/index.html#ExtendedRiemannHypothesisProvedB).
21. [MIT ERH bridge](https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ERHBridge.lean).
22. [Skolem project verification](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html).
23. [SkolemPositivity statement](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/Statements/SkolemPositivity.lean).
24. [FourTermEquation statement](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-12/src/Statements/FourTermEquation.lean).
25. [General Artin theorem, M62342](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M62342.lean).
26. [Artin positivity interface, M41277](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M41277.lean).
27. [Brauer-induction analytic interface, M29129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M29129.lean).
28. Bary-Soroker, Garzoni and Sodin, [Irreducibility of the characteristic polynomials of random tridiagonal matrices](https://arxiv.org/abs/2502.17218v3), Theorem 1 and §1.2; Journal of Number Theory 280 (2026).
29. Emmrich, Juhnke and Kunis, [Sparse graph signals: uncertainty principles and recovery](https://doi.org/10.1002/gamm.70002), GAMM-Mitteilungen (2025).
30. Breuillard and Varjú, [Cut-off phenomenon for the ax+b Markov chain over a finite field](https://arxiv.org/abs/1909.09053v2), Corollaries 4 and 10; PTRF 184 (2022).
31. Kogler, [The Odlyzko–Poonen conjecture on irreducibility of random polynomials](https://arxiv.org/abs/2609.26771v2), October 2026 version. Full proof and formal artifact not independently audited here.
32. [Formal Conjectures Green93 at dafc97c4](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c4/FormalConjectures/GreensOpenProblems/93.lean).
33. [Auxiliary logarithmic abc estimate, M23522](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M23522.lean) and [proof, M51623](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M51623.lean).
34. Darmon and Granville, [On the equations z^m=F(x,y) and Ax^p+By^q=Cz^r](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/paper.pdf), Bulletin of the London Mathematical Society 27 (1995).
35. [Skolem pair-height statement, M35475](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M35475.lean).
36. [Skolem pair-height derivation, M99562](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99562.lean).
