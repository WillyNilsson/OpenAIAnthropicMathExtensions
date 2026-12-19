# What must a quantum memory preserve?

| Question | Written argument | Replay |
|---|---|---|
| Can the same binary decisions hide opposite quantum and total storage costs? | [Two states and the cost of quantum memory](binary.pdf) · 21 pages · [TeX](binary.tex) | [Exact checks](binary_check.py) · [Scope](binary-admission.json) |
| Can we locate every change in exact recovery, and can small tests miss a reversal of memory costs? | [Recurrence zeros and exact quantum memory](dynamics.pdf) · 30 pages · [TeX](dynamics.tex) | [Checks](dynamics_check.py) · [Solver](recurrence.py) · [Scope](dynamics-admission.json) |
| Can changing the observed sites recover a hidden message, and what memory does the experiment require? | [Copies, missing qubits and changing frames](access.pdf) · 55 pages · [TeX](access.tex) | [Exact checks](access_check.py) · [Scope](access-admission.json) |
| How many copies are needed to distinguish two known shallow quantum circuits under hidden local frames? | [Hidden phases in shallow quantum circuits](shallow.pdf) · 50 pages · [TeX](shallow.tex) | [Exact checks](shallow_check.py) · [Scope](shallow-admission.json) |
| Can learning a hidden phase predict what it costs to store the source? | [Blind compression at the entropy boundary](boundary.pdf) · 48 pages · [TeX](boundary.tex) | [Exact checks](boundary_check.py) · [Scope](boundary-admission.json) |
| When does a hidden phase become readable, and what must be stored? | [Hidden phases and quantum memory](frames.pdf) · 55 pages · [TeX](frames.tex) | [Exact checks](frames_check.py) · [Scope](frames-admission.json) |
| What does it cost to retain a whole sample at a given accuracy? | [Quantum and classical memory for identical copies](memory.pdf) · 49 pages · [TeX](memory.tex) | [Exact checks](memory_check.py) · [Scope](memory-admission.json) |
| When can a classical record replace the observation? | [When does a classical record suffice?](limit.pdf) · 39 pages · [TeX](limit.tex) | [Exact checks](limit_check.py) · [Scope](limit-admission.json) |

Willy Nilsson directs this research. ChatGPT/Codex developed the mathematical arguments, manuscripts and replay code. The independent ChatGPT research team under his direction in Crackpot Lab 002–006 supplied the binary word and noisy cycle models, the idea of using integer count differences to hide phases, and several of the questions. Claude Fable 5.2 and GPT-6.3 Astra contributed specific ideas and critical readings as credited in the notes. The size-eight example has a separate Lean proof. All eight notes contain written arguments and finite checks. Human peer review, full certification of the manuscripts and priority remain open.

The supervisor has accepted the [four-note checkpoint](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/69900e79af447ae0e998c3df976bd1efb4a3afad) for written-source integration. Its [bounded independent AI reading](../supervision/2026-12-14-publication-followthrough/latest-memory-review/REVIEW.md) concentrated on the assisted compression boundary and the seven-mode example. This continuation adds four studies and extends the earlier notes. It requires its own scientific assessment.

## Two states that look equally useful can require different memories

[Theorem 1](binary.pdf#page=2) compares two designs of a binary source on $N$ qubits. Every real linear combination of the two states has the same spectrum across designs. We can also impose equality for matrix coefficients through any prescribed fixed size. Nevertheless the quantum memory cost is larger for one design, and the total memory cost larger for the other. Both gaps can exceed $\alpha N$ for any fixed $0<\alpha<1/12$, with a sufficiently small fixed trace error depending on the construction.

The two settings use different information. For storage, the basis is known and the label is hidden. To identify the device, the observer can request either label but the output basis is unknown and held fixed. The first detectable difference is at order $N$. A reliable decision costs order $4^N$ preparations even with adaptive label choices and collective measurements.

- **Where the two generators are hidden.** [The exterior space](binary.pdf#page=5) makes low-dimensional pencils insensitive to the choice of group. The [binary tests taken together](binary.pdf#page=7) recover the generating operators. Expansion controls approximate recovery. The [two cost bounds](binary.pdf#page=10) count the sizes of irreducible representations with and without classical storage.
- **Which decision criterion matters.** [Section 5](binary.pdf#page=11) treats every guessing game with quantum side information, with no bound on side dimension or the number of guesses. The largest additive gap tends to zero. Games with success of order $D^{-2}$ can still show a fixed relative gap in dimension $D=2^N$. This uses the normalization distinction in [Jenčová’s theorem](https://arxiv.org/abs/1512.07016).
- **What it takes to notice.** [Section 6](binary.pdf#page=14) gives a noncommuting comparison by exchanging two blocks. It builds on the [observation project’s complex power sums](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/observation.tex). The temporary complex matrices enter the proof only.
- **A short independent matrix problem.** [Section 7](binary.pdf#page=17) addresses [Lawrence’s size question on page 1123](https://files.ele-math.com/articles/oam-13-74.pdf#page=33). An explicit complex Hermitian pair of order eight generates the full matrix algebra, but every size-two Hermitian probe gives a square determinant. We give an argument for minimality and a size-three test with 24 distinct nonzero eigenvalues. The real symmetric construction for general probe size $h$ has order $2(1+2(h+2)2^{h+1})$ and requires a probe larger than $h$ for a simple eigenvalue. The question is separate from the existing theorem that some finite size always works.

**What Lean checked.** [The proof of the order-eight construction](Extensions/BinaryPencil.lean) gives two Hermitian matrices that generate the full complex algebra. It proves a polynomial square with **eight independent variables** for the test matrices, covering all two-by-two choices. The [nine named theorems](pencil_audit.py) have only standard dependencies. Strict compilation and fresh kernel replay passed locally with Lean 4.33.1 using the repository’s locked mathlib revision. The isolated [workflow](../../.github/workflows/quantum-memory.yml) also runs the proof and replay. The smaller-size exclusion and the unbounded family are written arguments. The [finite checks](binary_check.py) include a size-three test and a symbolic expansion of the size-two determinant in reduced coordinates.

To replay from the repository root with its locked dependencies and mathlib cache, run

~~~sh
mkdir -p build/binary-lean/Extensions
lake env lean -DautoImplicit=false -DwarningAsError=true -R research/quantum-memory -o build/binary-lean/Extensions/BinaryPencil.olean research/quantum-memory/Extensions/BinaryPencil.lean
lake env bash -c 'export LEAN_PATH="$PWD/build/binary-lean:${LEAN_PATH:-}"; leanchecker --fresh -v Extensions.BinaryPencil'
~~~

The highest-value open checks here are the lower-size exclusion, the independent proof of the memory comparison and the uniformity over guessing games. The upper construction already has its own replay.

## From a recurrence to all changes of the memory

Start with the [75-qubit example](dynamics.pdf#page=29). One family needs **24 qubits** with unrestricted classical storage and the other needs **30**. Charge for the entire memory instead, and their costs are **51 and 45 total bits**. These are exact costs. The calculation uses finite fields and binary ranks. It needs no array with $2^{75}$ rows.

[Theorem 9](dynamics.pdf#page=15) gives the asymptotic construction. The two families agree up to a common unitary on every list of at most $N/128$ labels on $N$ qubits. The unitary may depend on the list. Both cost gaps exceed $N/32$ at sufficiently small **fixed** trace error. The states are separable and full rank. The long Pauli strings are important. [Propositions 12 and 14](dynamics.pdf#page=21) treat directed comparison and a separate two-body realization. The latter has a total storage gap.

[Theorem 16](dynamics.pdf#page=23) lets a strictly positive rational Markov chain control both gaps. Exact coincidence occurs at precisely the zeros of any given integer recurrence. Away from the zeros, the guaranteed tolerance scales with the amplitude of the clock. [Theorem 17](dynamics.pdf#page=24) embeds the Positivity problem in fixed-error tests, even with six qubit states. The general Skolem theorem alone cannot decide arbitrary signs.

In the other direction, [Theorem 2](dynamics.pdf#page=2) computes all exact memory profiles and reversible equivalence times for rational linear evolutions. The proof uses the [two trace systems](dynamics.pdf#page=12) and polynomial zero tests. [Theorem 8](dynamics.pdf#page=14) gives a polynomial-time case with variable output dimension and one rational geometric scale, independently of the recent arithmetic results.

### What comes from the new Lean release

Levent Alpöge, an anonymous collaborator and Claude supplied the arithmetic results. [MIT reports the checks](https://math.mit.edu/~drew/alpoge-anon-claude/). They apply to the released Lean statements. Our bit complexity and physical interpretations are new **written arguments**, subject to review.

- In project 03, [M44426](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean) already distinguishes a zero with some nonvanishing coefficient value. [M15024](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean) supplies the uniform bound. Evaluate the coefficients first and use the degree-zero instance. Isolate simultaneous polynomial zeros separately. For example, the degree-40 test recovers an isolated index $2^{240}+37$ without expanding the sequence there.
- [Theorem 1](dynamics.pdf#page=1) uses the [explicit subspace input](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/EffectiveSubspace.lean) for a deterministic fixed-parameter bit algorithm for the entire zero set. The parameter counts distinct nonzero roots. Multiplicities can grow. The bound is double exponential in $O(q \log(q+1))$ and polynomial in input length.
- [Theorem 4](dynamics.pdf#page=8) adds the [Dedekind zeta input](https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/logs/ExtendedRiemannHypothesis.lean) and uses the [Bacik–Ouaknine–Worrell strategy](https://arxiv.org/abs/2507.11234). A prime with complete splitting gives a uniform short period even with repeated factors. This gives a singly exponential deterministic candidate computation and a one-sided randomized full list.
- The [program](recurrence.py) returns explicit unknowns if the practical certificates run out. [Section 10](dynamics.pdf#page=25) distinguishes a bounded search from a proof for all times. All seven public benchmarks were settled through $2^{128}$ using 17 candidates. The new hard order-six input has at most one zero, at least $2^{4092}$ if it exists. Its unbounded answer remains unresolved here.

For a reproducible input from this directory run

~~~sh
echo '{"lag":[2,-1],"initial":[-8,-7]}' | python3 -I -S -B recurrence.py
python3 -I -S -B dynamics_check.py
~~~

The formalization handoff starts with the rational trace-power basis in Section 3, the finite lifting budget in Section 4 and the sign correlation argument in Section 7. The field normalizations and the separation between published statements and internal lemmas are recorded in Sections 2 and 11. The repository's Lean build does not import the large external proof archive.

## A message can become readable at the same time that storage becomes expensive

Start with [Theorem 21](access.pdf#page=37). An observer receives repeated preparations of a quantum state. Each qubit has its own unknown basis that persists across all copies. A classical message is encoded in the phases of a superposition on a known list of binary words. Every message has **the same Schmidt spectrum on every cut**. Reading one message and retaining the whole experiment place different demands on memory.

For the specified family there are $m$ ordinary words, with $m$ of order $N\ln N$, and one extra word of mass $1/4$. Use $k$ comparable to $m$, ideal preparation and full access. Let

$$
H=m\,H_{\rm nats}\big(\mathrm{Poisson}(3k/(4m))\big),\qquad
J=\tfrac N2\ln(3\pi e k/8)-N^2/(4m).
$$

| Position | How much can be read? | What must a blind memory retain? |
|---|---|---|
| $H-J\le-\delta N/\ln N$ | Even the two orthogonal inputs give asymptotically identical observations. | One fixed reconstructed state suffices. |
| $H-J\ge\delta N/\ln N$ | An appropriate code carries $H-J+o(N/\ln N)$ nats with vanishing error. | The quantum register needs log dimension $H-J+o(N/\ln N)$ even if classical storage is free. The two registers together need log dimension $H+o(N/\ln N)$. |

Here $\delta$ is any fixed positive constant. The total storage law in the smaller window $\lvert H-J\rvert=o(N/\ln N)$ is open. The memory has to restore the state averaged over the unknown bases for **every** phase list. It does not have to restore a purification. Once a particular classical message has been decoded, it can of course be stored classically.

The extra $J$ comes from the record of how many ones occurred at each physical site. This record has the same distribution for every message. The proof shows that a successful decoder must still reproduce a compatible record. The most important checks are the [same-sample recovery of the diagonal phase experiment](access.pdf#page=38), the [conditional histogram estimate](access.pdf#page=40) and the [two separate dimension bounds](access.pdf#page=51). In particular, check the use of several conditionally independent histograms as their number grows slowly with $N$. The full-access argument uses a different experiment from the independent-label source coding in [boundary.pdf](boundary.pdf).

The [previous checkpoint](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/cdafe2669a5ae0cdd17194f0d19ae9c12a22aa11/research/quantum-memory/access.pdf#page=37) used order $N$ margins. An Astra reading suggested averaging the empirical covariance fluctuations. The revised argument also tests a second quadratic statistic of the word matrix. This yields the $-N^2/(4m)$ term in $J$. Check [the residual projection and the perturbed Fourier integral](access.pdf#page=43) independently. The [finer decision location](access.pdf#page=38) uses an implicit root. The coarser explicit expansion alone cannot give that precision.

## Every binary comparison can agree while total storage changes

[Theorem 20 in the phase note](frames.pdf#page=44) uses $n$ product qubits and a visible random flag. It gives two experiments with $2n+1$ possible labels. Any two-label experiment can be simulated perfectly by the other. On any list of $r=o(n)$ alternatives, simulation error vanishes uniformly in the length of the product words offered as alternatives.

For a fixed number $k$ of independent repetitions of the same unknown label, one design can be stored in $O_k(\log n)$ total bits. The other needs $n$ times the bit entropy of a fair binomial count of $k$ tosses, up to $o(n)$. This gives $n+o(n)$ bits at one copy and $1.5n+o(n)$ at two copies. Yet on **any sequence of copy counts tending to infinity**, decoding the label and storing just that classical label suffices for asymptotically faithful recovery. This last assertion uses a vanishing-error limit. Exact recovery has a different cost.

[Proposition 21](frames.pdf#page=46) reduces an optimal phase simulation to a classical comparison with mixtures of translations. [Theorem 24 and Corollary 25](frames.pdf#page=50) show how conditional means of sign counts govern asymptotic simulation, including a realization of convex order while binary comparisons remain perfectly interchangeable. The flag in this model is supplied explicitly. It differs from the unknown physical axes in the binary word construction.

## How access, copies and time trade off

- The [two-excitation ring](access.pdf#page=3) has $N=2L$ qubits with $L$ odd. Every fixed pair gives identical observations forever. With a changing pair, the first nonzero signal needs exactly $L+1$ copies. Keeping $h$ sites at a time gives reliable cost of order $N^3/h$ without noise and $N^4/h^2$ at fixed retention strictly between zero and one. For example, observing sites two apart around a ten-site ring gives an explicit six-copy test.
- The [common-clock theorem](access.pdf#page=10) compares hidden and announced geometric renewals in a model where all frames refresh together. Random rotations at deliberately chosen boundaries allow one to invert the averaging on signed test values. The proof gives a polynomial-resource criterion from the stable advantage as a function of sample size. It also explains why two source families have different logarithmic factors in the required lifetimes.
- On the [binary word family](access.pdf#page=12), permanently omitting just $\log_2(m^2/N)+O(1)$ sites can erase every distinction, even at unlimited copy number. Changing which sites are missing permits reliable observation down to near half access. [Theorem 9](access.pdf#page=12) gives the intermediate decision costs, including the advantage of choosing rare regions.
- Near half access let $c$ be the limiting expected number of accessible pairs of ordinary words divided by $N$. A pair is accessible when its words differ only on sites that can be retained together. For $c<1$ the sign stays hidden even with unlimited changing regions. For $1<c<\infty$ the [first and reliable sample exponents](access.pdf#page=13) are $1+1/(2(c-1))$ and $2+1/(c-1)$. At $c=2$ these are $3/2$ and $3$. [Theorem 17 and Corollary 18](access.pdf#page=31) describe the small intervening advantage and the cost of a finite frame lifetime. [Theorem 20](access.pdf#page=35) gives the message rate and a strong converse at this access.
- These sampling and coding statements on binary words use ideal preparation. [Theorem 19](access.pdf#page=32) gives a separate exponential sample law in fixed nontrivial noise. Positive retention preserves the first nonzero order, which can say very little about reliability.

The [finite controls](access_check.py) include a fresh contraction of the independent team's six-qubit example from round 003, obtaining $1/32$ and $3/128$. Other checks include 2,464 sectors for feedback with a quantum memory, 714 classes of string pairs for the spin formula and 1,020 basis functions for the renewal inverse. These checks do not prove the random-matrix estimates. For formalization, the common-clock identity and the two finite displacement tests in the memory converse can be checked separately from the asymptotic probability work.

## How much can a shallow circuit hide?

[Theorem 1](shallow.pdf#page=2) and [Theorem 16](shallow.pdf#page=26) consider two known bounded-depth circuits with bounded gate arity, constant separation under all choices of local bases and fixed positive depolarizing retention. The worst first order is $\Theta(\sqrt{N/\ln N})$ and the worst reliable decision cost is $\Theta(N)$. Both can be attained by the same orthogonal pair with matching spectra on every subsystem and a uniform entanglement gap on every nontrivial pure cut.

- A [fixed-gate construction on a line](shallow.pdf#page=6) has $6m+3$ qubits per chain. A three-by-three record and adjacent weights force count changes of $3,6,12,\ldots$. The first distinction requires exactly $K=3\cdot2^{m-1}$ copies. The [oriented permutation](shallow.pdf#page=9) has signal magnitude $\lambda^{4K+1}6^{3-2K}$. One chain needs order $K^2$ copies for fixed confidence and its two orbits approach one another. Linking $K^2$ chains gives fixed separation and decision cost of order $N/(\ln N)^2$.
- The [linear example](shallow.pdf#page=15) uses one sparse binary code, a spreading map and size-dependent amplitudes. The [weighted binary formula](shallow.pdf#page=17) controls the continuous angular optimization. With a fixed finite gate and input alphabet and nonzero site polarizations, the [sharp worst decision order](shallow.pdf#page=37) is $N/\ln N$ for unrestricted wiring.
- [Two layers](shallow.pdf#page=39) of fixed but potentially large arity suffice. [One disjoint layer](shallow.pdf#page=42) has a power saving at each fixed arity. With two-qubit gates the [one-layer worst order](shallow.pdf#page=44) at fixed separation is $\sqrt N$.
- The first-order upper bound uses a [reverse Minkowski estimate](shallow.pdf#page=20), [rotation transports](shallow.pdf#page=26) and a half-integral packing of conflicting walks. The separate [phase-list theorem](shallow.pdf#page=34) shows that a lattice covering radius governs the worst cost of resolving finite choices. A Walsh transform gives an obstruction even when unit-size vectors generate the continuous relations.
- [Learning an unknown state](shallow.pdf#page=46) has a different cost from deciding between two known circuits. The [local comparison lemma](shallow.pdf#page=3) enters both problems.

The [shallow replay](shallow_check.py) checks 66,660 supported words, every cut of a 15-qubit example, 12 direct noisy permutation contractions and 10,935 signed graph cases among its finite controls. [Theorem 5](shallow.pdf#page=6) on the first distinguishing permutation and [Lemma 20](shallow.pdf#page=34) on parity and the covering radius are self-contained formalization targets.

## Reading history

Astra’s [phase and boundary reading](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/3a8bbff0b78369b7c921101bb18e40f25fb99369) concerned an earlier revision. It prompted a correction to the scope of the block-matrix tests and a clarification of the classical data in the list code. Fable's focused readings of the later research suggested removing a second code, the continuous-to-binary comparison, a question about finite phase choices and the use of Dicke shifts between symmetric weight vectors. The returned rotation critique was partial. Astra subsequently read selected claims on the [first six-note checkpoint](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/3583012cdf82fc91d53cde40a3d67d15aace581b). We made the preliminary pole condition explicit in the ring measurement estimates, corrected the discard of appended qubits in the shallow preparation proof, and made both the fallback choices and the path degree count explicit. Astra then read the [refined occupation proof and the sign-count comparison](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/c2bdc636554a7d295dfc372db1ea7a45cd80bcb2). It identified a missing factor $1/m$ in the middle projection expression in access Lemma 25. This display is corrected here, the residual estimate already used that scale, and 528 exact Gram–Schmidt checks exercise the normalization. The rounding assumption is repeated next to the finer threshold. No model reading covers all eight manuscripts.

## A phase one can learn without learning the cost of storage

Start with [the seven-mode example](boundary.pdf#page=44). Its eleven pure preparations form a connected family. There are two designs. In each design an observer can choose preparation labels and try to learn an unknown phase despite independent local frames that persist across requests. A different task gives a blind encoder a long sequence of independently chosen states, with a referee keeping the hidden labels. Its target is global squared fidelity with that referee.

[Theorem 24](boundary.pdf#page=44) gives two designs that coincide at zero phase and have **the same mean density at every phase**. With the design known, every adaptive phase-comparison protocol can be simulated on the other design with the same number of requests and vanishing trace error. Nevertheless, at phase $\pi/2$ and the same assisted message budget, the optimal storage fidelity tends to one for one design and zero for the other. The budget saves more than $\sqrt n$ and less than $\sqrt n\log n$ by diverging factors. The observer may replace queries in the simulation. The two lists can be distinguished if the task is to identify the design.

[Theorems 19–21](boundary.pdf#page=33) give a more quantitative result on a single chain.

- Every sublist of fewer than $d$ distinct labels is identical up to a common product of local unitaries for the two phase choices. There are $d+1$ labels. The same unitary works for all repetitions on the sublist. A cyclic trace of length $d$ first detects the phase. Reliable comparison at fixed angle needs order $d^2$ preparations, even with adaptive choice of the next label. Single-site measurements attain this order at fixed positive retention.
- The two calibrated sources have equal means, first-order costs and exact storage dimensions. For $n\ge d^6$ and $d\to\infty$, saving $\sqrt{nd}$ classical-equivalent bits separates the optimal fidelities by a gap tending to one. [Page 36](boundary.pdf#page=36) gives a realization with only a sublinear supply of entangled pairs when the transmitted message is quantum.
- At fixed $d$ a closing angle of order $n^{-1/4}$ changes the fidelity by a constant at the wider critical scale. In the ideal comparison problem it takes order $\sqrt n$ requests to see that change. [Theorem 22 and Corollary 23](boundary.pdf#page=41) reduce all adaptive comparisons on a class of networks to identical qubits with an unknown choice of phase root and derive the exact relation between the two optimal errors for the chain. The seven-mode example explains the failure of a universal prediction.

### What distinguishes these designs

[Theorems 10 and 11](boundary.pdf#page=21) treat any fixed finite signal with any inaccessible quantum reference under unlimited prior entanglement. Remove exact redundancy first. Solve the one-copy linear system asking which signal matrices preserve the support of the joint density. A solution beyond block scalars gives a $\sqrt n\log n$ transition with a coefficient from a symmetric logarithmic derivative. Otherwise positive information variance gives a squared Gaussian distribution function on the $\sqrt n$ scale. Flat information gives steps on the $\log n$ scale away from integer offsets. [Proposition 14](boundary.pdf#page=26) gives simultaneous spectral bounds in the second case. [Corollary 16](boundary.pdf#page=30) controls a finite prior budget in the first case.

For a connected family of pure signals, [Proposition 18](boundary.pdf#page=32) asks whether every label is joined to every other by a chain of minimal linear dependencies. This gives a finite handoff to the formalization specialist. Prove the equivalence of the ray endomorphism space and functions constant on these components, then check the seven-mode witness including its connector. The gap between this algebraic statement and the asymptotic coding theorems remains a separate obligation. The current formalization assignment is unchanged.

## Hidden phases and quantum memory

A group of possible states may have a common classical sector label, with a different pure state left inside the sector. [Theorem 1](frames.pdf#page=2) gives the exact quantum size by connecting alternatives with nonzero overlap within each sector and taking the largest dimension of any connected span. The converse allows the recovery channel to redistribute sector probabilities. [Theorem 2](frames.pdf#page=5) gives a quantitative criterion on $K+1$ alternatives for arbitrary diagonal phase families of bounded relation rank. The observation can retain a genuine quantum component even after averaging an unknown frame.

[Theorem 5](frames.pdf#page=11) gives two families with matching pure-state cut spectra across all the specified parties, calibrated Gram matrices, two-copy pairwise root fidelities and many ordered product traces. Both first differ internally after two preparations with fixed diagonal frames. Exact recovery in each costs half a qubit per coordinate up to rounding. At vanishing error one admits sublinear quantum storage, while the other needs **0.0196 qubits per coordinate**. This is a distinction between the two whole families. Their averaged density matrices have not been asserted equal.

### Reading a noisy ring

The original ChatGPT research team under Willy Nilsson’s direction in Crackpot Lab 005 and 006 supplied the cycle model, the first nonzero invariant, the count-fiber analysis, sample lower bounds, calibration and renewal arguments. Their model is restated with permission. The [full noisy experiment](frames.pdf#page=13) has $L$ qubits per ring and order $L^3$ linked spatial blocks at fixed depolarizing retention. The first difference occurs at $L/2$ copies. [Theorem 7](frames.pdf#page=14) matches the collective sample lower bound of order $L^2/\log L$ with single-qubit measurements. [Proposition 8](frames.pdf#page=17) gives the limiting success of a calibrated product measurement at fixed multiple of this scale. [Theorem 9](frames.pdf#page=19) matches the necessary persistence scale $L^2/(\log L)^2$ for polynomially many arrivals even when common frame resets are hidden. The proof does not cover clocks that reset separately at different sites.

[Theorem 10](frames.pdf#page=20) gives a limit for **ideal diagonal phases**. The random count sectors converge to marked Poisson observations. At parameter $1/256$ their limiting one-bit root fidelity agrees with the unflagged comparison below. [Corollary 12](frames.pdf#page=23) gives a different storage rate, between 0.0658403389 and 0.0658403390 qubits per sign. The [rate proof](frames.pdf#page=9) allows arbitrary transitions between the sector input and output labels. This rate is not asserted for the noisy Haar experiment.

[Theorem 13](frames.pdf#page=24) transfers the critical experiment and its fixed-list memory consequences to **noiseless qubits with unknown full local Haar frames**. For order $L^3$ linked spatial blocks, the minimum number of copies for any fixed success target between chance and certainty is asymptotic to $L^2/(12\ln L)$. With depolarizing retention $0<\lambda<1$ the leading normalized cost is bounded below by $1/12$ and above by $1/(3\lambda^4)$. A sharp constant at fixed nonzero noise and the many-sign rate for arbitrary lengths with full Haar frames remain open.

### If the frames change during the experiment

[Theorem 14](frames.pdf#page=27) treats simultaneous, unannounced renewals of the local frames. In the absence of physical depolarization we derive the limiting number of useful events from the full run lengths. Depending on the clock lifetime, its intensity is deterministic or has a positive stable distribution.

[Theorem 15](frames.pdf#page=31) compares common and independent site clocks on the same ring family, including fixed nonzero noise. Both first differ at $L/2$ copies. At per-site lifetime $L^{3/2}$ a common reset destroys every polynomial-budget test. Independent resets still allow the optimal order $L^2/\ln L$ arrivals. The converse uses occupied time intervals. The measurement estimates angles on a grid, corrects the integer discrepancies on short faces and averages paths detouring around suspected resets. The proof leaves a logarithmic gap for the minimum independent-site lifetime.

[Theorem 19](frames.pdf#page=39) keeps the number of clocks and their group sizes fixed. Take $\sqrt L$ clocks controlling $\sqrt L$ sites each on even squares. At lifetime $L^{5/4}$, interleaved groups allow reliable inference, while contiguous groups lose every polynomial-budget test. The averaged channels are conjugate by a spatial permutation at every observation duration. The ring input remains in its original placement. The exact replay includes 4,416 individual clock schedules, 8,960 grouped schedules and 2,166 loop corrections on synthetic screens.

## Other resource tradeoffs at the entropy boundary

The sender receives signals drawn independently from a known ensemble. A referee keeps the labels. The performance measure is joint squared fidelity on the full block. This differs from the unknown identical-input experiment.

- [Theorems 1–3](boundary.pdf#page=3) give three boundary scales for a classical register with an inaccessible, potentially quantum reference. A supported substitution gives width $\sqrt n\log n$. When all support changes leak information, nonuniform probabilities give a $\sqrt n$ scale. Uniform probabilities can give discrete steps on the $\log n$ scale. The statement specifies excluded endpoints.
- [Lemma 4](boundary.pdf#page=4) is a finite matrix bound behind the shared randomness comparison. A simple list argument would miss a factor of two. At error probability $1/4$ in the binary source model, the example on [page 1](boundary.pdf#page=1) has limiting squared fidelity $e^{-4/3}$ without shared randomness and $e^{-1/3}$ with enough shared randomness at the same message size.
- [Theorem 7](boundary.pdf#page=13) bounds the decay for general mixed ensembles as the rate approaches the boundary, a question singled out in [Kuroiwa, Section VI](https://arxiv.org/pdf/2609.38328#page=22). The first proof uses that paper’s Lemma 5. [Page 30](boundary.pdf#page=30) gives a second route for arbitrary joint states. [Theorem 9](boundary.pdf#page=17) gives sharp curves for six noncommuting states in two resource models using [qubit hypercontractivity](https://arxiv.org/abs/1210.8412). [Corollary 17](boundary.pdf#page=30) extends both curves to antipodal full-rank qubit ensembles, following a proposal from GPT-6.3 Astra. The intermediate resource window remains open.

## The earlier finite-error and limit studies

[Read the 49-page proof](memory.pdf) · [Theorem 1 and Corollary 2](memory.pdf#page=2) · [TeX](memory.tex) · [Exact checks](memory_check.py) · [Literature and scope](memory-admission.json)

This is a research candidate with a written proof. Its novelty and mathematical correctness need independent scrutiny. It has no Lean certificate or human review. Willy Nilsson directed the work. ChatGPT/Codex developed the mathematics, wrote the notes and implemented the checks. GPT-6.3 Astra suggested the bounded-rank extension, the exact full-rank orbit argument and spin integral identities while reviewing the first version.

## A separation between sublists and entire families

[Theorem 16 in the second note](limit.pdf#page=34) asks whether small groups of quantum states tell us how much memory the whole set needs. In every sequence of dimensions $d_n$ tending to infinity, even arbitrarily slowly, set $t=\min(d_n-1,n)$. We give a family of $2^{\lfloor t/2\rfloor}$ pure states. A sample is $n$ copies of **one** member. The family has two properties.

- **Every sublist of size at most $2^{t/512}$** admits a classical reconstruction scheme with exponentially small error. The scheme knows the sublist.
- **The full list** has a threshold of $h_2((1-e^{-1/32})/2)\simeq 0.114668$ qubits per sign. Below that rate by a fixed amount, even with unlimited classical data, the best worst-case trace distance tends exponentially to one. Above it by a fixed amount, the error tends exponentially to zero. The statement leaves the boundary rate open.

The two claims use different properties of a binary code. Its distance separates candidates. The distance of its dual makes the fidelity average over a restricted set of signs equal a sum over binary differences. [Pages 35–36](limit.pdf#page=35) prove the threshold. In fixed dimension there is a positive result in the other direction, described below. The constant belongs to this particular construction.

## A test of Namiki’s optical memory conjecture

[Theorem 12 on page 17](memory.pdf#page=17) gives a proposed proof of the upper bound in [Ryo Namiki’s Eq. (20)](https://arxiv.org/abs/1511.03321). An optical device receives a coherent state drawn from a Gaussian distribution of inverse width $\lambda>0$. It aims at the coherent state of amplitude multiplied by $\sqrt\eta$. With quantum dimension at most $k$ on each branch and arbitrary classical storage, put $s=\eta/(1+\lambda)$.

The claimed upper bound on the average squared fidelity conditioned on success is the largest eigenvalue of the $k$ by $k$ matrix

$$
G_{ij}=\frac{1}{1+s}\binom{i+j}{i}
  \left(\frac{\sqrt{s}}{1+s}\right)^{i+j},\qquad 0\le i,j< k .
$$

Namiki gave a successful finite filter at that value. Our proof uses [an ordered factorization inequality](memory.pdf#page=17) and [De Palma’s Husimi majorization theorem](https://arxiv.org/abs/1703.02552) to bound **all** rank-constrained operators. It does not impose a definite photon-number difference. At every fixed finite Gaussian prior and $k>1$ we further predict a **strictly lower deterministic supremum**. [Pages 20–22](memory.pdf#page=20) prove the strict gap through the structure of the maximizing inputs and a compactness argument. Its exact size remains open. At effective gain one and $k=2$ the conditional value is $(3+\sqrt5)/8$.

### How often can an optimal filter succeed?

For $k=2,\lambda=1,\eta=2$, scaling Namiki’s centered filter permits success about 69.10% of the time. This is the probability of reporting success, distinct from the conditional fidelity of about 65.45%. With the same conditional fidelity and the same two-level bound, [Theorem 16 in the first note](memory.pdf#page=24) gives the following bracket for the largest possible success probability.

$$
0.9838990923299458470338 < P_* < 0.9838990923299458470339 .
$$

Five radii with 256 phases each achieve the lower bound. The upper bound covers all displacements and photon levels. The [integer certificate](memory_check.py) checks this twice using Bernstein subdivision and a separate calculation in the quadratic field with interval Taylor bounds. The analytic reduction from arbitrary operations to displaced seeds is in [Theorem 15](memory.pdf#page=22). [Theorem 17](memory.pdf#page=25) requires infinitely many radii for exact attainment. [Theorem 18](memory.pdf#page=27) derives the rate of failure from the real and complex roots of a Laguerre polynomial combination at fixed effective gain.

[Theorem 19](memory.pdf#page=32) gives the finite spin version for different numbers of input and output copies. [Theorem 20](memory.pdf#page=33) gives the leading constant $j_{0,1}^2/4$ at low relative memory, where $j_{0,1}$ is the first positive zero of the Bessel function $J_0$. With $n$ pure qubits and $n$ quantum levels available, one short of the full symmetric space, the minimum trace loss is asymptotic to $1/(n\log n)$.

[Theorem 22](memory.pdf#page=36) proves the sharp one-mode rank bound for the squared commutator with the annihilation operator, including the equality cases, following a conjecture from Claude Fable 5.2.

[Theorem 23](memory.pdf#page=38) bounds the conditional fidelity gap at any prescribed success probability via a Hellinger distance to allowed photon laws. [Theorem 25](memory.pdf#page=41) gives the order of the deterministic gap at broad priors. At the two-level example the deterministic optimum is strictly between 0.6544617 and $(3+\sqrt5)/8$ by the [five-radius certificate](memory.pdf#page=45). This is a fidelity bound. The 0.983899… figure above is the probability of success while insisting on the larger conditional ceiling.

These results need independent examination. The [script](memory_check.py) checks 1,200 rational integrals that mix photon-number sectors including 400 complex products, 9,800 two-dimensional ordered splits, 85 finite stochastic kernels and 385 eliminations of unused levels. It also encloses the optimal conditional value for six leading block sizes using integer matrix multiplication. A rank-one matrix can have a diagonal part of rank six, so a restriction to photon-number sectors alone would need additional justification.

## Storage for all identical inputs

An encoder receives $n$ copies of one unknown $d$-dimensional mixed state. It retains one of $M$ classical letters and a quantum register of dimension $D$. A decoder must recover the entire block to worst-case trace distance at most $\epsilon$. It need not preserve an outside purification. The input state may be singular, pure or have repeated eigenvalues.

For fixed $d\ge 2$ and sufficiently small error, write $R=\min(n,1/\epsilon)$, with $R=n$ at zero error, and $p=d(d-1)/2$. The proposed necessary and sufficient thresholds, up to multiplicative constants depending only on $d$, are

$$
D\gtrsim R^p,\qquad MD\gtrsim n^p(nR)^{(d-1)/2}.
$$

Both can be attained in a single scheme. For qubits, requiring error of order $1/\sqrt n$ costs $\frac12\log_2 n+O(1)$ qubits even with unlimited classical storage. At this split $\frac54\log_2 n+O(1)$ classical bits suffice. For vanishing error at any speed, the number of qubits must diverge. It can diverge arbitrarily slowly if the total memory also exceeds $\frac{d^2-1}{2}\log_2 n$ by a diverging additive term.

[Section 10](memory.pdf#page=14) gives the corresponding exponents when the rank is at most $r$ with unknown support. The exact zero-error problem on a single noncentral orbit reduces to a packing of the representation dimensions.

### What changed from the earlier literature

[Yang, Bai, Chiribella and Hayashi](https://arxiv.org/abs/1701.03372) studied the leading cost of quantum population coding. [Hayden, Maloney, Wang and Yang](https://arxiv.org/abs/2610.06742) studied compression for a known spectrum, obtaining an additive constant under their hypotheses. Their Cartan transfer maps occur in our proof. [Hayashi and Tan](https://arxiv.org/abs/1612.02542) studied approximate classical sufficient statistics. Our candidate contribution is the simultaneous dependence on sample size and recovery error, with uniformity through degeneracies. We do not claim new leading logarithms or a new cloning channel.

## Targets for independent checks

1. **Quantum converse.** [Section 4](memory.pdf#page=5) uses a rank bound on each Kraus operator, the top spectral projector and the Nash inequality on flags. Check why averaging the dimension ratios is accurate to order $\epsilon+1/n$. Taking their absolute deviations would lose a square root.
2. **Total dimension.** [Section 2](memory.pdf#page=3) uses nearby commuting changes of probabilities and transmits fluctuations of the counts inside each center of a packing. Check both the posterior inequality and the gentle center measurement.
3. **A short first target for formalization.** [Lemma 5](memory.pdf#page=8) compares both directions of the Cartan channels by the ratio of the dimensions alone. The mathematical bridge is the actual intertwining isometry, its partial trace, and the character inequality. A trace inequality on numbers supplied as hypotheses would cover only one step. The formalization specialist’s [first priority](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12) is preserved.
4. **Uniform error.** Check [the full lattice argument](memory.pdf#page=9) including near-zero counts and small adjacent gaps. The decoder uses triangular interpolation in both directions. Deterministic binning does not have the same second-difference guarantee.
5. **Finite storage.** [Section 7](memory.pdf#page=11) first makes a covariant measurement, then retains only a finite cell and a bounded-height subspace. Check that the continuum outcome is discarded and that the rank is uniform across all shapes.

### Reproduce

From this directory use Python 3.11 or later with no third-party packages.

~~~sh
python3 -I -S -B memory_check.py
python3 -I -S -B limit_check.py
python3 -I -S -B frames_check.py
python3 -I -S -B boundary_check.py
python3 -I -S -B shallow_check.py
python3 -I -S -B access_check.py
python3 -I -S -B dynamics_check.py
python3 -I -S -B binary_check.py
~~~

The first script checks character inequalities by direct branching, 605 spin conversions, 15 pairs of matrix inequalities in dimensions three through five, rounding and posterior identities, and 35 pairs of exact coherent-state losses. The [workflow](../../.github/workflows/quantum-memory.yml) also rebuilds all eight PDFs with a pinned compiler, checks their logs and compares the bytes. These tests cover finite instances. They do not measure an experimental device or prove the general coding law.

## When can an entire quantum experiment be stored classically?

[Read the 39-page limit argument](limit.pdf) · [TeX](limit.tex) · [Finite checks](limit_check.py) · [Prior work and scope](limit-admission.json)

Start with fixed candidate states, add an independent maximally mixed $L$-level factor and conceal the whole enlarged laboratory with one Haar unitary reused on each copy. Suppose all cyclic contractions below order $r$ agree, keeping the remaining system open. At $m\sim c L^{2-2/r}$ with $0<c<\infty$, [Theorem 1](limit.pdf#page=2) identifies a proposed statistically equivalent experiment made of classical normals and displaced thermal oscillators.

A classical record can preserve the entire family exactly in the limit if the **differences** of the order-$r$ operators commute with the tensor power of the common side reduction. If this condition fails, any prescribed bounded quantum register fails, even with unlimited classical data. Any arbitrarily slowly diverging quantum dimension suffices. This concerns preserving an observation for future use. A particular binary decision can still be recorded in one bit.

- [Page 3](limit.pdf#page=3) gives a full-rank separable example with the same global spectrum and both local reductions.
- [Pages 8–15](limit.pdf#page=8) treat the relative likelihood, both simulation channels and the obstruction for a fixed quantum memory.
- [Page 16](limit.pdf#page=16) treats two hidden frames. Three fixed extra labels retain the transition even when both laboratories have unknown bases. A separate Bell application shows why an arbitrarily small local reset can change the memory requirement.
- [Pages 18–21](limit.pdf#page=18) give a local commutator criterion for arbitrary sets of ordinary full-rank states with a uniform lower eigenvalue bound, including a continuous curve of pairwise noncommuting states recoverable from a classical record.

### All ranks and all fixed quantum sizes

For ordinary identical inputs in **fixed local dimension**, [Theorem 8](limit.pdf#page=21) tests whether the state can be reconstructed from a classical record with vanishing error. For any changing families take the largest difference between the following two overlaps raised to the $n$th power.

$$
\delta_n=\sup_{\rho,\sigma}\left(\|\sqrt\rho\sqrt\sigma\|_1^n-(\operatorname{tr}\sqrt\rho\sqrt\sigma)^n\right).
$$

The criterion is $\delta_n\to0$. This includes rank changes. [The Poisson counterexample](limit.pdf#page=25) shows why the earlier local commutator statistic fails without the uniform lower eigenvalue bound. [Theorems 12 and 13](limit.pdf#page=27) test each fixed number $K$ of quantum levels with an alternating matrix polynomial of degree $2K$. The necessity bound is explicit. The converse uses a compactness argument, so it gives no efficient error estimate. [Page 31](limit.pdf#page=31) reduces the word average to a finite matrix calculation. For pure inputs, [Corollary 14](limit.pdf#page=32) gives a simpler test using $K+1$ points.

The checks compare 6,141 ordered thermal words with independent number-basis calculations, 252 direct finite tests with overlap counting, and 417 rotated matrix units with the reverse-channel normalization. Further checks exercise oriented three-cycles, eight full-rank qutrit states, an algebraic evaluation of the random-word statistic, and nine sign-code averages over 2,048 words. The general theorems remain unformalized. Astra and Codex independently identified the commutation-of-differences criterion while inspecting the earlier classical result. Astra later proposed the rare-event example and the success optimization. Fable reviewed earlier notebook arguments and independently found the Laguerre description and the leading Bessel constant. The notes credit the specific arguments. No independent human review or claim of established originality is made.

### Relation to the observation research

The motivation came from distinguishing the ability to make one optimal decision from retaining the entire observation for later use. The [earlier observation record](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/observation.pdf#page=159) hides one fixed local frame across preparations. The finite-error memory theorem uses ordinary identical copies. The companion limit note addresses the persistent-frame experiment. [Discovery PR #8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/8) and the [specialist’s PR #14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/14) stay on their original branches.

This is an isolated source contribution for supervisor review. There is no external submission or change to a registered proof claim.
