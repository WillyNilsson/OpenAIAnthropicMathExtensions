# Information fluctuations under physical and alphabet constraints

**Research directed by Willy Nilsson; mathematical development, implementation,
formalization and writing by ChatGPT.** Started 13 December 2026 on an isolated
branch of OpenAIAnthropicMathExtensions, based on commit
`67286c6ccd2b4d862d930031dc0391fc69f4bbc7`.

This package develops the connection between capacity, information
fluctuations, distinguishability and physical resources. Its Lean library
proves a dimension-independent quantum resource bound, its channel and
all-positive-order Petz extensions, an actual complex-qubit obstruction to
any contrast-only bound, and a strict classical order-two capacity envelope.
Two manuscripts give the complete written arguments and further results.
The [claim registry](claims.json) distinguishes every principal formal
claim from the written extensions and the one remaining frontier conjecture.
Priority and independent expert review remain outstanding.

## Read the papers

- [Plain-language guide to both papers](PLAIN_LANGUAGE.md)
- [Physical information resources, fluctuations and distinguishability (PDF)](publication/Physical_Information_Resources.pdf)
- [Rényi moments at capacity: verified order-two envelope and asymptotics (PDF)](publication/Fixed_Capacity_Renyi_Envelopes.pdf)
- [Verification evidence and exact limits](VERIFICATION.md)
- [Successful hosted verification and archived evidence](evidence/hosted-ci-receipt.json)
- [Compiled theorem statements and recursive axiom dependencies](evidence/theorems.json)

The PDFs and their Markdown/LaTeX sources are included. The dedicated
[GitHub workflow](../../.github/workflows/information-unification.yml)
builds the library, checks the claim references, audits the compiled axioms,
replays the proof objects in a fresh kernel and runs the numerical diagnostics.

## The idea in ordinary language

The average information carried by a system leaves out how unevenly that
information arrives. A system can deliver a little information most of the
time and a very different amount on rare occasions. Those fluctuations matter
when we ask how many observations are needed, how reliably information can be
used, and how two possible physical preparations can be told apart.

The physical result identifies two quantities that must be accounted for:
how much the preparation is changed, and how unequal the underlying energy
levels already are. A small change on top of a very large background field
can behave differently from a small change in an otherwise balanced system.
The theorem gives explicit bounds that depend on both. Two limiting regimes
have matching examples, so their best constants are determined exactly.

The capacity result asks a different but connected question: if two systems
have the same optimal average information rate and the same number of output
letters or quantum dimensions, how much can their rare-information events
differ? For a precisely defined family of likelihood moments, the classical
and quantum maxima obey different scaling laws. There is also a sharp
change at Rényi order two: above that order, even a fixed finite alphabet
and fixed capacity allow unbounded moments across a family of channels.

These are statements about mathematical information quantities and models.
The package does not establish a new fundamental physical law or a practical
speedup for communication hardware.

## Main results

### 1. Physical contrast needs a background spectral resource

For two positive quantum states, let $D$ be relative entropy, $V$ its
information variance, $\Delta$ the spectral width of
$\log\rho-\log\sigma$, and $B$ the spectral width of $\log\rho$.
For Gibbs states, these widths equal inverse temperature times the energy
width of the change and of the background Hamiltonian, respectively.

Define $\kappa(x)=x^2/(x-1+e^{-x})$, with $\kappa(0)=2$, and
$c(B)=2\tanh(B/2)/B$, with $c(0)=1$. The written proof gives

$$
V\le\min\left\{
\frac{\kappa(\Delta)D-D^2}{c(B)},
\ \kappa(B+\Delta)D-D^2
\right\}.
$$

The analogous inequality holds for channel information variance at capacity,
and more generally at every input prior. The exact best local ratio $V/D$
is $B\coth(B/2)$ as the allowed contrast tends to zero. At fixed allowed
positive contrast, the best ratio divided by $B$ tends to one as $B$ grows.

A two-level example holds the physical contrast fixed while $D$ tends to
zero and $V$ approaches a positive constant. Its background energy spread
grows. The same example has diverging Petz Rényi divergences at every fixed
order above one. This shows why contrast alone cannot replace the pair of
resources in the theorem.

**Formal scope:** the second branch, $V\le\kappa(B+\Delta)D-D^2$,
is proved in Lean for arbitrary faithful complex states and for actual
quantum ensembles. Its proof includes the matrix-logarithm and
Nussbaum–Szkoła moment identities. Lean also proves the corresponding
positive Petz-moment bounds for every $t\ge0$, and the fixed-contrast
unbounded variance-to-information ratio for actual complex qubits.
The canonical/BMV branch and the optimal limiting coefficients have written
proofs and are identified separately in the verification ledger.

[Complete statements, proofs, channel extension and prior-art discussion](MAIN_RESULT.md)

### 2. Capacity constrains a whole family of rare-event measures

For a classical channel used at capacity, write
$R=W(y\mid x)/q(y)$ and $M_t=\mathbb E R^t$. These moments give more
weight to unusually informative events as $t$ grows. For a channel with
at most $d$ inputs and outputs, capacity $C$ in nats, and $0<t\le1$,

$$
M_t\le1+C\frac{d^{1+t}-(1+t)d+t}{d\log d-d+1}.
$$

At fixed positive capacity and increasing $d$, the optimal classical and
quantum moments have the respective leading scales

$$
\frac{Cd^t}{\log d},\qquad
\frac{C^{1-t}d^t}{(\log d)^{1-t}}.
$$

The note also proves the optimal quantum small-capacity scale at fixed
dimension and constructs fixed-size, fixed-capacity channels for which
$M_t$ is unbounded when $t>1$. These are ordinary/Petz Rényi moments of
the joint state relative to the product of its marginals. They are distinct
from optimized Rényi channel capacity and from a coding error exponent.

For a finite example, set capacity to **one bit** ($C=\log 2$) and allow
1,024 classical outputs or 1,024 quantum dimensions. Every classical
capacity-achieving system in the specified class has
$M_1\le120.410580$. The quantum construction achieves $M_1=1024$.
The separation concerns this particular likelihood moment; both systems
still have the same one-bit capacity.

[Complete envelope theorem, constructions and literature comparison](RENYI_RESOURCE_ENVELOPE.md)

A short [supplementary note](SMALL_WITNESS_AND_STRICTNESS.md) supplies an
exact two-symbol example showing why the arbitrary-input extension matters.
It also proves that the finite classical upper bound is always strict at
positive capacity; the matching result is its leading asymptotic scale.

**Formal scope:** the $t=1$ classical bound is proved strictly in Lean,
including the underlying analytic inequality, both alphabet bounds, the
zero-capacity equality case and the exact binary witness. Balance is proved
sufficient for global Shannon optimality. A second theorem derives balance
from an actual globally optimal strictly positive prior with positive output
law, then gives the envelope without assuming the balance equations. Generic
removal and reindexing of unused symbols remains a written interface.
The $0<t<1$ family, quantum constructions and asymptotics are written proofs.

### 3. What the physical example means for actual observations

The two-level family also allows a finite-sample calculation. Its optimal
equal-prior testing error after $n$ copies differs from an explicit pure-state
formula by at most $ne^{-B}$. At $n/B^2\to\tau$, the error tends to

$$
\frac{1-\sqrt{1-e^{-\tau a^2}}}{2},
$$

where $2a$ is the fixed contrast. This ties the changing information
statistics to an actual observation count. The pure-state limit is known
from earlier quantum statistics; the calculation here places it within the
same resource-constrained family.

[Finite-copy proof, moment hierarchy and scope of the limit](FINITE_SAMPLE.md)

### 4. A structural reduction of the remaining optimization

The [finite-frontier addendum](FRONTIER_EXPLORATION.md) proves that the
largest variance-to-information ratio over arbitrary finite dimensions
equals a simpler optimization over an exceptional block embedded in an
increasingly large common background. It also proves that the background
state in this block can be restricted to two distinct eigenvalues, with
unrestricted multiplicities. At zero background spectral width, the exact
frontier is $\kappa(\Delta)$.

These are complete written reductions. The further claim that blocks of
dimension at most two suffice remains a conjecture. The exploratory code
and stored numerical searches are in [exploration](exploration); they do
not certify that conjecture or a global optimum.

## Evidence and formal scope

The verification layers are deliberately explicit:

| Layer | What it establishes |
|---|---|
| Written proofs | Physical-resource bounds and sharp regimes; channel extension; Rényi envelope, phase boundary and constructions; finite-copy error bound |
| Internal AI review | Separate derivations and adversarial readings of the two main manuscripts; no independent human review |
| Lean library | Sharp scalar and measure bounds; actual quantum spectral identities, resource variance/Petz bounds and cq channel extension; fixed-contrast complex-qubit obstruction; strict classical order-two envelope, global optimality and exact binary witness |
| Numerical diagnostics | Independent matrix reconstructions, random finite cases, capacity balance, tensor-product Helstrom checks and illustrative asymptotic examples |

The BMV/canonical refinement, optimal asymptotic constants, full capacity
moment family, finite-copy testing argument and frontier reductions remain
written proofs. The two-dimensional frontier conjecture remains unproved.
These boundaries are part of the publication, not claims certified by the
adjacent Lean results. [VERIFICATION.md](VERIFICATION.md) records the exact
compiled declarations, recursive axiom audit, source hashes and fresh replay.

## Relation to earlier work

The capacity project starts from the KL-cost weighting in the repository's
[existing dispersion manuscript](../../notes/dispersion.tex). Sason and Verdú
already give the same scalar formula under a pointwise likelihood-ratio cap.
That also covers uniform optimal input distributions directly. The proposed
extension covers arbitrary optimal inputs using a weighted-mean constraint
and concavity, then derives the matching classical/quantum comparison.

The physical argument uses Stahl's BMV theorem, known canonical covariance
and skew information, and methods present in Rey-Bellet's recent quantum
robustness paper. Quantum coherence corrections and local pure-state
discrimination are established subjects. The proposed contribution is the
explicit combined resource bounds, their exact regimes, and the connection
to capacity and the higher moments. A targeted search did not settle
whether those precise results have appeared elsewhere. Both manuscripts
identify close primary sources and the remaining priority questions.

## Reproduce

From the repository root, using the existing locked Lean toolchain:

```sh
bash research/information-unification/tools/check-lean.sh
python3 -m pip install -r research/information-unification/requirements.txt
python3 research/information-unification/diagnostics/physical_resources.py
python3 research/information-unification/diagnostics/renyi_envelope.py
python3 research/information-unification/diagnostics/finite_copy.py
```

The three numerical scripts run without network access or changes to source
files. Their stored outputs are in [results](results). The numerical
dependencies are isolated to this research package. The default `Extensions`
Lean target and its theorem registry retain their existing scope.

The optional frontier searches and their reproduction commands are described
in the addendum. A [three-dimensional follow-up](exploration/THREE_DIMENSIONAL_SEARCH.md)
records twelve further searches and their exact domain restrictions; these
also leave the dimension-reduction conjecture open. Figure regeneration additionally uses
`matplotlib==3.10.8` with `tools/plot_results.py`.

To rebuild both manuscripts with Pandoc, Tectonic and the DejaVu fonts:

```sh
python3 research/information-unification/tools/build_publication.py
```

Tectonic downloads its TeX bundle on first use; a complete XeLaTeX
installation is supported as a fallback. PDF typography may depend on the
installed font versions. The proof verification does not depend on the PDF
build. A few spectral-helper proof routes were adapted from QICLean;
[the attribution and license notice](third_party/NOTICE.md) records their
source. QICLean itself is not a build dependency.

![Analytic examples of the physical-resource and capacity-moment results](figures/information_resources.png)

The left panel uses the proved two-level formulas at fixed contrast two. The
right panel compares the explicit quantum construction with the classical
upper bound and an erasure construction, all at one-bit capacity. Curves
between integer alphabet sizes display the analytic formulas.

## Questions that remain

The most useful next mathematical target is the **exact finite-resource
frontier**: determine the largest possible variance-to-information ratio for
given contrast and background spectrum, and then the finer boundary at fixed
information. The addendum reduces the first question to exceptional blocks
with two-eigenvalue background states. It is not yet known here whether
blocks of dimension at most two suffice. For the Rényi result, the next target is the sharp
finite-alphabet envelope and its equality cases. A focused literature review
of these exact formulations is needed before making a priority claim.
