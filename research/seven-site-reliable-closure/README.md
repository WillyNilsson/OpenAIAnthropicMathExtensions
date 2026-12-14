# Seven-site reliable capacity: research checkpoint

**14 December 2026. Status: the unrestricted rate is still open.**

Research direction: Willy Nilsson. Mathematical analysis, proofs, searches and
technical implementation: ChatGPT, with independent agent reviews. These are
working research notes and reproducible diagnostics. They are not a claim that
the seven-site capacity has been determined.

## The question and the unchanged bounds

The seven physical sites are three recipients A, B, C and four separate trusted
helpers r, s, p, q. Each copy supplies two Bell pairs on Ar, As, Bs, Bq, Cp, Cr,
and pq, and one Bell pair on each of ps, qr, rs: seventeen Bell pairs in total.
All sites may use arbitrary local quantum operations, memory and public
classical communication. Only A, B and C must receive the final GHZ states.

Write G for the supremum of rates with a fixed-size output and unconditional
squared fidelity tending to one. The working manuscript's established interval
remains

\[
                         \frac{23}{6}\le G\le4.
\]

The lower bound is an explicit stabilizer protocol. The upper bound follows
from terminal-separating partitions. The existing unrestricted converse forces
an unbounded, logarithmic loss from 4n bits at nonzero fidelity. It allows a loss
such as sqrt(n), whose cost per copy tends to zero. Consequently it does not
prove G<4.

The source is `../../notes/advantage.tex` at parent commit
`23259370b638e91b1f21515dbae21b98da8a0480`, SHA-256
`c367f680795e32923edb85fb6388b7b38add74c07cb9ecbadbbddf5097d47746`.
The preceding investigation is
`../fluctuation-extensions/SEVEN_SITE_ASYMPTOTIC_BOUNDARY.md`.

## Results of this attempt

### A large explicit family of converse proofs stops at four

`CONVERSE.md` defines a cone of entropy and grouped marginal-entanglement
potentials whose average monotonicity follows from specified local-instrument
loss inequalities. The strongest search has 9,431 variables and 442 equalities.
Its optimum is exactly four. An independently implemented checker reconstructs
the inequalities and verifies both primal and dual certificates in exact
rational arithmetic. Thus more optimization within this particular cone cannot
produce a permanent gap.

This is not a classification of all quantum entanglement monotones. A separate
access-structure construction shows why universal linear inequalities on the
entropy-loss coordinates alone cannot strengthen the cone: every extreme
upward-closed indicator is realizable by secret sharing and purification.
Additional coupled constraints or information about the particular source
would be needed.

### An attractive generic operator estimate is false

`RESOLVENT_OBSTRUCTION.md` constructs admissible complete terminal matrix
families whose positive crossed-port map has a Schatten-p inverse norm growing
as a positive power of dimension, at fixed positive regularization. The
construction uses finite averaging projections on a tree of triangles, then
realizes them as quantum dephasing maps in the required power-of-four
dimensions. The proof is analytic; saved finite checks confirm its recurrences
and the matrix-family realization.

The distinction between arbitrary inputs and the actual compatible GHZ vector
is essential. `COMPATIBLE_DEPHASING_BOUND.md` proves a uniform estimate on
compatible vectors for a substantial subclass containing a realization of the
same generic obstruction. That positive theorem remains valid for its specified
sparse Fourier-dephasing subclass. A different family, described next, defeats
the proposed uniform extension to all compatible vectors.

### The proposed compatible rational-filter route is also ruled out

During this investigation, `COMPATIBLE_FILTER_TARGET.md` derived a conditional
route to a permanent gap. It would have sufficed to prove, uniformly in block
size and target isometries,

\[
 \| (\Phi+\varepsilon I)^{-1}\Phi X_\Gamma\|_p
 \le C\varepsilon^{-s}K^{-a},\qquad a=\tfrac12-\tfrac1p>0,
\]

because that estimate would imply

\[
                   G\le4-\frac{a}{4s+a+3/2}<4.
\]

**The required estimate is false for every fixed p>2 and every finite s.**
`RATIONAL_FILTER_NO_GO.md` proves this using actual full-size compatible GHZ
encodings, already at K=D^2. The conditional implication remains valid, but
its false premise makes it unusable. Its illustrative 47/12 ceiling is not a
capacity bound.

The obstruction has an explicit finite core: eight rationally parameterized
quantum rotations produce a four-dimensional effective generator. A
standard-library rational checker verifies that generator and a nonzero
Fourier-probability change. Mellin integration would turn the proposed
rational-filter bound into complex-power estimates uniform in dimension.
Tensor powers amplify the certified small-rotation violation and contradict
those estimates for every p>2. The perturbation limit, integral argument and
order of the quantified choices were independently reviewed.

A separate exact certificate establishes a top-spectral-projector multiplier
with amplification greater than 6/5 in dimension D=4. Its tensor powers rule
out every dimension-independent operator-norm constant for arbitrary bounded
scalar spectral multipliers. This is stronger than the initial numerical
phase diagnostic. Neither obstruction supplies a reliable network protocol
or decides whether G<4.

### Several constructive shortcuts are accounted for

`ACHIEVABILITY.md` gives a signed symplectic proof that the stabilizer ceiling
23/6 persists for prime-dimensional and finite-field prime-power Clifford
codes. Cyclic composite-dimensional Pauli modules require a separate argument;
they are explicitly outside this extension.

The same note proves a sharp entanglement cost for the natural distributed
Bell-label-copy circuit: it requires three ebits per qubit instance. Its
squared process fidelity with only two ebits per instance is at most 2^(-n)
over n instances. Changing the maximally entangled label basis does not lower
this cost. This excludes compression of that subroutine, not replacement by a
different network protocol.

An operational search used complete helper measurements, retained all outcomes,
and evaluated the exact classical key rate of the resulting measured source.
It included arbitrary complex unitary bases and private-input-dependent basis
choices. The widest fixed-basis search used 5,000 initial Clifford samples and
60 continuous optimization runs. A separate private-setting search used 150
samples and seven optimization runs. Neither improved 15/4 within its searched
family. These numerical findings establish no global upper bound; the strongest
reliably achieved network rate remains the pre-existing 23/6.

### The entropy route needs a coherent-state argument

`AUDIT_AND_PRIOR_ART.md` checks the exact and finite-block source proofs,
current literature, and a candidate entropy rigidity statement. Exact primal
and dual witnesses show that ordinary strong subadditivity, purity, the flat
marginals and basic separability consequences cannot prove the desired
inequality, even after imposing all three available helper-pair constraints.
These are outer-cone witnesses, not physical counterexamples.

Searches over actual encoded GHZ states in port dimensions 2, 3 and 4 did not
violate the full-size candidate. They are finite numerical diagnostics. A
separate coherent-superposition example explains why recovering a classical
label on both sides does not alone give a lower bound on entanglement of its
coherent sum. The special three-product GHZ structure must enter a valid proof.

`CQ_ENTROPY_BRIDGE.md` supplies positive statements using that structure. It
proves the exact full-size zero-deficit endpoint for arbitrary bases and a
quantitative extension when the classical-label deficits are absolutely small.
It also proves the sharp full-size entropy inequality for controlled product
bases at B and C, allowing an arbitrary orthonormal basis at A. Both natural
equality examples belong to this subclass. The continuity result requires more
than a deficit that vanishes per copy; the controlled-basis theorem does not
cover all encodings. An explicit actual GHZ family disproves the uncorrected
smaller-target extension, showing where a terminal entropy-deficit correction
is necessary.

## Verification and reproduction

The new results in this directory are written proofs, exact finite rational
certificates, and numerical checks with their scope stated separately. **No new
end-to-end Lean formalization of an unrestricted rate bound is claimed.**

Run the independently implemented rational certificate check from the
repository root:

```bash
python3 research/seven-site-reliable-closure/verify_converse_certificates.py
python3 research/seven-site-reliable-closure/verify_scalar_multiplier_certificate.py
python3 research/seven-site-reliable-closure/verify_rotation_limit.py
```

The remaining diagnostics use NumPy and SciPy. Their headers and `--help`
describe arguments; output files are written only when an output path is
provided. Representative checks are:

```bash
python3 research/seven-site-reliable-closure/resolvent_counterexample.py
python3 research/seven-site-reliable-closure/compatible_dephasing_check.py
python3 research/seven-site-reliable-closure/audit_resolvent_radial.py
python3 research/seven-site-reliable-closure/tools/schmidt_filter_probe.py
```

The targeted workflow `.github/workflows/seven-site-reliable.yml` rechecks the
checkpoint manifest, the exact finite certificates and the finite dephasing
constructions. A passing run verifies those specified checks; it is not an
end-to-end formal proof of the analytic theorems or a capacity result.

`achievability_verification.json` records derivative checks and operational
normalizations. The `audit_coherent_entropy_search_D*.json` records give seeds,
optimization histories and finite-difference checks; the corresponding NPZ
files retain actual best encodings. The LP JSON files retain their exact
certificates. `MANIFEST.sha256` records the final checkpoint contents.

## Next mathematical decision

The unfinished entropy question is whether the sharp controlled-basis result
extends to arbitrary terminal bases, with a suitable correction when K<D^2
and a transfer through general terminal operations. The exact endpoint and
absolute-small-deficit continuity do not yet cover the required vanishing
deficit per copy. The polynomial rational-filter estimate (H) should not be
reopened as an unproved conjecture: the counterexample in this checkpoint
rules it out.

A constructive solution must instead provide a complete protocol with its
success/failure outcomes and unconditional fidelity controlled. A high-rate
tensor restriction with unspecified or vanishing success probability does not
meet that requirement.
