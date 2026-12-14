# Four-laboratory coded-source Bell converse

This packet continues the four-laboratory theorem in
[`observation.tex`](../observation-thresholds/observation.tex), particularly
Theorem `allorders` and the coded-source calculation `codefidelity`. It
connects the actual coded quantum states to a universal Bell-fidelity upper
bound, constructs a suitable binary code, and connects the constructive
decoder and product reset to explicit local protocols.

The principal endpoint is
`Extensions.ObservationFourLabConverse.exists_fourLab_rational_separation`.
Its `RationalFourLabCertificate` specifies the same source matrices in every
property. The exact compiled declaration inventory and verification receipt,
rather than this prose or a theorem count, determine the checked edition.

## Verification and handoff

The proof source `76aeb0c4f84e9919bf46b914b50e2b95efa45afe` passed a clean 57-stage combined rebuild,
all-project declaration audit, and fresh local kernel replay (884.618 seconds).
A separate [GitHub runner](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49351288170)
also passed, including its 503.839-second fresh replay, on the exact same Git tree.
The downloaded hosted artifact and all its raw evidence are preserved.

A supplemental direct-body audit traversed 58,313 declarations from all 1,899
project roots and found exactly `propext`, `Classical.choice`, and `Quot.sound`.
It does not rely on imported precomputed axiom metadata. No unsafe or partial
declarations were reachable from these project roots.

See [HANDOFF.md](HANDOFF.md) for exact evidence and remaining obligations,
[CLAIM_MAP.md](CLAIM_MAP.md) for the manuscript-to-declaration map, and
[verification/source-binding.json](verification/source-binding.json) for the
61 checked inputs bound to the published source. The full theorem inventory
is [verification/theorems.json](verification/theorems.json). The additional
auditor and its trust boundary are in [verification-extra](verification-extra/README.md).

## Coordination and reuse

The user explicitly requested a review of **Lean Machine Big Papers v1**
before continuing. The retrieved discussion and live
[PR20](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/20)
handoff were inspected before implementation. Specialist II retains the
repetition tensor theorem, universal covariance and common-subset selection.
This task owns the disjoint four-laboratory converse.

The new proof uses these exact upstream sources without editing them:

| Source | Reused result |
| --- | --- |
| PR19 proof `01a824014df42bfa2464ea3e113520e4fda4069f`, inherited through evidence head `4310383dbd33a9ddf228bd6396debe6e27d4cad2` | Actual coded preparations, normalized density matrices, proper reductions, unitary equivalence, persistent Haar observation threshold, and the complete high-source decoder |
| PR20 proof `74e818eebaff252e0b3a43f116f5782aa0da1e73` | `RepetitionPolar.productMatrix_nonneg` for the actual finite product of local positive covers |
| PR21 proof `02ce4fcf8c394fa73c7caa250ad9c7529eb0437f` | The operational finite Rains channel/test bridge and the positive-decomposition trace inequality |

`UPSTREAM.json` records the original paths, source commits, Git blobs and
SHA-256 hashes. New upstream modules are immutable source snapshots in
`vendor/Extensions`; unchanged inherited dependencies retain their original
root paths. This is source reuse in an isolated proof closure, not a merge
into either specialist's working branch. The verifier recompiles every
used local and vendored module together.

The bounded task is
[`2026-12-14-four-lab-converse`](../tasks/2026-12-14-four-lab-converse.json),
reserved publicly at `66d900668a6b94171c56b0e743d039fbd4ca5cae`. Coordination
comments were posted on PR20 and PR21. The supervisor retains integration
and external publication responsibility. The main formalization queue has
not been altered to admit an unregistered claim.

## Mathematical result and physical meaning

Let $d=2^n$, $n\ge1$, and $k\ge3$. The construction uses a binary
$n\times4n$ matrix $H$, the actual four-laboratory coded cores, and the
existing rational C-label family with parameter $R=d^2+1$.

The proof selects $H$ internally. It proves full row rank and

$$
 \sum_u\prod_j
   \begin{cases}1,&(H^{\mathsf T}u)_j=0,\\[2pt]
                 1/2,&(H^{\mathsf T}u)_j\ne0
   \end{cases}
 \le 1+(81/128)^n.
$$

The resulting high and low sources are positive and trace one. They have
the same characteristic polynomial and the same reduced state on every
proper subset of the four laboratories. The earlier explicit global
unitary remains in the checked import closure. Their C-only persistent-Haar
averaged $m$-copy states agree for every $m\le k$, while their
$(k+1)$-copy states differ after independent persistent-Haar averaging at
all four laboratories. A first nonzero difference does not assert reliable
discrimination at a fixed error with just $k+1$ copies.

For conversion, the source basis is known. Bell overlap means
$\operatorname{Tr}(\Phi_d\rho)$, the **squared** fidelity with the full
normalized $d$-dimensional Bell state. Outputs are unconditional, and
every outcome is retained. The complete constructive local protocol obeys

$$
 F_{\rm high}\ge1-d^{-2}.
$$

Every completely positive, trace-preserving, completely PPT-preserving
channel across the actual $BD\mid AC$ cut, including the entire label at
C, obeys

$$
 F_{\rm low}\le\frac{1+(81/128)^n}{d}+d^{-2}.
$$

The input dimensions of the two sides may differ. Complete positivity is
the actual positivity condition after amplification by every finite
ancilla, as defined in PR21. Complete PPT preservation is complete
positivity of the channel conjugated by the actual input and output partial
transposes. It is not replaced by a weaker assertion only about a supplied
list of states.

A complete local reset attains Bell overlap $1/d$ on every normalized
input. Thus the lower baseline is represented by an actual channel in the
finite adaptive local grammar. Helper D has exactly dimension $d^8$.

### The state-specific positive cover

The essential new calculation concerns the actual type-one core:

$$
 X_H=(W_1(H))^{\Gamma_{BD}},\qquad
 Q_H+X_H\succeq0,\quad Q_H-X_H\succeq0.
$$

For each active code coordinate, the local unsigned cover is identity on
the two flags tensored with the unnormalized data Bell projector. It has
trace 8; an inactive coordinate contributes the 16-dimensional identity.
The tensor product is explicitly regrouped to C/D laboratory order. A
concrete signed terminal swap $V_H$ is a self-adjoint involution, commutes
with the controlled cover, and satisfies $X_H=V_HQ_H$. Positivity follows
from the actual Gram expressions

$$
 Q_H\pm X_H=\tfrac12(I\pm V_H)Q_H(I\pm V_H)^\dagger.
$$

The exact trace of this cover is

$$
 \operatorname{Tr}Q_H=\sum_u2^{-\operatorname{wt}(H^{\mathsf T}u)}.
$$

The zero-type companion has cover trace $d$. Keeping the C label as an
actual block register gives the weighted cover for the labelled source.
The reversed assignment puts type zero only on the small label mass,
bounded by $1/(R-1)$. Rains's channel/test theorem and the reused trace
inequality then produce the stated universal converse. No fidelity,
trace-norm estimate or code-quality premise is inserted into the source
construction.

### The actual code exists

The code proof takes a finite sum over all binary matrices. For every
nonzero $u$, the two values of the binary character imply expected word
weight $(3/4)^{4n}$. A finite averaging argument therefore selects $H$
with nonzero-word sum at most

$$
 (d-1)(3/4)^{4n}\le(81/128)^n<1.
$$

A nonzero left-null vector would itself contribute one. The selected
matrix therefore has full row rank. This is a proof of existence with the
exact column count; it is not a finite numerical search or an assumed
coding theorem.

## Operational classes and their limits

`FiniteLOCC` is an explicit inductive grammar of complete rectangular
local Kraus instruments, classical announcements, selected continuations
and termination. The local memory type and continuation may depend on the
outcome. Each node has a finite outcome set and retains all its outcomes.
Induction proves that every such protocol is CP, TP and completely
PPT-preserving. Product Kraus form alone is not equated with LOCC.

The high decoder is connected to that grammar by an exact matrix identity.
The protocol measures C's label and helper record, then measures D and
corrects B using the announced records. Its output order is BA; a proved
swap-invariance identity identifies its Bell overlap with the original
AB-order decoder. Its individual matrices retain the original four-local
factorization. The grouping into BD and AC does not add a joint quantum
operation to this particular achievable protocol.

`LocalIntegralClosure` proves the converse for a broader recursive class
of channels formed by Bochner integration over arbitrary outcome measures.
Each node uses one common finite local output space and requires
integrability of the **local** Choi density, the continued Choi density and
the local effects, together with actual operator-integral completeness.
CP, TP and PPT preservation of the integrated channel are derived.

Independent review found two interpretation issues in the development.
An initial draft checked only effects and continued maps, so a nonmeasurable
intermediate I/Z choice could be undone later. Adding local Choi
integrability and a common finite ambient space fixes that node-level
issue. However, continuation witnesses are still selected pointwise.
An identity outer branch followed by singleton U and inverse-U
continuations can hide a nonmeasurable choice across the earlier history.
The resulting channel is still the identity; this does not refute the
channel inequality.

The final name and documentation therefore describe exactly the proved
recursive channel/integral converse class. They do not identify it with
a language of jointly measurable adaptive protocol trees. Both examples
and the corrections are preserved in
[reviews/measured-instrument-repair.md](reviews/measured-instrument-repair.md).

This packet does **not** prove a representation theorem converting every
abstract continuous CP instrument or jointly measurable adaptive policy
into this channel-integral class. It also does not model an additional
shared entangled resource. The universal PPT converse, the certified finite
local grammar, and the integral-closure result have these distinct scopes.

## What remains incomplete

The optimized real-label construction yielding
$\dim C=O(k^3d^{12})$ is not formalized here. The rational label used in the
actual sources has finite cardinality
$\prod_{j=0}^{k-2}(1+R^{j+2})$, so this packet does not establish that
optimized C-dimension statement. The exact optimality/attainment of the
type-one code-fidelity formula by the erasure decoder is also separate;
the majorant establishes the upper bound needed for the four-laboratory
separation without asserting that equality.

Consequently this is a substantial composed rational-family theorem, not
an assertion that every part of the manuscript's full Theorem `allorders`
or the entire observation paper has been formalized. The remaining
dimensions and operational-representation issues are explicit.

## Reproduce the checks

Use the pinned Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, with the exact dependency revisions
in `lake-manifest.json`. Ensure the upstream proof commits named in
`UPSTREAM.json` are present in the checkout's Git object store. From the
repository root, use a new or empty output directory:

```sh
python3 research/four-lab-converse/verify.py \
  --deps-root /absolute/path/to/locked/.lake/packages \
  --output build/four-lab-converse-verified
```

The verifier resolves the exact transitive local import closure, checks
the upstream blobs and toolchain pins, copies the sources, compiles every
module with `autoImplicit=false` and `warningAsError=true`, audits every
project declaration and its recursive axiom dependencies, and invokes
`leanchecker --fresh` in a separate process. It checks both original and
copied source hashes afterward. The dedicated workflow repeats this on a
separate hosted runner.

The permitted standard axioms are `propext`, `Classical.choice` and
`Quot.sound`. Compiled external dependencies are reused; the packet does
not authenticate that cache by recompiling all external sources. Fresh
replay uses Lean's own kernel and excludes unsafe/partial implementation
constants from its proof-checking claim. It is not an independently
implemented verifier. AI semantic reviews are not independent human expert
review or a novelty determination.

Willy Nilsson directed and orchestrated the work. ChatGPT performed the
mathematical analysis, Lean development, verification and internal reviews.
