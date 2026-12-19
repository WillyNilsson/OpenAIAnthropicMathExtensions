# Exact Bell optima for the actual four-laboratory sources

## Completed scientific handoff

**The complete packet passed strict source compilation, fresh kernel replay,
declaration/type auditing and direct stored-proof-body auditing both locally
and in a separate GitHub runner.** The frozen mathematical/checker source is
`4e405bbbfcf61368220246660906c034b6d247d0`, tree `a09b30cc3571520034329ccefea27bc2a16aa5ee`.
The [completed-run comparison](verification/completed-run-comparison.json)
authenticates all 108 protected inputs and byte-identical theorem inventories.
The [independent completed-evidence review](reviews/completed-evidence-independent-review.md)
checks the original records and their scope. This is a completed formalization
of the bounded claims below; supervisor integration and publication decisions
remain separate.

## Exact source and integration stack

| Item | Identity |
| --- | --- |
| Frozen mathematical/checker source | `4e405bbbfcf61368220246660906c034b6d247d0` |
| Frozen source Git tree | `a09b30cc3571520034329ccefea27bc2a16aa5ee` |
| Branch | `formalize/2026-12-14-four-lab-exact-fidelity` |
| Base | `7798edf53cd771b2f7e9a16eedace03331efe3b0`, the completed PR28 head |
| Previous round's mathematical source | `c832b4ba6f676325a2af6d11d8016a1d9c134c1b` |
| Completed hosted verification | [Run 49414464028](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49414464028); strict rebuild, fresh replay, raw audit and source-bound evidence review passed |

This branch is stacked on the still-open
[PR28](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/28),
whose head remains the base identified above. The supervisor integrated
predecessor work through PR26 into main at
`493a241e5d2d24e37fd56651ad62690c168dc2e3` through PR30, preserving the exact
PR14, PR19, PR24 and PR26 heads in its ancestry. PR24 and PR26 were closed
without their own pull requests being marked merged. PR28 remains outside
that main ancestry, so PR32 is correctly stacked on PR28. The separately
developed PR20/PR21 operational foundations are
reused through their immutable source pins, rather than replacing or
integrating their researchers' active branches. [UPSTREAM.json](UPSTREAM.json)
records the exact 92 inherited mathematical module sources. The current
packet rechecked its full inherited and new closure together in both environments.

The manuscript is
[observation.tex](../observation-thresholds/observation.tex).
[CLAIM_MAP.md](CLAIM_MAP.md) gives the full statement-to-declaration mapping,
assumptions and interpretation boundaries. This handoff is a documentation
child of the frozen mathematical/checker source; its presence does not change the identity of
the mathematical source that was checked. It is not a merge or publication
approval.

## Exact core and labelled values

For arbitrary finite index types `I`, `J` and a binary matrix
`H : Matrix I J (ZMod 2)`, put

\[
d=2^{|I|},\qquad
f_H=\frac1d\sum_{u\in\mathbb F_2^{I}}
              2^{-\operatorname{wt}(H^{\mathsf T}u)}.
\]

The source matrices are the existing literal `codedCore H false` and
`codedCore H true`, namely manuscript \(W_0\) and \(W_1\).
The proved exact attained optima are respectively \(1\) and \(f_H\).
The core statements need no full-row-rank assumption, no nonempty-index
assumption and no supplied fidelity or normalization premise. They include
rank-deficient matrices and empty index types. Strict operational separation
is a property of the selected good-code family below, not an additional
claim about every such matrix.

For finite real labels \(p_i\ge0\) summing to one, define
\(b=\sum_{c_i=\mathrm{false}}p_i\). A true `c i` assigns \(W_0\) to that
label in the high source; a false value assigns \(W_1\). The low source
complements the assignments. The proved exact values on those actual
complementary mixtures are

\[
F_+=1-b(1-f_H),\qquad F_-=f_H+b(1-f_H).
\]

Zero-weight labels are allowed here. No moment-cancellation, rank or
observation-blindness assumption is needed for these exact formulas. The
underlying decoder identities are linear and hold for arbitrary signed
real weights; nonnegativity is needed for the matching universal bound.
Without normalization the same proof gives the homogeneous weighted-sum
optimum, with no assertion that the matrix has unit trace.

The main endpoint declarations are:

| Scientific endpoint | Checked declaration |
| --- | --- |
| Actual decoder value on both unlabelled cores | `Extensions.ObservationExactDecoder.bellOverlap_decode_codedCore` |
| Universal matching bound on the literal core input | `Extensions.ObservationExactCoreOptimum.codedCore_ppt_bound` |
| Attained core optimum in the finite local class | `Extensions.ObservationExactCoreOptimum.codedCore_finiteLOCC_maximum` |
| Attained core optimum in the recursive integral class | `Extensions.ObservationExactCoreOptimum.codedCore_localIntegralClosure_maximum` |
| Attained core optimum in the PPT class | `Extensions.ObservationExactCoreOptimum.codedCore_ppt_maximum` |
| Exact weighted optimum for any nonnegative finite labels | `Extensions.ObservationExactLabelFidelity.labelled_exact_optimum` |
| Exact complementary normalized source optima | `Extensions.ObservationExactLabelFidelity.real_sources_exact_optima` |
| Same internally selected source pair with the complete certificate | `Extensions.ObservationExactFourLab.exists_fourLab_exact_fidelity` |

The value sets `coreBellValues` and `bellValues` quantify over actual channels
and their output Bell overlaps. They contain no assumed bound or optimum.
The `IsGreatest` conclusions include both an attaining operation and a
matching upper bound. The labelled `ExactBellOptimum` certificate similarly
provides actual decoder membership, its exact value and the universal PPT
bound, from which the three class-specific maxima follow.

## Actual protocol and operational classes

The decoder evaluates complete computational-basis measurements of the
helper registers and the actual flag-controlled phase correction. Its
type-one output has entries

\[
\langle a,a|\operatorname{decode}(W_1)|b,b\rangle
  =\frac1d\,2^{-\operatorname{wt}(H^{\mathsf T}(a+b))},
\]

with zero entries outside the maximally correlated support. The normalized
full-Bell overlap is therefore \(f_H\). All measurement outcomes contribute
to the output. This is unconditional squared fidelity for the full target
Bell state, with no postselection or substitution of marginal fidelities.

For the unlabelled source, the new `coreMap` operates directly on `coreCut`.
The complete output is identified with the existing decoder, with an explicit
terminal swap into output order \(BA\). No extra singleton-label source is
introduced. For the labelled source, the existing `highMap` additionally
reads the orthogonal label at \(C\). The four physical laboratories can
implement these operations: \(C\) and \(D\) measure locally and announce
their outcomes, \(B\) applies the local phase correction, and \(A\) is
unchanged. The source is known in this conversion experiment.

The formal `FiniteLOCC` grammar is across the grouped cut \(BD\mid AC\),
including the label within \(C\). It permits joint operations inside each
side beyond what the four separated laboratories can do. The actual
attaining decoder nevertheless has the stated four-laboratory factorization.
The converse holds on the larger class of actual completely positive,
trace-preserving maps whose input/output partial-transpose conjugate is
also completely positive. Thus its bound is on the same literal source,
not merely on an abstract record-guessing surrogate.

Both concrete decoders also have depth-two `LocalIntegralClosure` membership.
Their finite common-output instruments are embedded as counting-measure
integral steps with the effect, local-Choi and continued-Choi integrability
obligations discharged. The class-specific maximum is over channels with
`∃ rounds, LocalIntegralClosure rounds F`.

This is the existing precise recursive integral class. The packet does not
identify it with every jointly measurable, history-dependent operational
policy, or provide a generic common-output representation of all
outcome-dependent-dimension finite protocols. The distinction must remain
visible when the result is described as an operational optimum.

## Half-erasure interpretation

The classical erasure model is defined independently and explicitly. For
an erased subset \(S\subseteq J\), the unknown bits are uniform in
\(\mathbb F_2^S\). `erasureGuessProbability` is the normalized cardinality
of the actual phase fiber under the restricted matrix \(H_S\). The
checked algebra shows that this distribution is uniform on the image of
\(H_S\), that adding a known phase translates it to a coset, and that the
best fixed or independently randomized guess succeeds with probability
\(2^{-\operatorname{rank}H_S}\).

`halfErasureSuccess` then averages over all subsets \(S\), each with weight
\(2^{-|J|}\). The proved equality is

\[
\frac1{2^{|J|}}\sum_{S\subseteq J}2^{-\operatorname{rank}H_S}
 =\frac1d\sum_u2^{-\operatorname{wt}(H^{\mathsf T}u)}
 =\operatorname{bellOverlap}(\operatorname{decode}(W_1)).
\]

The final bridge is
`Extensions.ObservationErasureProfile.bellOverlap_decode_type_one_eq_halfErasure`.
It identifies these scalar operational values using the direct quantum
matrix calculation and the independently defined finite erasure experiment.
It does not assert an outcome-by-outcome equivalence between all physical
helper measurement records and that classical model, or a complete theorem
about every conditional quantum-record distribution. That stronger
representation is unnecessary for the attained fidelity result.

## One same-source family and the smallest-size gap

For every \(n\ge1\), \(k\ge3\), the final existence theorem chooses
the code and strictly positive normalized labels internally. With \(d=2^n\)
and \(|J|=4n\), the very same matrices retain the previous certificate's
positivity, unit trace, global unitary equivalence and equal spectra, and
equal reductions on every proper subset of the four laboratories.

The observation statements concern actual Haar-averaged states: averaging
only the \(C\) frame hides the source through \(k\) copies; averaging all
four independent frames also hides it through \(k\), and the two states
differ at \(k+1\). Each unknown local frame is held fixed across copies.
The existing Hermitian invariant witness and the C-only to four-frame
bridge are retained. Conversion remains the separate known-source task.

The inherited matching dimensions are

\[
\frac{k^3d^4}{2048}\le |L|\le131072\,k^3d^4,
\qquad
\frac{k^3d^{12}}{2048}\le\dim C\le131072\,k^3d^{12},
\qquad \dim D=d^8.
\]

The exact new values preserve their common dependence on \(b\) and \(f_H\).
With the internally proved bounds \(b\le d^{-2}\) and
\(df_H\le1+(81/128)^n\), the checked theorem
`Extensions.ObservationExactFourLab.optimized_exact_gap_bounds` gives

\[
F_+-F_-=(1-2b)(1-f_H)
 \ge\left(1-\frac2{d^2}\right)
      \left(1-\frac{1+(81/128)^n}{d}\right)>0
 \qquad(n\ge1).
\]

At \(n=1\), the displayed lower bound is exactly

\[
\left(1-\frac24\right)
\left(1-\frac{1+81/128}{2}\right)
=\frac12\cdot\frac{47}{256}=\frac{47}{512}.
\]

Thus the proved uniform conclusion includes the smallest terminal size
\(d=2\), for every \(k\ge3\). The fraction \(47/512\) is the arithmetic
specialization of the general statement; no additional separately checked
Lean declaration for that numerical specialization is claimed here.

This strengthens the previously certified coarse high/low bounds. Those
bounds remain correct and unchanged; comparing them separately did not
certify strict separation at \(n=1\). The exact formulas retain the common
code fidelity before estimating it, which yields the stronger conclusion.
This is a formalized consequence targeted by this packet, not an assertion
of scientific novelty.

## Completed verification record

| Check | Local | Separate hosted |
| --- | --- | --- |
| Strict rebuild of all 100 project modules | Passed, 457.372 s | Passed, 235.013 s |
| Fresh imported-proof kernel replay | Passed, 816.474 s | Passed, 443.552 s |
| Stored-type/body and allowed-axiom audit | Passed, 131.109 s | Passed, 71.506 s |
| Frozen-source and artifact binding | Passed | Passed |

The [completed-run comparison](verification/completed-run-comparison.json)
confirms identical theorem inventory bytes and all 108 protected source/checker
inputs. Both original runs report 1,176 public theorem statements (52 new and
1,124 reused), 2,760 inspected project declarations, and 2,756 raw proof roots
with 62,141 reachable declarations. The reachable axioms are exactly `propext`,
`Classical.choice` and `Quot.sound`; no reachable unsafe or partial declaration
is included. All three [source workflows](verification/source-workflow-results.json)
passed. The hosted synthetic merge has the same complete Git tree as the frozen
mathematical source.

The [claim register](claims.json), [original local records](verification/local-evidence/source-binding.json),
[original hosted records](verification/hosted-source-binding.json) and
[independent completed-evidence review](reviews/completed-evidence-independent-review.md)
retain the exact provenance. Separate source/semantic reviews under
[reviews/](reviews/) identify each reviewer's authored contributions and scope.
Original receipts remain unchanged; earlier failed and interrupted attempts
remain failed evidence. This is AI review, not independent human peer review.

If a later integration changes a protected mathematical or checker input, the
revised source needs its own checking evidence. The supervisor retains the
integration, scientific assessment and publication decisions.

## Standalone reproduction

The commands below reproduce the source checks in
[the dedicated workflow](../../.github/workflows/four-lab-exact-fidelity.yml),
[verify.py](verify.py) and
[run_raw_audit.py](verification-extra/run_raw_audit.py). The recorded runs above supply completed evidence; these commands allow a new replay. Use Linux x86-64 with Bash,
Git, Python 3.10 or newer, curl, tar and sha256sum; the hosted workflow uses
Ubuntu 24.04. Run the blocks in the same Bash session.

### 1. Obtain the exact source and its pinned source history

```bash
set -euo pipefail
proof_source_commit=4e405bbbfcf61368220246660906c034b6d247d0
git clone --no-checkout \
  https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions.git \
  four-lab-exact-fidelity-check
cd four-lab-exact-fidelity-check
git fetch --no-tags origin "$proof_source_commit" \
  76aeb0c4f84e9919bf46b914b50e2b95efa45afe \
  02ce4fcf8c394fa73c7caa250ad9c7529eb0437f \
  74e818eebaff252e0b3a43f116f5782aa0da1e73 \
  e215e5e7b592105079254634c57e9bf46d420b02 \
  c832b4ba6f676325a2af6d11d8016a1d9c134c1b
git checkout --detach "$proof_source_commit"
test "$(git rev-parse HEAD)" = "$proof_source_commit"
test "$(git rev-parse HEAD^{tree})" = a09b30cc3571520034329ccefea27bc2a16aa5ee
```

The historical objects are needed for native Git authentication of the
inherited sources in `UPSTREAM.json`. Checking out the frozen source
also selects its exact `lean-toolchain` and dependency manifest.

### 2. Prepare the locked compiler and dependency imports

```bash
if [[ ! -x "$HOME/.elan/bin/lake" ]]; then
  exact_elan_installer="$(mktemp -d)"
  curl -fsSL --retry 3 \
    https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz \
    -o "$exact_elan_installer/elan.tar.gz"
  printf '%s  %s\n' \
    797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 \
    "$exact_elan_installer/elan.tar.gz" | sha256sum --check
  tar xzf "$exact_elan_installer/elan.tar.gz" -C "$exact_elan_installer"
  "$exact_elan_installer/elan-init" -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1
mapfile -t exact_mathlib_roots < <(
  python3 research/four-lab-exact-fidelity/verify.py --mathlib-roots
)
((${#exact_mathlib_roots[@]} > 0))
lake exe cache get "${exact_mathlib_roots[@]}"
git diff --exit-code -- lake-manifest.json lakefile.toml lean-toolchain
```

The verifier requires Lean 4.33.1 at commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`, and every other manifest
dependency at its locked revision with clean tracked sources. The cache
roots are derived from the actual frozen import closure.

### 3. Run the main verifier, then the raw audit

Use new or empty output directories. Preserve earlier attempts and choose
new directory names for a retry. Do not use `python -O` or enable
`PYTHONOPTIMIZE`.

```bash
lake env python3 research/four-lab-exact-fidelity/verify.py \
  --output build/exact-fidelity-reproduction-main

lake env python3 research/four-lab-exact-fidelity/verification-extra/run_raw_audit.py \
  --proof-source-commit "$proof_source_commit" \
  --receipt build/exact-fidelity-reproduction-main/verification.json \
  --output build/exact-fidelity-reproduction-raw
```

The main verifier snapshots and compiles all 100 project modules with
`-DautoImplicit=false -DwarningAsError=true`, audits the actual imported
types and theorem axioms, and runs
`leanchecker --fresh -v Extensions.ObservationExactFidelityAudit`.
It records success only after that replay and its final source/snapshot
guards. With `set -euo pipefail`, the raw command above starts only after
the main command succeeds.

The separate raw audit traverses stored declaration types and proof bodies.
It authenticates the main source/configuration inputs and the raw
program/runner/workflow directly to `--proof-source-commit`, and guards
the compiled project inputs. Its own receipt never promotes a running or
failed main check to a passed replay.

An existing dependency cache may instead be supplied to the main verifier
using `--deps-root /absolute/path/to/packages` or `FOURLAB_DEPS_ROOT`.
It must satisfy the same locked revisions and cleanliness checks; the
correct Lean and leanchecker must remain on `PATH`. The raw runner uses
the import paths recorded by the main receipt.

### 4. Preserve and interpret the checking evidence

Both output directories must contain `verification.json` with
`"result": "passed"`. Preserve their JSON, text and log files. The main
`theorems.json` and `ObservationExactFidelityAudit.log` retain the
actual compiled statements and theorem axiom lists; `fresh-kernel.log`
records the separate replay. The raw `RawAxiomAudit.log` and receipt
record the traversed roots, reachable declarations and resulting axiom set.
Receipts retain commands, stage results, timings and hashes. Earlier
successful stages inside an interrupted or failed run are insufficient.

The main receipt deliberately leaves `proof_source_commit` null and
records checkout/input identities. The raw runner's explicit frozen-commit
authentication, followed by source/artifact binding and independent evidence
review, establishes the published association. Preserve the original
receipts; do not rewrite their historical identity fields.

The project sources are rebuilt, while pinned compiled dependency imports
are reused. This procedure does not rebuild every dependency from source or
authenticate every dependency cache object by such a rebuild. Fresh replay
uses a separate process with the same Lean kernel, not an independently
implemented kernel. The raw traversal is independent of exported axiom
metadata, but its program, Lean runtime and imported `ConstantInfo`
representation remain in its trust boundary.

## Completion boundary and coordination


The completed scope is exact core and complementary-label fidelity
optimality, its finite erasure value identity, and its composition with the
same four-laboratory family. The universal physical label lower bound
inherited from PR28 applies to the specified complementary construction
with a nonempty terminal-bit index type, full row rank, strictly positive
normalized labels, false mass at most \(\delta\) with \(0<\delta\le1/4\),
and actual four-frame blindness through \(k\ge5\). The internally selected
same-source family and its matching bounds above hold from \(k\ge3\);
these are distinct quantified statements.
This packet does not add physical moment necessity at \(k=3,4\), establish
unrestricted quantum dimension optimality, or turn a nonzero
\((k+1)\)-copy signal into a fixed-error discrimination guarantee. General
measurable-policy representation, a full joint quantum-record/erasure
equivalence, and later estimation claims remain separate.

No claim of whole-manuscript formalization, novelty, independent human peer
review or publication readiness follows from this bounded result. The
original manuscript and previous proof/evidence packets remain unchanged.
Repetition-types and the Bell strong converse remain with their current
researchers; this packet does not duplicate their reserved work.

Willy Nilsson directs and orchestrates. ChatGPT performs the mathematical
and technical work and internal review. The research supervisor retains
integration, scientific assessment and external publication decisions.
