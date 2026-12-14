# Proof dependencies and formal coverage

This map describes the revised manuscripts. An arrow means that a later claim uses the earlier result. It does not imply that either result has been formally verified. The exact compiled assumptions are in the Lean source and its coverage ledger.

## Two-test manuscript

```mermaid
flowchart TD
  A["Ramsey selection and universal covariance"] --> B["Finite disjoint-block Gram inequality"]
  B --> C["Asymptotic exponential bound"]
  C --> D["Exact positive-tensor multiplicativity"]
  E["Lean: asymptotic-to-finite bridge"] --> D
  D --> F["Purification and repetition bounds"]
  F --> G["Real-test two-copy and type laws"]
  G --> H["Separable Werner curve"]
  I["Recovery resolvent and finite pinching defect"] --> J["Dimension-free CEMI bounds"]
  F --> J
```

The recovery-resolvent inequality is proved without invoking the tensor theorem. The dimension-free CEMI consequence then uses both. This separation is useful for review: an objection to the tensor argument need not automatically invalidate the independently stated memory inequality.

| Result | Main written location | Formal status in this package |
|---|---|---|
| Positive local testers suffice, including arbitrary complex residual matrices | Expanded tensor proof | Written proof; finite diagnostics |
| Common-subset approximation with explicit error | Expanded tensor proof | Written proof |
| Universal covariance and reverse square-root comparison | Expanded tensor proof | Written proof; finite diagnostics |
| Multi-site contraction and finite Gram bound | Expanded tensor proof | Written proof; new two-site diagnostics |
| Supermultiplicative asymptotic rigidity | `RepetitionBridge.lean` | Fully proved for the explicit quantified sequence hypotheses |
| Quantum instance satisfies that asymptotic premise | Expanded tensor proof | Written proof; not imported into the Lean sequence theorem |
| Repetition, Chernoff concentration, and real even-copy law | Revised two-test paper | Written consequences |
| Recovery/resolvent information inequality | Revised paper and `reviews/memory_refinement.md` | Written proof; numerical factor-order checks |
| Full-trace-norm CEMI faithfulness and entropy comparison | Revised two-test paper | Written consequences |
| Complex trace–Hilbert–Schmidt inequality | `WernerTwoCopy.trace_hilbert_schmidt` | Fully proved for arbitrary finite complex square matrices |
| Scalar two-copy maximum and switch | Other `WernerTwoCopy` theorems | Fully proved under the displayed scalar constraints |
| Matrix contractions yield those constraints and realize endpoints | Revised two-test paper | Written quantum identification |
| Type asymptotics and full separable Werner curve | Revised two-test paper | Written proof; scalar/numerical checks |

## Noisy-Bell manuscript

```mermaid
flowchart TD
  A["PPT channel reduction and off-support completion"] --> B["Exact finite Fourier-budget program"]
  B --> C["Rational primal and dual certificates"]
  D["Lean: generic dual inequality"] --> C
  B --> E["Scalar obstacle converse"]
  F["Positive-polynomial approximation theorem"] --> G["Mean constraint and Fourier bound"]
  G --> H["Positive filtering to a product law"]
  H --> I["Asymptotic formation formula"]
  E --> I
```

The finite theorem is independently useful. Its correctness does not rely on the analytic cost formula. Conversely, success of the finite certificate scripts does not prove that the asymptotic upper and lower bounds meet.

| Result | Coverage |
|---|---|
| Exact finite quantum optimal-error identification | Written proof with off-support completion retained |
| Generic real dual-overlap certificate | Six new formal lemmas in `FormationCertificate.lean`, including the scalar completion weight |
| Krawtchouk construction and all 40 data certificates | New exact-rational Python implementation, independent of original code |
| Scalar completion-block examples | 114 exact rational examples |
| Subharmonic obstacle and strong converse | Written analytic proof |
| Positive-coefficient polynomial existence | Cited published theorem plus the manuscript's application |
| Mean adjustment and positive trigonometric filter | Integrated written construction |
| End-to-end asymptotic quantum cost | Complete proposed written argument; no end-to-end Lean theorem |

## General PPT computability

The separate manuscript follows: finite PPT test program → effective upper-envelope iteration → analytic inverse approximation → positive-power operator test → subexponential-success booster → reliable distillation at a strict lower rate → matching upper/lower searches. The weighted \(\bar\partial\) and Hermitian positivity theorems are published external inputs. The smoothing and probability booster are new proposed analytic/operational lemmas. They do not acquire a formal certificate from the finite Lean additions.

## Original formal results

The original 17 modules cover finite constructions and inequalities in topology, spectra, feedback, catalysts, privacy, and related examples. Their original statement-level coverage documents are retained with the clean formal project. `Transfer.lean` proves an implication with an explicit external Werner premise. Its axiom audit verifies the implication; it does not prove that premise or replace a missing upstream theorem import.
