# Claim map: actual finite-copy fidelity estimation

## Verification state

This map describes the intended statements in the current development
checkpoint. Full strict source verification, fresh kernel replay and the
reachable-body audit are pending. A theorem name in this map is not itself
a completed verification receipt.

## Manuscript and exact mathematical object

The source is the paragraph **A sample lower bound with just one growing
laboratory** in `research/observation-thresholds/observation.tex`, at discovery
commit `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3`. Its SHA-256 is
`ced37caaa697c3668fd0102afe3f9f89e934874f296e6e305b7d3f1e82e638cc`.
The fetched current discovery branch has the same manuscript bytes.

The code is the actual one-by-one identity matrix over `ZMod 2`, with one
terminal phase bit and one helper-record coordinate. Its proved core
fidelity is

\[
 f_H=\frac{1+1/2}{2}=\frac34.
\]

For every integer \(k\ge3\), the real-label existence theorem supplies a
finite label type, strictly positive weights summing to one, complementary
type assignments, exact signed-moment cancellation through \(k\), a nonzero
next signed moment, and false-label mass \(b\le1/16\). The source matrices
are the inherited `realHighSource` and `realLowSource` with that same code
and those same labels. Their exact known-source values are

\[
F_+=1-\frac b4\ge\frac{63}{64},\qquad
F_-=\frac34+\frac b4\le\frac{49}{64},\qquad
F_+-F_-\ge\frac7{32}>\frac15.
\]

The terminal dimensions are two, helper D has dimension four, and helper C
has dimension \(4\ell\le134217728\,k^3\). This specializes the one-bit code;
it does not substitute the earlier optimized family with four raw columns,
whose helper D would have a different dimension.

## Observation and estimand

One unknown unitary acts on the entire C register, including its label.
That same unitary is held fixed across all \(m\) copies. All other systems
are retained. `helperView` and `ObservationSpace` only permute tensor
factors; they do not discard systems. The conditional input is the tensor
power of the actual `rotateC` source, and the averaged input is the actual
matrix-valued Haar integral `jointTwirl`.

The estimand is the known-source Bell conversion optimum of the underlying
source at its actual frame. `rotated_finiteLOCC_maximum` identifies the same
value on every C-unitary orbit member, by a concrete inverse C-local
preprocessing operation followed by the old decoder, and a matching
universal PPT upper bound. This is separate from the Bell optimum of the
Haar-averaged observation matrix.

The inherited `FiniteLOCC` syntax is the specified finite adaptive grammar
on the grouped cut \(BD\mid AC\). The concrete attaining operation factors
through the original four laboratories; the upper bound applies to the
larger actual CP/TP/completely-PPT-preserving channel class. No unrestricted
measurable-policy representation theorem is used.

## Declaration mapping

All names below have the prefix `Extensions.`.

| Step | Declaration | Precise content |
| --- | --- | --- |
| Actual quantum measurement | `ObservationQuantumTesting.FinitePOVM` | Positive semidefinite effects on the full copied input space, summing to identity. |
| Born probabilities | `ObservationQuantumTesting.outcomeProbability_nonneg`, `sum_outcomeProbability_eq_one` | Nonnegative probabilities and total mass one follow from the literal matrices. |
| Two-point testing argument | `ObservationQuantumTesting.equal_inputs_one_success_le_half` | Equal density matrices and separated target intervals imply one success probability is at most one half, for one common POVM and report. |
| Normalized observation experiment | `ObservationHaarTesting.jointTwirl_isDensity` | Positivity and trace one of the Haar-averaged copied state are derived from the source. |
| Persistent frame | `ObservationHaarTesting.jointConjugate_eq_copies_helperRotation` | A collective conjugation is the tensor-copy matrix of one fixed rotated source. |
| Physical meaning of averaged success | `ObservationHaarTesting.successProbability_jointTwirl` | Born success on the averaged state equals Haar-average conditional Born success. |
| Source basis transport | `ObservationLocalUnitaryOptimum.helperView_rotateC`, `labelCut_rotateC` | The observation and conversion index orders refer to the same actual C-local rotation. |
| Orbit-invariant target | `ObservationLocalUnitaryOptimum.rotated_finiteLOCC_maximum`, `rotated_ppt_maximum` | Actual attained maxima for every helper frame, without an invariance premise. |
| Fixed small code | `ObservationOneBitSource.oneBitCode_fidelity` | The actual one-bit identity code has core optimum \(3/4\). |
| Source family | `ObservationOneBitSource.exists_oneBit_certificate` | Internally selected labels, literal density matrices, geometry, observation threshold, exact optima and dimensions. |
| Full measured law | `ObservationEstimation.observed_outcome_laws_eq` | Every fixed finite collective POVM has the same entire outcome law through \(k\) copies. |
| Quantitative estimation obstruction | `ObservationEstimation.estimation_success_sum_le_one`, `one_estimation_success_le_half` | At tolerance \(1/10\), the two actual success probabilities sum to at most one, so one is at most \(1/2\). |
| Fixed-frame interpretation | `ObservationEstimation.high_success_eq_haar_average`, `low_success_eq_haar_average` | The success quantities are averages over copies of actual rotated source matrices. |
| Uniform guarantee excluded | `ObservationEstimation.no_uniform_two_thirds_estimator` | The same POVM and report cannot achieve success at least \(2/3\) for both candidates at every fixed C frame. |
| Complete finite endpoint | `ObservationEstimation.exists_fidelity_estimation_obstruction` | For every \(k\ge3\), all source, operation, dimension and statistical premises are discharged internally. |

## Quantifiers and limits

The measurement is an arbitrary finite-outcome collective POVM on every
laboratory and every available copy. The same measurement and real-valued
reporting map apply to both source hypotheses and do not depend on the
hidden frame. There is no locality, product-measurement or projective-only
restriction on the observation.

The main probability conclusion is a Haar-average statement: at least one
candidate has success probability at most one half. It does not assert
that every individual frame is hard for every measurement. The separately
stated uniform-guarantee consequence follows by integrating a hypothesized
guarantee valid for every frame.

Accuracy events use the closed condition \(|\widehat F-F|\le1/10\).
The strict separation \(7/32>2/10\) makes those events disjoint. The result
therefore gives failure probability at least one half for one candidate,
not a strictly larger failure probability.

The finite theorem does not prove a measurable-output estimator
representation, isometric padding to every ambient C dimension, or the
subsequent linear-in-dimension concentration law. It provides the actual
finite source and probability statement underlying the manuscript's
cubic-dimension construction. The general observation manuscript and its
other estimation claims retain their individual verification boundaries.

Willy Nilsson directs and orchestrates. ChatGPT performs the mathematical
and technical work. Integration and external publication remain with the
research supervisor.
