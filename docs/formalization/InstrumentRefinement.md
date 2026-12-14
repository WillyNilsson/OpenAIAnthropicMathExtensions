# Finite Kraus outcome refinement

## Question and exact result

`Extensions/InstrumentRefinement.lean` treats a finite family of actual rectangular complex Kraus matrices K_z from a helper input E to a helper output H, with sum K_z* K_z = I. It refines each outcome z by measuring the output basis h. The resulting scalar Kraus coefficient is K_z(h,e).

The refinement is complete on the full input space. On an arbitrary finite ancillary system and arbitrary input density matrix, the coarse terminal density after discarding the helper output equals the sum of the refined scalar post-states. Positive normalized inputs therefore yield positive refined states with total trace one. This includes mixed inputs and entanglement with the ancillary register.

## Meaning and remaining scope

The construction is an additional allowed local measurement, with its fine outcome retained or forgotten as required. The exact density equality proves that forgetting that fine outcome recovers the original coarse terminal density. It does not by itself prove a mixed-state entanglement measure's convexity, a refinement monotonicity theorem for an unspecified score, or a full reduction of arbitrary adaptive LOCC trees. Those remain distinct from this finite instrument identity. The output alphabet H is a common finite type for all coarse outcomes; outcome-dependent dimensions require a separate padding step.

The module uses the actual `HelperMeasurement.postState` rule and preserves its complete-positivity and trace-preservation correspondence. It supplies a reusable operational refinement interface; no new paper or originality claim is attached.

## Verification and ownership

Mathematical formalization and technical work: OpenAI ChatGPT. Research direction and orchestration: Willy Nilsson. Strict compilation passed with Lean 4.33.1, the unchanged dependency pins and warnings as errors, and emitted the compiled object. Source SHA-256: `c1dbc695d5ea3e13d51e69f677811279ecfe0f769b4d912076282af4cc65c705`. The module has six public theorems. The compiled union axiom scan, aggregate fresh replay and manuscript claim-map integration belong to the supervisor release and remain separate gates.

A separate ChatGPT workstream reviewed the conjugation, support, completion and partial-trace arguments and found no conceptual defect. This is AI review; compilation and compiled axiom inspection are separate gates, and no independent human expert review is claimed.
