import Lean
import Extensions.ObservationErasureProfile
import Extensions.ObservationExactCoreOptimum
import Extensions.ObservationExactFourLab
import Extensions.ObservationEstimation

/-! Inspect every imported project declaration, including private and generated
ones, then report actual public theorem types and their recursive axioms.
This audit and the fresh replay cover the combined old/new/upstream closure. -/

open Lean Elab Command

namespace Extensions.ObservationEstimationAudit

run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut inspected := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`Extensions).isPrefixOf mod then continue
    IO.println ("MODULE " ++ mod.toString)
    for name in data.constNames do
      let some info := env.find? name | throwError "Cannot inspect {name}"
      if let .axiomInfo _ := info then throwError "Local axiom {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Disallowed dependency {ax} in {name}"
      inspected := inspected + 1
      unless info.isTheorem do continue
      if env.isProjectionFn name || name.isInternal || isPrivateName name then continue
      if isReservedName env name then continue
      if let .str parent "brecOn" := name then
        if let some (.inductInfo _) := env.find? parent then continue
      if let .str parent "congr_simp" := name then
        if env.contains parent then continue
      if let .str parent suffix := name then
        if suffix ∈ ["inj", "injEq", "sizeOf_spec"] then
          if let some (.ctorInfo _) := env.find? parent then continue
      let typ ← liftTermElabM do
        let fmt ← Meta.ppExpr info.type
        return fmt.pretty 100
      let row := Json.mkObj [
        ("module", toJson mod.toString),
        ("name", toJson name.toString),
        ("statement", toJson typ),
        ("axioms", toJson ((axs.map Name.toString).qsort (· < ·)))]
      IO.println ("AUDIT " ++ row.compress)
      count := count + 1
  if count == 0 then throwError "No public theorem found"
  IO.println s!"INSPECTED {inspected}"
  IO.println s!"TOTAL {count}"

set_option pp.instances false

set_option pp.explicit true in
#print Extensions.ObservationQuantumTesting.FinitePOVM

set_option pp.explicit true in
#print Extensions.ObservationQuantumTesting.IsDensity

set_option pp.explicit true in
#print Extensions.ObservationQuantumTesting.outcomeProbability

set_option pp.explicit true in
#print Extensions.ObservationQuantumTesting.successProbability

set_option pp.explicit true in
#print Extensions.ObservationHaarTesting.helperRotation

set_option pp.explicit true in
#print Extensions.ObservationLocalUnitaryOptimum.rotateC

set_option pp.explicit true in
#print Extensions.ObservationOneBitSource.oneBitCode

set_option pp.explicit true in
#print Extensions.ObservationOneBitSource.OneBitCertificate

set_option pp.explicit true in
#print Extensions.ObservationEstimation.ObservationSpace

set_option pp.explicit true in
#print Extensions.ObservationEstimation.HaarUnitary

set_option pp.explicit true in
#print Extensions.ObservationEstimation.repackUnitary

set_option pp.explicit true in
#check Extensions.ObservationEstimation.repackUnitary_val

set_option pp.explicit true in
#check Extensions.ObservationEstimation.helperView_rotateC_haar

set_option pp.explicit true in
#print Extensions.ObservationEstimation.observedHigh

set_option pp.explicit true in
#print Extensions.ObservationEstimation.conditionalHigh

set_option pp.explicit true in
#print Extensions.ObservationEstimation.FidelityEstimationCertificate

set_option pp.explicit true in
#check Extensions.ObservationQuantumTesting.sum_outcomeProbability_eq_one

set_option pp.explicit true in
#check Extensions.ObservationQuantumTesting.equal_inputs_one_success_le_half

set_option pp.explicit true in
#check Extensions.ObservationHaarTesting.jointTwirl_isDensity

set_option pp.explicit true in
#check Extensions.ObservationHaarTesting.jointConjugate_eq_copies_helperRotation

set_option pp.explicit true in
#check Extensions.ObservationHaarTesting.successProbability_jointTwirl

set_option pp.explicit true in
#check Extensions.ObservationLocalUnitaryOptimum.helperView_rotateC

set_option pp.explicit true in
#check Extensions.ObservationLocalUnitaryOptimum.rotateC_posSemidef

set_option pp.explicit true in
#check Extensions.ObservationLocalUnitaryOptimum.rotateC_trace

set_option pp.explicit true in
#check Extensions.ObservationLocalUnitaryOptimum.rotated_finiteLOCC_maximum

set_option pp.explicit true in
#check Extensions.ObservationLocalUnitaryOptimum.rotated_ppt_maximum

set_option pp.explicit true in
#check Extensions.ObservationOneBitSource.oneBitCode_fidelity

set_option pp.explicit true in
#check Extensions.ObservationOneBitSource.oneBit_value_bounds

set_option pp.explicit true in
#check Extensions.ObservationOneBitSource.exists_oneBit_certificate

set_option pp.explicit true in
#check Extensions.ObservationEstimation.observed_outcome_laws_eq

set_option pp.explicit true in
#check Extensions.ObservationEstimation.conditionalHigh_isDensity

set_option pp.explicit true in
#check Extensions.ObservationEstimation.estimation_success_sum_le_one

set_option pp.explicit true in
#check Extensions.ObservationEstimation.one_estimation_success_le_half

set_option pp.explicit true in
#check Extensions.ObservationEstimation.high_success_eq_haar_average

set_option pp.explicit true in
#check Extensions.ObservationEstimation.no_uniform_two_thirds_estimator

set_option pp.explicit true in
#check Extensions.ObservationEstimation.exists_fidelity_estimation_obstruction

