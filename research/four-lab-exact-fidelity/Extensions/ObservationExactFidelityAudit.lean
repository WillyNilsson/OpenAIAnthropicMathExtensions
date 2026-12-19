import Lean
import Extensions.ObservationErasureProfile
import Extensions.ObservationExactCoreOptimum
import Extensions.ObservationExactFourLab

/-! Inspect every imported project declaration, including private and generated
ones, then report actual public theorem types and their recursive axioms.
This audit and the fresh replay cover the combined old/new/upstream closure. -/

open Lean Elab Command

namespace Extensions.ObservationExactFidelityAudit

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
#print Extensions.ObservationExactCoreOptimum.CoreChannel

set_option pp.explicit true in
#print Extensions.ObservationExactCoreOptimum.coreBellValues

set_option pp.explicit true in
#print Extensions.ObservationExactLabelFidelity.bellValues

set_option pp.explicit true in
#print Extensions.ObservationExactLabelFidelity.ExactBellOptimum

set_option pp.explicit true in
#print Extensions.ObservationExactFourLab.ExactFourLabCertificate

set_option pp.explicit true in
#print Extensions.ObservationErasureProfile.erasedColumns

set_option pp.explicit true in
#print Extensions.ObservationErasureProfile.erasureGuessProbability

set_option pp.explicit true in
#print Extensions.ObservationErasureProfile.erasureSuccess

set_option pp.explicit true in
#print Extensions.ObservationErasureProfile.halfErasureSuccess

set_option pp.explicit true in
#check Extensions.ObservationExactDecoder.decode_type_one_core_apply

set_option pp.explicit true in
#check Extensions.ObservationExactDecoder.bellOverlap_decode_codedCore

set_option pp.explicit true in
#check Extensions.ObservationExactIntegralDecoder.highMap_localIntegralClosure

set_option pp.explicit true in
#check Extensions.ObservationExactCoreOptimum.coreMap_exact

set_option pp.explicit true in
#check Extensions.ObservationExactCoreOptimum.codedCore_ppt_bound

set_option pp.explicit true in
#check Extensions.ObservationExactCoreOptimum.codedCore_finiteLOCC_maximum

set_option pp.explicit true in
#check Extensions.ObservationExactCoreOptimum.codedCore_localIntegralClosure_maximum

set_option pp.explicit true in
#check Extensions.ObservationExactCoreOptimum.codedCore_ppt_maximum

set_option pp.explicit true in
#check Extensions.ObservationExactLabelFidelity.labelled_exact_optimum

set_option pp.explicit true in
#check Extensions.ObservationExactLabelFidelity.real_sources_exact_optima

set_option pp.explicit true in
#check Extensions.ObservationExactLabelFidelity.ExactBellOptimum.finiteLOCC_maximum

set_option pp.explicit true in
#check Extensions.ObservationExactLabelFidelity.ExactBellOptimum.localIntegralClosure_maximum

set_option pp.explicit true in
#check Extensions.ObservationExactLabelFidelity.ExactBellOptimum.ppt_maximum

set_option pp.explicit true in
#check Extensions.ObservationErasureProfile.erasureGuessProbability_eq_rank

set_option pp.explicit true in
#check Extensions.ObservationErasureProfile.erasureGuessProbability_le

set_option pp.explicit true in
#check Extensions.ObservationErasureProfile.randomized_erasure_guess_le

set_option pp.explicit true in
#check Extensions.ObservationErasureProfile.shifted_erasure_guess_probability

set_option pp.explicit true in
#check Extensions.ObservationErasureProfile.erasureSuccess_eq_character_count

set_option pp.explicit true in
#check Extensions.ObservationErasureProfile.halfErasureSuccess_eq_rank_average

set_option pp.explicit true in
#check Extensions.ObservationErasureProfile.halfErasureSuccess_eq_totalWeight

set_option pp.explicit true in
#check Extensions.ObservationErasureProfile.bellOverlap_decode_type_one_eq_halfErasure

set_option pp.explicit true in
#check Extensions.ObservationExactFourLab.optimized_exact_gap_bounds

set_option pp.explicit true in
#check Extensions.ObservationExactFourLab.exists_fourLab_exact_fidelity

end Extensions.ObservationExactFidelityAudit
