import Lean
import Extensions.ObservationFourLabThreshold
import Extensions.ObservationCodedFidelity

/-!
Inspect the compiled project environment, including private and generated
declarations. The exported theorem inventory is read from the environment;
no verification status is inferred from theorem-name searches in source text.
-/

open Lean Elab Command

namespace Extensions.ObservationFourLabAudit

run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut inspected := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`Extensions).isPrefixOf mod then continue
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

-- The default pretty-printer hides the copy index of jointTwirl. Print the
-- principal endpoint explicitly so Fin m and the whole helper remain visible.
-- Hide instance implementation bodies, while retaining every mathematical
-- type argument. Their full declarations are checked above and by the replay.
set_option pp.instances false

set_option pp.explicit true in
#check Extensions.ObservationFourLabBlindness.tagged_haar_blindness

set_option pp.explicit true in
#check Extensions.ObservationCodedLabels.coded_fourLab_geometry_blindness

set_option pp.explicit true in
#check Extensions.ObservationFourLabThreshold.coded_fourLab_threshold

set_option pp.explicit true in
#check Extensions.ObservationFourLabThreshold.coded_fourLab_hermitian_witness

set_option pp.explicit true in
#check Extensions.ObservationCodedDecoder.decode_type_zero_core

set_option pp.explicit true in
#check Extensions.ObservationCodedFidelity.rationalCorePlus_overlap_dimension_bound

end Extensions.ObservationFourLabAudit
