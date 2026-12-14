import Lean
import Extensions.ObservationFourLabPolynomial

/-! Inspect every imported project declaration, including private and generated
ones, then report actual public theorem types and their recursive axioms.
This audit and the fresh replay cover the combined old/new/upstream closure. -/

open Lean Elab Command

namespace Extensions.ObservationLabelSizeAudit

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
#print Extensions.ObservationRealLabelConditions.LabelConditions

set_option pp.explicit true in
#print Extensions.ObservationRealLabelQuantum.RealFourLabCertificate

set_option pp.explicit true in
#print Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate

set_option pp.explicit true in
#check Extensions.ObservationRealLabelExistence.exists_real_labels

set_option pp.explicit true in
#check Extensions.ObservationRealLabelExistence.exists_fin_real_labels

set_option pp.explicit true in
#check Extensions.ObservationFourLabPolynomial.exists_fourLab_polynomial_separation

set_option pp.explicit true in
#check Extensions.ObservationRealLabelExistence.exists_node_curve

set_option pp.explicit true in
#check Extensions.ObservationLabelLagrange.coefficient_bound

set_option pp.explicit true in
#check Extensions.ObservationLabelMomentsExact.signed_nextMoment_pos

end Extensions.ObservationLabelSizeAudit
