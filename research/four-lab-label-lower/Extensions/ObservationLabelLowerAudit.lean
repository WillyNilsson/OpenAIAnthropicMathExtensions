import Lean
import Extensions.ObservationPhysicalLabelOptimality

/-! Inspect every imported project declaration, including private and generated
ones, then report actual public theorem types and their recursive axioms.
This audit and the fresh replay cover the combined old/new/upstream closure. -/

open Lean Elab Command

namespace Extensions.ObservationLabelLowerAudit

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
#print Extensions.ObservationLabelAdmissible.MomentFamily

set_option pp.explicit true in
#print Extensions.ObservationLabelAdmissible.FeasibleCount

set_option pp.explicit true in
#print Extensions.ObservationLabelAdmissible.ExactFeasibleCount

set_option pp.explicit true in
#print Extensions.ObservationRealLabelConditions.LabelConditions

set_option pp.explicit true in
#print Extensions.ObservationFourLabPolynomial.OptimizedFourLabCertificate

set_option pp.explicit true in
#check Extensions.ObservationFourLabPolynomial.exists_fourLab_polynomial_separation

set_option pp.explicit true in
#check Extensions.ObservationChebyshevCutoff.cutoff_eval_bounds

set_option pp.explicit true in
#check Extensions.ObservationLabelLowerBound.label_count_lower_bound

set_option pp.explicit true in
#check Extensions.ObservationLabelOptimality.exists_minimum_count_bounds

set_option pp.explicit true in
#check Extensions.ObservationLabelOptimality.exists_exact_minimum_count_bounds

set_option pp.explicit true in
#check Extensions.ObservationLabelOptimality.exists_fourLab_with_matching_label_bounds

set_option pp.explicit true in
#check Extensions.ObservationLabelOptimality.helper_dimension_lower_bound

set_option pp.explicit true in
#check Extensions.ObservationLabelOptimality.operational_label_count_lower

set_option pp.explicit true in
#print Extensions.ObservationMomentNecessity.FourFrameBlindThrough

set_option pp.explicit true in
#print Extensions.ObservationPhysicalLabelOptimality.PhysicalFeasibleCount

set_option pp.explicit true in
#print Extensions.ObservationPhysicalLabelOptimality.ExactPhysicalFeasibleCount

set_option pp.explicit true in
#check Extensions.ObservationFourFrameReduction.fourTwirl_eq_of_helperView_jointTwirl_eq

set_option pp.explicit true in
#check Extensions.ObservationMomentSufficiency.label_card_ge_order

set_option pp.explicit true in
#check Extensions.ObservationMomentSufficiency.fourFrameBlindThrough_of_momentFamily

set_option pp.explicit true in
#check Extensions.ObservationCrossingMomentNecessity.signedMoment_two_three_of_fourTwirl_eq

set_option pp.explicit true in
#check Extensions.ObservationMomentNecessity.higher_moments_of_blindThrough

set_option pp.explicit true in
#check Extensions.ObservationPhysicalLabelOptimality.fourFrameBlindThrough_iff_moments

set_option pp.explicit true in
#check Extensions.ObservationPhysicalLabelOptimality.physical_label_count_lower_bound

set_option pp.explicit true in
#check Extensions.ObservationPhysicalLabelOptimality.exists_physical_minimum_count_bounds

set_option pp.explicit true in
#check Extensions.ObservationPhysicalLabelOptimality.exists_exact_physical_minimum_count_bounds

set_option pp.explicit true in
#check Extensions.ObservationPhysicalLabelOptimality.exists_fourLab_exact_threshold_with_matching_bounds

end Extensions.ObservationLabelLowerAudit
