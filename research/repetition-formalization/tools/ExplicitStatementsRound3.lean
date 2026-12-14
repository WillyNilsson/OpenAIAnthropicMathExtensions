import Extensions.RepetitionAudit

/-!
Supplementary explicit display of the round-three flagship theorem types and
the definitions identifying their actual physical domains. Run only against
the clean combined source snapshot after its primary verification passes.

This program reads imported ConstantInfo types and definition bodies. It changes
no scientific proof, primary auditor or fresh-replay input. The separately
hashed selection record lists the same theorem and definition names. Ordinary
types, fully explicit types, structural expressions, source modules, universes
and recursively collected axioms are retained. Definition bodies expose the
finite supported cost domain, actual Born image and complex separable states.

This is a display supplement, not another mathematical proof or kernel replay.
-/

open Lean Elab Command

namespace Extensions.RepetitionExplicitStatementsRound3

private def flagshipNames : Array Name := #[
  `Extensions.RepetitionTypeLaw.bounded_relative_entropy,
  `Extensions.RepetitionTypeLaw.type_probability_bounds,
  `Extensions.RepetitionPOVMOptima.physical_pair_variational_minimum,
  `Extensions.RepetitionPOVMOptima.rate_eq_physical_support_dual,
  `Extensions.RepetitionPositivePair.positive_pair_attained,
  `Extensions.RepetitionCountLaw.pairSingleton_count_gaussian_lower,
  `Extensions.RepetitionWernerRate.support_tilted_even,
  `Extensions.RepetitionWernerRate.tilted_separable_even_optimum,
  `Extensions.RepetitionWernerRate.support_antisymmetric_even,
  `Extensions.RepetitionWernerRate.antisymmetric_separable_even_optimum,
  `Extensions.RepetitionWernerRate.tendsto_tilted_root,
  `Extensions.RepetitionWernerRate.tendsto_antisymmetric_decayRate,
  `Extensions.RepetitionWernerRate.tendsto_tilted_explicitMoment,
  `Extensions.RepetitionWernerSharpness.exists_larger_coefficient_counterexample]

private def definitionNames : Array Name := #[
  `Extensions.RepetitionPOVMOptima.minCost,
  `Extensions.RepetitionPOVMOptima.finiteCosts,
  `Extensions.RepetitionPOVMOptima.typeMaximum,
  `Extensions.RepetitionPOVMOptima.physicalPairCosts,
  `Extensions.RepetitionPOVMOptima.physicalPairLaws,
  `Extensions.RepetitionPairDuality.pairCosts,
  `Extensions.RepetitionPairDuality.averageMarginal,
  `Extensions.RepetitionPairDuality.rate,
  `Extensions.RepetitionPairDuality.logMoment,
  `Extensions.RepetitionPairDuality.optimalMoment,
  `Extensions.RepetitionPairOptimizer.pairMoment,
  `Extensions.RepetitionPairOptimizer.targetScore,
  `Extensions.RepetitionPairFamily.family,
  `Extensions.RepetitionPOVM.outputSet,
  `Extensions.RepetitionPOVM.recordLinear,
  `Extensions.RepetitionPOVM.probability,
  `Extensions.RepetitionPOVM.outcomeEffect,
  `Extensions.RepetitionPOVM.tilted,
  `Extensions.RepetitionOperational.separableStates,
  `Extensions.RepetitionOperational.productPureStates,
  `Extensions.RepetitionOperational.productVector,
  `Extensions.RepetitionOperational.productScores,
  `Extensions.RepetitionOperational.support,
  `Extensions.RepetitionOperational.scoreFunctional,
  `Extensions.RepetitionGram.vecSq,
  `Extensions.RepetitionMeasurement.columnProduct,
  `Extensions.RepetitionPrefactor.copies,
  `Extensions.RepetitionRate.supportRoot,
  `Extensions.RepetitionRelativeEntropy.kl,
  `Extensions.RepetitionRelativeEntropy.Supports,
  `Extensions.RepetitionCountLaw.Counts,
  `Extensions.RepetitionCountLaw.wordCounts,
  `Extensions.RepetitionCountLaw.countLaw,
  `Extensions.RepetitionCountLaw.iid,
  `Extensions.RepetitionCountLaw.pairSingleton,
  `Extensions.RepetitionCountLaw.comparison,
  `Extensions.RepetitionPairFace.positiveSupport,
  `Extensions.RepetitionWernerBridge.tilted,
  `Extensions.RepetitionWernerBridge.antisymmetric,
  `Extensions.RepetitionWernerValues.antisymmetricValue,
  `Extensions.RepetitionWernerValues.tiltedValue,
  `Extensions.RepetitionWernerRate.tiltedMoment,
  `Extensions.RepetitionWernerRate.logSupportRate]

private def explicitOptions (opts : Options) : Options :=
  opts
    |>.setBool `pp.all true
    |>.setBool `pp.explicit true
    |>.setBool `pp.universes true
    |>.setBool `pp.fullNames true
    |>.setBool `pp.privateNames true
    |>.setBool `pp.notation false
    |>.setBool `pp.fieldNotation false
    |>.setBool `pp.match false
    |>.setBool `pp.structureInstances false
    -- With this Lean option, false exposes the coercion applications.
    |>.setBool `pp.coercions false
    |>.setBool `pp.beta false
    |>.setBool `pp.proofs true
    |>.setBool `pp.instances true
    |>.setBool `pp.deepTerms true
    |>.setBool `pp.motives.all true
    |>.setBool `pp.funBinderTypes true
    |>.setBool `pp.piBinderTypes true
    |>.setBool `pp.piBinderNames true
    |>.setBool `pp.piBinderNames.hygienic true
    |>.setBool `pp.unicode false
    |>.set `pp.maxSteps (1000000 : Nat)

run_cmd do
  let env ← getEnv
  for name in flagshipNames do
    let some info := env.find? name | throwError "Missing imported theorem {name}"
    unless info.isTheorem do throwError "Not a theorem: {name}"
    let some moduleIdx := env.getModuleIdxFor? name
      | throwError "Not an imported declaration: {name}"
    let moduleName := env.header.moduleNames[moduleIdx]!
    let axs ← collectAxioms name
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Disallowed recursive axiom {ax} in {name}"
    let statement ← liftTermElabM do
      return (← Meta.ppExpr info.type).pretty 100
    let explicitStatement ← liftTermElabM do
      withOptions explicitOptions do
        return (← Meta.ppExpr info.type).pretty 120
    let row := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("name", toJson name.toString),
      ("universe_parameters", toJson (info.levelParams.map Name.toString)),
      ("statement", toJson statement),
      ("explicit_statement", toJson explicitStatement),
      ("type_expr_repr", toJson ((repr info.type).pretty 120)),
      ("axioms", toJson ((axs.map Name.toString).qsort (· < ·)))]
    IO.println ("EXPLICIT " ++ row.compress)
  IO.println s!"TOTAL {flagshipNames.size}"
  for name in definitionNames do
    let some info := env.find? name | throwError "Missing imported definition {name}"
    let body ← match info with
      | .defnInfo value => pure value.value
      | .opaqueInfo value => pure value.value
      | _ => throwError "Not a stored definition: {name}"
    let some moduleIdx := env.getModuleIdxFor? name
      | throwError "Not an imported definition: {name}"
    let moduleName := env.header.moduleNames[moduleIdx]!
    let axs ← collectAxioms name
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Disallowed recursive axiom {ax} in {name}"
    let statement ← liftTermElabM do
      return (← Meta.ppExpr info.type).pretty 100
    let explicitStatement ← liftTermElabM do
      withOptions explicitOptions do
        return (← Meta.ppExpr info.type).pretty 120
    let value ← liftTermElabM do
      return (← Meta.ppExpr body).pretty 100
    let explicitValue ← liftTermElabM do
      withOptions explicitOptions do
        return (← Meta.ppExpr body).pretty 120
    let row := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("name", toJson name.toString),
      ("universe_parameters", toJson (info.levelParams.map Name.toString)),
      ("statement", toJson statement),
      ("explicit_statement", toJson explicitStatement),
      ("type_expr_repr", toJson ((repr info.type).pretty 120)),
      ("value", toJson value),
      ("explicit_value", toJson explicitValue),
      ("value_expr_repr", toJson ((repr body).pretty 120)),
      ("axioms", toJson ((axs.map Name.toString).qsort (· < ·)))]
    IO.println ("DEFINITION_EXPLICIT " ++ row.compress)
  IO.println s!"DEFINITION_TOTAL {definitionNames.size}"

end Extensions.RepetitionExplicitStatementsRound3
