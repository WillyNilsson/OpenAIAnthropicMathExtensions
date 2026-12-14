import Extensions.RepetitionAudit

/-!
Supplementary display of the seventeen flagship theorem types selected in
round2/REGISTRY_INTEGRATION.json. Run this file against the freshly compiled
combined source snapshot. It changes no proof declaration or primary audit.

Each row is read from the imported environment and contains the ordinary
statement, a fully explicit rendering, the structural Expr representation,
universe parameters, source module, and recursively collected axioms.
This is a statement-display tool, not another proof or a fresh kernel replay.
-/

open Lean Elab Command

namespace Extensions.RepetitionExplicitStatements

private def flagshipNames : Array Name := #[
  `Extensions.RepetitionTensorTheorem.positiveLocalNorm_localTensor,
  `Extensions.RepetitionTensorTheorem.complexLocalNorm_localTensor,
  `Extensions.RepetitionTensorTheorem.powerNorm_eq_pow,
  `Extensions.RepetitionTensorTheorem.positiveLocalNorm_copies,
  `Extensions.RepetitionTensorTheorem.complexLocalNorm_copies,
  `Extensions.RepetitionLaw.support_copies_le_pairValue,
  `Extensions.RepetitionLaw.pairValue_copies,
  `Extensions.RepetitionOperationalProduct.pairValue_localTensor,
  `Extensions.RepetitionComplexRate.tendsto_supportRoot_regularized,
  `Extensions.RepetitionComplexRate.operational_control_chain,
  `Extensions.RepetitionLaw.real_even_repetition,
  `Extensions.RepetitionRate.regularizedSupport_eq_pairValue,
  `Extensions.RepetitionRate.regularizedSupport_eq_sqrt_support_two,
  `Extensions.RepetitionTail.support_repetition_half_rpow,
  `Extensions.RepetitionTail.separable_repetition_half_rpow,
  `Extensions.RepetitionTail.tail_binary_relativeEntropy_closed,
  `Extensions.RepetitionTail.tail_eq_zero_of_support_zero]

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

end Extensions.RepetitionExplicitStatements
