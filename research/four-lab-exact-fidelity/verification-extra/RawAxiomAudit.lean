import Lean
import Extensions.ObservationExactFidelityAudit

/-!
Supplemental executable audit of the frozen combined proof environment.

This program does not call `collectAxioms`, `Expr.foldConsts`, or an exported
axiom-metadata extension. Every imported `Extensions` declaration is a root,
including private/generated declarations and the frozen audit module. It walks
the actual `ConstantInfo` types and stored values, using a single global visited
set so mutual cycles cannot hide an axiom through an incomplete per-root cache.

All expression constructors are handled explicitly. Projection parent names and
the types of primitive literals are included; annotations and universe levels
are not proof terms. Inductives, constructors, recursor rules, and mutual-block
names are followed. Following non-kernel mutual metadata is conservative.
Unsafe and partial declarations are not skipped by this dependency audit.

This is an executable inspection, not an independently verified algorithm or a
replacement for the fresh kernel replay. It trusts the imported ConstantInfo
representation, Lean runtime, and this program. Missing constants and open
metavariable/free-variable expressions cause failure. The permitted axiom names
are checked after collecting their union over the entire reachable graph.
-/

open Lean Elab Command

namespace FourLabExactFidelityVerificationExtra.RawAxiomAudit

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

/-- Read expression nodes directly, including dependency names in projections. -/
private partial def expressionNames (expression : Expr) : Except String NameSet := do
  let mut pending := [expression]
  let mut visited : ExprSet := {}
  let mut names : NameSet := {}
  while !pending.isEmpty do
    let node :: rest := pending | break
    pending := rest
    if visited.contains node then continue
    visited := visited.insert node
    match node with
    | .bvar _ => pure ()
    | .fvar name => throw s!"Unexpected free variable {name.name}"
    | .mvar name => throw s!"Unexpected metavariable {name.name}"
    | .sort _ => pure ()
    | .const name _ => names := names.insert name
    | .app fn arg => pending := fn :: arg :: pending
    | .lam _ domain body _ => pending := domain :: body :: pending
    | .forallE _ domain body _ => pending := domain :: body :: pending
    | .letE _ type value body _ => pending := type :: value :: body :: pending
    | .lit (.natVal _) => names := names.insert `Nat
    | .lit (.strVal _) => names := names.insert `String
    | .mdata _ body => pending := body :: pending
    | .proj parent _ body =>
      names := names.insert parent
      pending := body :: pending
  return names

private def addExpression (names : NameSet) (expression : Expr) : Except String NameSet := do
  return names ++ (← expressionNames expression)

/-- Exhaustive ConstantInfo traversal; no cached axiom/dependency summaries. -/
private def dependencies (info : ConstantInfo) : Except String NameSet := do
  let mut names ← expressionNames info.type
  match info with
  | .axiomInfo _ => pure ()
  | .defnInfo value =>
    names ← addExpression names value.value
    names := names ++ .ofList value.all
  | .thmInfo value =>
    names ← addExpression names value.value
    names := names ++ .ofList value.all
  | .opaqueInfo value =>
    names ← addExpression names value.value
    names := names ++ .ofList value.all
  | .quotInfo _ => pure ()
  | .inductInfo value =>
    names := names ++ .ofList value.all ++ .ofList value.ctors
  | .ctorInfo value => names := names.insert value.induct
  | .recInfo value =>
    names := names ++ .ofList value.all
    for rule in value.rules do
      names := names.insert rule.ctor
      names ← addExpression names rule.rhs
  return names

private structure Scan where
  visited : NameSet := {}
  axioms : NameSet := {}
  quotientPrimitives : NameSet := {}
  unsafeCount : Nat := 0
  partialCount : Nat := 0

private partial def scan (env : Environment) (roots : Array Name) : Except String Scan := do
  let mut pending := roots.toList
  let mut state : Scan := {}
  while !pending.isEmpty do
    let name :: rest := pending | break
    pending := rest
    if state.visited.contains name then continue
    let some info := env.checked.get.find? name
      | throw s!"Reachable constant is unavailable: {name}"
    if info.name != name then
      throw s!"ConstantInfo name mismatch: {name} versus {info.name}"
    state := { state with visited := state.visited.insert name }
    if info.isUnsafe then state := { state with unsafeCount := state.unsafeCount + 1 }
    if info.isPartial then state := { state with partialCount := state.partialCount + 1 }
    match info with
    | .axiomInfo value => state := { state with axioms := state.axioms.insert value.name }
    | .quotInfo value =>
      state := { state with quotientPrimitives := state.quotientPrimitives.insert value.name }
    | _ => pure ()
    let children ← match dependencies info with
      | .ok names => pure names
      | .error error => throw s!"In declaration {name}: {error}"
    for child in children do
      if !state.visited.contains child then pending := child :: pending
  return state

private def sortedNames (names : NameSet) : Array String :=
  (names.toArray.map Name.toString).qsort (· < ·)

run_cmd do
  let env ← getEnv
  if env.header.moduleNames.size != env.header.moduleData.size then
    throwError "Imported module names/data length mismatch"
  let mut roots : NameSet := {}
  let mut modules : Array String := #[]
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    if !(`Extensions).isPrefixOf moduleName then continue
    modules := modules.push moduleName.toString
    let names := data.constNames.qsort Name.lt
    for name in names do roots := roots.insert name
    IO.println ("RAW_ROOTS " ++ (Json.mkObj [
      ("module", toJson moduleName.toString),
      ("names", toJson (names.map Name.toString))]).compress)
  if roots.isEmpty then throwError "No imported project declarations found"
  let result ← match scan env roots.toArray with
    | .ok state => pure state
    | .error error => throwError "{error}"
  let axioms := sortedNames result.axioms
  IO.println ("RAW_SUMMARY " ++ (Json.mkObj [
    ("modules", toJson (modules.qsort (· < ·))),
    ("root_declarations", toJson roots.size),
    ("reachable_declarations", toJson result.visited.size),
    ("reachable_axioms", toJson axioms),
    ("quotient_primitives", toJson (sortedNames result.quotientPrimitives)),
    ("unsafe_declarations_included", toJson result.unsafeCount),
    ("partial_declarations_included", toJson result.partialCount)]).compress)
  for axiomName in result.axioms do
    unless allowedAxioms.contains axiomName do
      throwError "Disallowed raw-body axiom dependency {axiomName}"
  IO.println "RAW_AXIOM_AUDIT_PASSED"

end FourLabExactFidelityVerificationExtra.RawAxiomAudit
