import Lean
import Extensions
import Extensions.ObservationUnitaryHaar
import Extensions.ObservationTensorInvariant
import Extensions.ObservationPermutation
import Extensions.ObservationTensorBlocks
import Extensions.ObservationTensorHaar
import Extensions.RepetitionBlockContraction
import Extensions.RepetitionClassical
import Extensions.RepetitionComplexRate
import Extensions.RepetitionConditioning
import Extensions.RepetitionContraction
import Extensions.RepetitionConvex
import Extensions.RepetitionCovariance
import Extensions.RepetitionDeFinetti
import Extensions.RepetitionEffectBound
import Extensions.RepetitionFinite
import Extensions.RepetitionFiniteAssembly
import Extensions.RepetitionGram
import Extensions.RepetitionHaarMoment
import Extensions.RepetitionInsertion
import Extensions.RepetitionLaw
import Extensions.RepetitionLimit
import Extensions.RepetitionMarginal
import Extensions.RepetitionMeasurement
import Extensions.RepetitionMixed
import Extensions.RepetitionOperational
import Extensions.RepetitionOperationalProduct
import Extensions.RepetitionPolar
import Extensions.RepetitionPrefactor
import Extensions.RepetitionPurification
import Extensions.RepetitionQuantumMixture
import Extensions.RepetitionRamsey
import Extensions.RepetitionRate
import Extensions.RepetitionSelection
import Extensions.RepetitionSquareRoot
import Extensions.RepetitionStateSpace
import Extensions.RepetitionSymmetric
import Extensions.RepetitionTail
import Extensions.RepetitionTensorPower
import Extensions.RepetitionTensorTheorem
import Extensions.RepetitionTomography
import Extensions.RepetitionTraceNorm
import Extensions.RepetitionUniversal
import Extensions.RepetitionVectorized

import Extensions.RepetitionAttainment
import Extensions.RepetitionCountBounds
import Extensions.RepetitionCountConditional
import Extensions.RepetitionCountDiagonal
import Extensions.RepetitionCountEnvironment
import Extensions.RepetitionCountLatent
import Extensions.RepetitionCountLaw
import Extensions.RepetitionCountLocal
import Extensions.RepetitionCountMultinomial
import Extensions.RepetitionCountParity
import Extensions.RepetitionCountPushforward
import Extensions.RepetitionCountRestriction
import Extensions.RepetitionCountStirling
import Extensions.RepetitionCountTilt
import Extensions.RepetitionCountUniform
import Extensions.RepetitionEntropyRemainder
import Extensions.RepetitionIidMoments
import Extensions.RepetitionPOVM
import Extensions.RepetitionPOVMClosure
import Extensions.RepetitionPOVMCompare
import Extensions.RepetitionPOVMEntropy
import Extensions.RepetitionPOVMFaithful
import Extensions.RepetitionPOVMOptima
import Extensions.RepetitionPOVMPair
import Extensions.RepetitionPOVMProducts
import Extensions.RepetitionPOVMRestriction
import Extensions.RepetitionPOVMState
import Extensions.RepetitionPairDuality
import Extensions.RepetitionPairFace
import Extensions.RepetitionPairFamily
import Extensions.RepetitionPairOptimizer
import Extensions.RepetitionPositivePair
import Extensions.RepetitionRelativeEntropy
import Extensions.RepetitionTypeLaw
import Extensions.RepetitionTypeRemainder
import Extensions.RepetitionTypeSites
import Extensions.RepetitionWernerBridge
import Extensions.RepetitionWernerRate
import Extensions.RepetitionWernerSharpness
import Extensions.RepetitionWernerValues

/-!
Audit the compiled union of the existing root and the complete repetition packet.
Every project declaration, including private and generated declarations, is
checked for recursive axiom dependencies. Public theorem statements are
reported from the actual environment, not inferred from source-name searches.
-/

open Lean Elab Command

namespace Extensions.RepetitionAudit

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

end Extensions.RepetitionAudit
