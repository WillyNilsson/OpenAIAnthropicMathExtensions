import Lean
import CertifiedEntropy

open Lean Elab Command
#print Extensions.Entropy.info
#print Extensions.Entropy.mean
#print Extensions.Entropy.variance
#check LogApplication.oneSixth
#print Extensions.Entropy.Exceptional
#print Extensions.Entropy.zWeight
#print Extensions.Entropy.zMean
#print Extensions.Entropy.zVariance
#print Extensions.Entropy.zPair
#check Extensions.Entropy.zFormula
#check LogApplication.coins
#check LogApplication.reciprocalZ
#print Extensions.Entropy.zCapacity
#check Extensions.Entropy.z_maximizer
#check Extensions.Entropy.z_capacity_eq
#check LogApplication.capacityVariance

run_cmd do
  for n in [`OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs,
            `LogApplication.transfer, `LogApplication.input_from_source, `LogApplication.oneSixth,
            `Extensions.Entropy.zFormula, `LogApplication.coins, `LogApplication.reciprocalZ,
            `Extensions.Entropy.z_maximizer, `Extensions.Entropy.z_capacity_eq,
            `LogApplication.capacityVariance] do
    let some info := (← getEnv).find? n | throwError "Missing result {n}"
    if !info.isTheorem then throwError "Expected theorem {n}"
    let axs ← collectAxioms n
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unapproved axiom {ax} in {n}"
    IO.println s!"Checked {n} via {axs}"
