import Input
import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods

namespace LogApplication
open Extensions
noncomputable section

theorem input_from_source : Input :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs

/-- The false coordinate is the Shannon entropy and the true coordinate
is the information variance of a binary law, both in base two. -/
theorem oneSixth : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Bool => if i then (Entropy.variance (1/6) : ℂ)
                     else (Entropy.mean (1/6) : ℂ)) :=
  transfer input_from_source

end
end LogApplication
