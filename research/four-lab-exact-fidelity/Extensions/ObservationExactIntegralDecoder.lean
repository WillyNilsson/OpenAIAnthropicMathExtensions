import Extensions.ObservationOperationalDecoder
import Extensions.ObservationMeasuredLOCC
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The concrete finite decoder belongs to the local integral closure

Finite instruments with a common local output space are counting-measure
instances of the already defined integral constructors. This gives a depth-two
realization of the actual decoder. It does not assert that every dependent
finite protocol, or every jointly measurable adaptive policy, has such a
representation.
-/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Classical ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace Extensions.ObservationExactIntegralDecoder

open BellCompletion BellChannelRepresentation
open ObservationLocalOperations ObservationFiniteLOCC
open ObservationInstrumentIntegral ObservationMeasuredLOCC
open ObservationCodedOperators ObservationCodedDecoder ObservationOperationalDecoder

section FiniteSteps

variable {A B C D Ω : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype Ω] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- A complete finite left instrument with common local output is an actual
counting-measure node in the depth-bounded integral closure. -/
theorem leftStep_localIntegralClosure {n : ℕ} {A' : Type} [Fintype A']
    [DecidableEq A'] (V : Ω → Matrix A' A ℂ)
    (F : Ω → Mat (A' × B) →ₗ[ℂ] Mat (C × D))
    (hF : ∀ ω, LocalIntegralClosure n (F ω))
    (hcomplete : ∑ ω, (V ω)ᴴ * V ω = 1) :
    LocalIntegralClosure (n + 1) (leftStep V F) := by
  let : MeasurableSpace Ω := ⊤
  have he : leftIntegralStep Measure.count V F = leftStep V F := by
    apply LinearMap.ext
    intro X
    rw [leftIntegralStep, integratedMap_apply _ _
      (integrable_count_iff.mpr Summable.of_finite), integral_count]
    simp only [leftStep, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [← he]
  exact LocalIntegralClosure.left n Measure.count V F hF
    (integrable_count_iff.mpr Summable.of_finite)
    (integrable_count_iff.mpr Summable.of_finite)
    (integrable_count_iff.mpr Summable.of_finite)
    (by simpa only [integral_count] using hcomplete)

/-- The corresponding complete finite right instrument. -/
theorem rightStep_localIntegralClosure {n : ℕ} {B' : Type} [Fintype B']
    [DecidableEq B'] (V : Ω → Matrix B' B ℂ)
    (F : Ω → Mat (A × B') →ₗ[ℂ] Mat (C × D))
    (hF : ∀ ω, LocalIntegralClosure n (F ω))
    (hcomplete : ∑ ω, (V ω)ᴴ * V ω = 1) :
    LocalIntegralClosure (n + 1) (rightStep V F) := by
  let : MeasurableSpace Ω := ⊤
  have he : rightIntegralStep Measure.count V F = rightStep V F := by
    apply LinearMap.ext
    intro X
    rw [rightIntegralStep, integratedMap_apply _ _
      (integrable_count_iff.mpr Summable.of_finite), integral_count]
    simp only [rightStep, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [← he]
  exact LocalIntegralClosure.right n Measure.count V F hF
    (integrable_count_iff.mpr Summable.of_finite)
    (integrable_count_iff.mpr Summable.of_finite)
    (integrable_count_iff.mpr Summable.of_finite)
    (by simpa only [integral_count] using hcomplete)

end FiniteSteps

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- After C announces its result, the actual D measurement and B correction
form one complete local integral step. -/
theorem afterC_localIntegralClosure (H : Matrix I J Bit) (c : Helper J) :
    LocalIntegralClosure 1 (afterC H c) := by
  exact leftStep_localIntegralClosure (n := 0) (leftDecoderKraus H c)
    (fun _ => LinearMap.id) (fun _ => .done 0) (leftDecoderKraus_complete H c)

/-- The same already defined decoder belongs to the closure at depth two.
All outcome sets are finite, and every local and continued Choi density is
integrable by the literal counting-measure construction above. -/
theorem highMap_localIntegralClosure (H : Matrix I J Bit) :
    LocalIntegralClosure 2 (highMap (L := L) H) := by
  exact rightStep_localIntegralClosure (n := 1)
    (fun lc : L × Helper J => helperMeasure (T := Bits I) lc)
    (fun lc => afterC H lc.2) (fun lc => afterC_localIntegralClosure H lc.2)
    helperMeasure_complete

end Extensions.ObservationExactIntegralDecoder
