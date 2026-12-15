import Extensions.ObservationCrossingMomentAlgebra
import Extensions.ObservationCrossingMomentMarginal
import Extensions.ObservationCrossingMomentCoefficient
import Extensions.ObservationRealLabelQuantum

/-!
# Actual four- and five-copy tests of the same real-labelled sources

These are identities for the actual four-laboratory matrices, obtained
from their literal entries and displayed permutations. No coefficient or
moment identity is an assumption.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentTests

open ObservationCodedOperators ObservationCodedLabels ObservationRealLabelQuantum
open ObservationCrossingMomentOperators ObservationCrossingMomentTrace
open ObservationCrossingMomentStates ObservationCrossingMomentMarginal
open ObservationCrossingMomentFive ObservationCrossingMomentAlgebra
open ObservationCrossingMomentCoefficient ObservationFourContraction

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

def momentMatrix (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) (j : ℕ) :
    Matrix (Helper J × Helper J) (Helper J × Helper J) ℂ :=
  (truePower p c j : ℂ) • crossingSum H false +
    (falsePower p c j : ℂ) • crossingSum H true

theorem momentMatrix_reverse (H : Matrix I J Bit)
    (p : L → ℝ) (c : L → Bool) (j : ℕ) :
    momentMatrix H p (fun l => !c l) j =
      (falsePower p c j : ℂ) • crossingSum H false +
        (truePower p c j : ℂ) • crossingSum H true := by
  rw [momentMatrix, truePower_reverse, falsePower_reverse]

theorem realHigh_pairTrace (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    pairTrace (groupThreeView (realHighSource H p c)) =
      crossingScalar I J • momentMatrix H p c 2 := by
  rw [← pairTraceWith_self, realHighSource, pairTraceWith_labelledCore]
  change crossingScalar I J •
      (∑ l, ((p l : ℂ)*(p l : ℂ)) • crossingSum H (!(c l))) = _
  simp_rw [← pow_two]
  rw [labelPower_decompose]
  rfl

theorem realHigh_insert_pairTrace (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    pairTraceWith (groupThreeView (realHighSource H p c))
      (groupThreeView (insertC (realHighSource H p c)
        (cMarginal (realHighSource H p c)))) =
      (crossingScalar I J * marginalScalar I J) • momentMatrix H p c 3 := by
  rw [realHighSource, insertC_labelledCore, pairTraceWith_labelledCore]
  change crossingScalar I J •
      (∑ l, ((p l : ℂ) * (marginalScalar I J * (p l : ℂ)^2)) •
        crossingSum H (!(c l))) = _
  have hs : (∑ l, ((p l : ℂ) * (marginalScalar I J * (p l : ℂ)^2)) •
        crossingSum H (!(c l))) =
      marginalScalar I J • momentMatrix H p c 3 := by
    rw [momentMatrix, ← labelPower_decompose, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_smul]
    congr 1
    ring
  rw [hs, smul_smul]

theorem realHigh_four_test (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    fourContraction (realHighSource H p c) pairPerm pairPerm pairPerm crossPerm =
      crossingScalar I J ^ 2 *
        Matrix.trace (momentMatrix H p c 2 * momentMatrix H p c 2) := by
  rw [fourContraction_crossing_eq, realHigh_pairTrace, trace_scaled_product]
  rw [pow_two]

theorem realHigh_five_test (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) :
    fourContraction (realHighSource H p c)
      pairPermFive pairPermFive cyclePermFive crossPermFive =
      (crossingScalar I J ^ 2 * marginalScalar I J) *
        Matrix.trace (momentMatrix H p c 2 * momentMatrix H p c 3) := by
  rw [fiveContraction_eq, realHigh_insert_pairTrace, realHigh_pairTrace,
    trace_scaled_product, Matrix.trace_mul_comm]
  ring

def crossingContrast (H : Matrix I J Bit) : ℂ :=
  Matrix.trace (crossingSum H false * crossingSum H false) -
    Matrix.trace (crossingSum H true * crossingSum H true)

theorem crossingContrast_ne_zero [Nonempty I] (H : Matrix I J Bit)
    (hrank : H.rank = Fintype.card I) : crossingContrast H ≠ 0 :=
  sub_ne_zero.mpr (crossingSum_trace_ne H hrank)

theorem real_sources_four_test_difference (H : Matrix I J Bit)
    (p : L → ℝ) (c : L → Bool) :
    fourContraction (realHighSource H p c) pairPerm pairPerm pairPerm crossPerm -
      fourContraction (realLowSource H p c) pairPerm pairPerm pairPerm crossPerm =
      crossingScalar I J ^ 2 *
        ((truePower p c 2 : ℂ)^2 - (falsePower p c 2 : ℂ)^2) * crossingContrast H := by
  change fourContraction (realHighSource H p c) _ _ _ _ -
      fourContraction (realHighSource H p (fun l => !c l)) _ _ _ _ = _
  rw [realHigh_four_test, realHigh_four_test, ← mul_sub]
  simp only [momentMatrix, truePower_reverse, falsePower_reverse]
  rw [trace_swapped_product]
  simp only [crossingContrast, pow_two]
  ring

theorem real_sources_five_test_difference (H : Matrix I J Bit)
    (p : L → ℝ) (c : L → Bool) :
    fourContraction (realHighSource H p c)
        pairPermFive pairPermFive cyclePermFive crossPermFive -
      fourContraction (realLowSource H p c)
        pairPermFive pairPermFive cyclePermFive crossPermFive =
      (crossingScalar I J ^ 2 * marginalScalar I J) *
        ((truePower p c 2 : ℂ)*(truePower p c 3 : ℂ) -
          (falsePower p c 2 : ℂ)*(falsePower p c 3 : ℂ)) * crossingContrast H := by
  change fourContraction (realHighSource H p c) _ _ _ _ -
      fourContraction (realHighSource H p (fun l => !c l)) _ _ _ _ = _
  rw [realHigh_five_test, realHigh_five_test, ← mul_sub]
  simp only [momentMatrix, truePower_reverse, falsePower_reverse]
  rw [trace_swapped_product]
  simp only [crossingContrast, mul_assoc]

end Extensions.ObservationCrossingMomentTests
