import Extensions.ObservationCrossingMomentTests

/-!
# Low-moment necessity from actual four-frame blindness

For the same positive normalized real-labelled full-rank coded sources,
four-frame equality at four and five copies forces the second and third
signed label moments to vanish. The crossing test formulas, state marginal,
normalization and strictly nonzero code contrast are all proved upstream.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationCrossingMomentNecessity

open ObservationCodedOperators ObservationRealLabelQuantum
open ObservationRealLabelConditions ObservationLocalFrames ObservationFourContraction
open ObservationCrossingMomentTrace ObservationCrossingMomentFive
open ObservationCrossingMomentStates ObservationCrossingMomentMarginal
open ObservationCrossingMomentAlgebra ObservationCrossingMomentTests

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

theorem signedMoment_two_three_of_fourTwirl_eq [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (c : L → Bool) (hp : ∀ l, 0 < p l) (hsum : ∑ l, p l = 1)
    (h4 : fourTwirl (M := Fin 4) (realHighSource H p c) =
      fourTwirl (realLowSource H p c))
    (h5 : fourTwirl (M := Fin 5) (realHighSource H p c) =
      fourTwirl (realLowSource H p c)) :
    signedMoment p c 2 = 0 ∧ signedMoment p c 3 = 0 := by
  have hfour : fourContraction (realHighSource H p c) pairPerm pairPerm pairPerm crossPerm =
      fourContraction (realLowSource H p c) pairPerm pairPerm pairPerm crossPerm := by
    rw [← trace_copyObservable_fourTwirl, ← trace_copyObservable_fourTwirl, h4]
  have hfive : fourContraction (realHighSource H p c)
        pairPermFive pairPermFive cyclePermFive crossPermFive =
      fourContraction (realLowSource H p c)
        pairPermFive pairPermFive cyclePermFive crossPermFive := by
    rw [← trace_copyObservable_fourTwirl, ← trace_copyObservable_fourTwirl, h5]
  have h2c : (truePower p c 2 : ℂ)^2 - (falsePower p c 2 : ℂ)^2 = 0 := by
    have hd := real_sources_four_test_difference H p c
    rw [hfour, sub_self] at hd
    have hz := (mul_eq_zero.mp hd.symm).resolve_right (crossingContrast_ne_zero H hrank)
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ crossingScalar_ne_zero)
  have h23c : (truePower p c 2 : ℂ)*(truePower p c 3 : ℂ) -
      (falsePower p c 2 : ℂ)*(falsePower p c 3 : ℂ) = 0 := by
    have hd := real_sources_five_test_difference H p c
    rw [hfive, sub_self] at hd
    have hz := (mul_eq_zero.mp hd.symm).resolve_right (crossingContrast_ne_zero H hrank)
    exact (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (pow_ne_zero _ crossingScalar_ne_zero) marginalScalar_ne_zero)
  have h2 : truePower p c 2 ^ 2 = falsePower p c 2 ^ 2 := by
    exact_mod_cast sub_eq_zero.mp h2c
  have h23 : truePower p c 2 * truePower p c 3 =
      falsePower p c 2 * falsePower p c 3 := by
    exact_mod_cast sub_eq_zero.mp h23c
  exact powers_two_three_of_products p c hp hsum h2 h23

#print axioms signedMoment_two_three_of_fourTwirl_eq

end Extensions.ObservationCrossingMomentNecessity
