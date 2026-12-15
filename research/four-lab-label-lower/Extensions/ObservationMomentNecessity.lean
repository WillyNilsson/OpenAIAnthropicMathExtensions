import Extensions.ObservationRealLabelQuantum

/-!
# Higher moment necessity from actual four-frame blindness

The previously verified opposing-cycle observable detects every nonzero
signed moment of order at least four. Its contrapositive is stated here for
the literal averaged quantum states. The second and third moments require
separate crossing observations.
-/

open scoped Classical

namespace Extensions.ObservationMomentNecessity

open ObservationCodedOperators ObservationRealLabelConditions
open ObservationRealLabelQuantum ObservationLocalFrames

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- Equality of the actual four-laboratory Haar averages at every copy
count up to k. The local frames persist across all copies. -/
def FourFrameBlindThrough (k : ℕ) (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) : Prop :=
  ∀ m : ℕ, m ≤ k →
    fourTwirl (M := Fin m) (realHighSource H p c) =
      fourTwirl (M := Fin m) (realLowSource H p c)

theorem signed_moment_eq_zero_of_fourTwirl_eq [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (c : L → Bool) {m : ℕ} (hm : 4 ≤ m)
    (hblind : fourTwirl (M := Fin m) (realHighSource H p c) =
      fourTwirl (M := Fin m) (realLowSource H p c)) :
    signedMoment p c m = 0 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
  have hr' : m = r + 4 := by omega
  clear hr
  subst m
  by_contra h
  exact (real_sources_fourTwirl_ne H hrank p c r h) hblind

theorem higher_moments_of_blindThrough [Nonempty I]
    (H : Matrix I J Bit) (hrank : H.rank = Fintype.card I)
    (p : L → ℝ) (c : L → Bool) {k : ℕ}
    (hblind : FourFrameBlindThrough k H p c) :
    ∀ m : ℕ, 4 ≤ m → m ≤ k → signedMoment p c m = 0 := by
  intro m hm hmk
  exact signed_moment_eq_zero_of_fourTwirl_eq H hrank p c hm (hblind m hmk)

end Extensions.ObservationMomentNecessity
