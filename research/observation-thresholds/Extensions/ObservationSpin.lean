import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Extensions.ObservationSpin

/-!
Exact polar-angle integrals for a qubit symmetric power.
The two eigenvalues a,b are strictly positive. For j = l+k,
the weight coordinate of a coherent ray has binomial weights on
the j+1 occupation vectors. Its squared first coordinate t ranges
from zero to one. The reduction of the full sphere measure and
the removal of off-diagonals by azimuthal integration are separate
from the following real integrals.
-/

def betaWeight (l k : ℕ) (u : ℝ) : ℝ := u^l * (1-u)^k

theorem beta_step (l k : ℕ) :
    (l+1:ℝ) * (∫ u in (0:ℝ)..1, betaWeight l (k+1) u) =
    (k+1:ℝ) * (∫ u in (0:ℝ)..1, betaWeight (l+1) k u) := by
  let f := betaWeight (l+1) (k+1)
  let g := fun u => (l+1:ℝ) * betaWeight l (k+1) u
  let h := fun u => (k+1:ℝ) * betaWeight (l+1) k u
  have hd : ∀ u ∈ Set.uIcc (0:ℝ) 1, HasDerivAt f (g u - h u) u := by
    intro u _
    have hl := (hasDerivAt_id' u).fun_pow (l+1)
    have hk := ((hasDerivAt_id' u).const_sub 1).fun_pow (k+1)
    convert! hl.mul hk using 1
    unfold h g betaWeight
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have cg : Continuous g := by unfold g betaWeight; fun_prop
  have ch : Continuous h := by unfold h betaWeight; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((cg.sub ch).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _)
    (ch.intervalIntegrable _ _)] at hi
  unfold g h at hi
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  have h0 : f 0 = 0 := by simp [f,betaWeight]
  have h1 : f 1 = 0 := by simp [f,betaWeight]
  rw [h1,h0,sub_self] at hi
  exact sub_eq_zero.mp hi

theorem beta_factorial (l k : ℕ) :
    ((l+k+1).factorial : ℝ) * (∫ u in (0:ℝ)..1, betaWeight l k u) =
       (l.factorial : ℝ)*k.factorial := by
  induction k generalizing l with
  | zero =>
    have hd : ∀ u ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x^(l+1))
        ((l+1:ℝ)*betaWeight l 0 u) u := by
      intro u _
      simpa [betaWeight] using (hasDerivAt_id' u).fun_pow (l+1)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by unfold betaWeight; fun_prop : Continuous
        (fun u : ℝ => (l+1:ℝ)*betaWeight l 0 u)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hi
    simp only [one_pow,zero_pow (Nat.succ_ne_zero l),sub_zero] at hi
    rw [Nat.add_zero,Nat.factorial_succ]
    push_cast
    rw [mul_comm _ (l.factorial:ℝ),mul_assoc,hi]
    simp
  | succ k ih =>
    have hh := ih (l+1)
    rw [show l+1+k = l+k.succ by omega, Nat.factorial_succ l] at hh
    rw [Nat.factorial_succ k]
    push_cast at hh ⊢
    apply (mul_left_cancel₀ (by positivity : (l+1:ℝ) ≠ 0))
    let F : ℝ := ((l+k.succ+1).factorial : ℝ)
    calc
      _ = F * ((l+1:ℝ) * (∫ u in (0:ℝ)..1, betaWeight l (k+1) u)) := by
          unfold F
          ring
      _ = _ := by
          rw [beta_step]
          unfold F
          linear_combination (k+1:ℝ) * hh

theorem beta_normalized (l k : ℕ) :
    ((l+k+1:ℕ):ℝ) * (Nat.choose (l+k) l : ℝ) *
      (∫ u in (0:ℝ)..1, betaWeight l k u) = 1 := by
  have h : ((Nat.choose (l+k) l):ℝ) * (k.factorial:ℝ) * (l.factorial:ℝ) =
      ((l+k).factorial:ℝ) := by
    rw [Nat.add_comm l k]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k l
  have h1 := beta_factorial l k
  rw [Nat.factorial_succ (l+k)] at h1
  rw [Nat.cast_mul,←h] at h1
  have hp : (l.factorial:ℝ)*(k.factorial:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  rw [mul_one]
  convert h1 using 1
  ring

def denominator (a b t : ℝ) : ℝ := b*t+a*(1-t)

def tilted (a b t : ℝ) : ℝ := b*t/denominator a b t

private theorem denominator_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.uIcc (0:ℝ) 1) : 0 < denominator a b t := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  unfold denominator
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [← h]
    simpa
  · exact add_pos_of_pos_of_nonneg (mul_pos hb h)
      (mul_nonneg ha.le (sub_nonneg.mpr ht.2))

theorem tilted_derivative {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    HasDerivAt (tilted a b) (a*b/(denominator a b t)^2) t := by
  have hc := (hasDerivAt_id' t).const_mul b
  have hd := hc.add (((hasDerivAt_id' t).const_sub 1).const_mul a)
  have he : b*t+a*(1-t) ≠ 0 := (denominator_pos ha hb ht).ne'
  convert! hc.div hd he using 1
  unfold denominator
  change _ = (b*1*(b*t+a*(1-t))-b*t*(b*1+a*(-1)))/(b*t+a*(1-t))^2
  ring

private theorem split_angle {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.uIcc (0:ℝ) 1) (l k : ℕ) :
    betaWeight l k t / (t/a+(1-t)/b)^(l+k+2) =
      (a^(l+1)*b^(k+1)) *
        (((betaWeight l k) ∘ tilted a b) t * (a*b/denominator a b t^2)) := by
  have hD := (denominator_pos ha hb ht).ne'
  have hone : 1-tilted a b t = a*(1-t)/denominator a b t := by
    unfold tilted
    field_simp
    unfold denominator
    ring
  have hsum : t/a+(1-t)/b = denominator a b t/(a*b) := by
    unfold denominator
    field_simp
  rw [hsum,Function.comp_apply,betaWeight,betaWeight,hone]
  unfold tilted
  simp only [pow_add,mul_pow,div_pow]
  field_simp

/-- The polar integral contributing to a fixed diagonal entry of a
    prepared qubit symmetric power, including its normalization. -/
theorem preparation_entry {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l k : ℕ) :
    ((l+k+1:ℕ):ℝ) * (Nat.choose (l+k) l : ℝ) / (a*b) *
        (∫ t in (0:ℝ)..1, t^l * (1-t)^k / (t/a+(1-t)/b)^(l+k+2)) =
      a^l * b^k := by
  have hd : ContinuousOn (fun t => a*b/denominator a b t^2) (Set.uIcc (0:ℝ) 1) := by
    apply ContinuousOn.div continuousOn_const
    · unfold denominator
      fun_prop
    · exact fun t ht => pow_ne_zero 2 (denominator_pos ha hb ht).ne'
  have he := intervalIntegral.integral_comp_mul_deriv
    (fun t ht => tilted_derivative ha hb ht) hd
    (by unfold betaWeight; fun_prop : Continuous (betaWeight l k))
  have h0 : tilted a b 0 = 0 := by simp [tilted]
  have h1 : tilted a b 1 = 1 := by simp [tilted,denominator,hb.ne']
  rw [h0,h1] at he
  have hi :
      (∫ t in (0:ℝ)..1, t^l * (1-t)^k / (t/a+(1-t)/b)^(l+k+2)) =
        (a^(l+1)*b^(k+1)) * (∫ u in (0:ℝ)..1, betaWeight l k u) := by
    rw [← he, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t ht => split_angle ha hb ht l k)
  rw [hi]
  calc
    _ = (a^l*b^k) * (((l+k+1:ℕ):ℝ) * (Nat.choose (l+k) l : ℝ) *
        (∫ u in (0:ℝ)..1, betaWeight l k u)) := by
      rw [pow_succ a,pow_succ b]
      field_simp
    _ = _ := by rw [beta_normalized,mul_one]

/-- The measured density on the coherent directions integrates to
    exactly the mass of the symmetric power. No distinctness assumption. -/
theorem measurement_mass (a b : ℝ) (j : ℕ) :
    ((j+1:ℕ):ℝ) * (∫ t in (0:ℝ)..1, (a*t+b*(1-t))^j) =
      ∑ l ∈ Finset.range (j+1), a^l*b^(j-l) := by
  let f (l : ℕ) (u : ℝ) :=
    (a^l*b^(j-l)*(j.choose l:ℝ))*betaWeight l (j-l) u
  have he (t : ℝ) : (a*t+b*(1-t))^j = ∑ l ∈ Finset.range (j+1), f l t := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro l _
    unfold f betaWeight
    rw [mul_pow,mul_pow]
    ring
  have hi (l : ℕ) (_ : l ∈ Finset.range (j+1)) :
      IntervalIntegrable (f l) MeasureTheory.volume 0 1 :=
    (by unfold f betaWeight; fun_prop : Continuous (f l)).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum hi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hj : l ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hn := beta_normalized l (j-l)
  rw [Nat.add_sub_of_le hj] at hn
  unfold f
  rw [intervalIntegral.integral_const_mul]
  linear_combination a^l*b^(j-l) * hn

/-- Summing the prepared occupations after the exact integral gives
    the same normalization as the forward measurement. -/
theorem preparation_matches {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    (∑ l ∈ Finset.range (j+1),
     ((j+1:ℕ):ℝ) * (j.choose l:ℝ) / (a*b) *
        (∫ t in (0:ℝ)..1, t^l * (1-t)^(j-l) / (t/a+(1-t)/b)^(j+2))) =
    ((j+1:ℕ):ℝ) * (∫ t in (0:ℝ)..1, (a*t+b*(1-t))^j) := by
  rw [measurement_mass]
  apply Finset.sum_congr rfl
  intro l hl
  have h := preparation_entry ha hb l (j-l)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))] at h
  exact h

#print axioms Extensions.ObservationSpin.beta_step
#print axioms Extensions.ObservationSpin.beta_factorial
#print axioms Extensions.ObservationSpin.beta_normalized
#print axioms Extensions.ObservationSpin.tilted_derivative
#print axioms Extensions.ObservationSpin.preparation_entry
#print axioms Extensions.ObservationSpin.measurement_mass
#print axioms Extensions.ObservationSpin.preparation_matches

end Extensions.ObservationSpin
