import Extensions.BellTensorPower
import Extensions.BellCountCoupling
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite binomial smoothing for the mean constraint

The count distribution is the actual binomial histogram. Its first two
moments and its adjacent-shift estimate are proved from the binomial
coefficients. The smoothing bound uses the exact discrete derivative and
weighted Cauchy--Schwarz, without a local limit or a supplied TV premise.
-/

noncomputable section

namespace Extensions.BellMeanConstraint

open Finset BellCountCoupling

def binomialAtom (p : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1-p) ^ (n-k)

def binomialAverage (p : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n+1), binomialAtom p n k * f k

theorem binomialAtom_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ binomialAtom p n k := by
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem binomialAtom_eq_zero {n k : ℕ} (p : ℝ) (h : n < k) :
    binomialAtom p n k = 0 := by
  simp [binomialAtom, Nat.choose_eq_zero_of_lt h]

theorem binomialAverage_succ (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    binomialAverage p (n+1) f =
      (1-p) * binomialAverage p n f +
        p * binomialAverage p n (fun k => f (k+1)) := by
  unfold binomialAverage binomialAtom
  simp_rw [mul_assoc]
  rw [sum_choose_succ_mul (fun k l => p^k * ((1-p)^l * f k))]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show n+1-k = (n-k)+1 by omega, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring

theorem binomialAverage_add (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    binomialAverage p n (fun k => f k + g k) =
      binomialAverage p n f + binomialAverage p n g := by
  simp [binomialAverage, mul_add, Finset.sum_add_distrib]

theorem binomialAverage_mul (p c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    binomialAverage p n (fun k => c * f k) = c * binomialAverage p n f := by
  simp [binomialAverage, Finset.mul_sum, mul_left_comm]

theorem binomialAverage_one (p : ℝ) (n : ℕ) :
    binomialAverage p n (fun _ => 1) = 1 := by
  induction n with
  | zero => simp [binomialAverage, binomialAtom]
  | succ n ih => rw [binomialAverage_succ, ih]; ring

theorem binomialAverage_const (p c : ℝ) (n : ℕ) :
    binomialAverage p n (fun _ => c) = c := by
  simpa only [mul_one, binomialAverage_one] using
    binomialAverage_mul p c n (fun _ => 1)

theorem binomialAverage_mean (p : ℝ) (n : ℕ) :
    binomialAverage p n (fun k => (k : ℝ)) = n*p := by
  induction n with
  | zero => simp [binomialAverage]
  | succ n ih =>
    rw [binomialAverage_succ]
    simp only [Nat.cast_add, Nat.cast_one, binomialAverage_add,
      binomialAverage_one, ih]
    ring

theorem binomialAverage_factorialMoment (p : ℝ) (n : ℕ) :
    binomialAverage p n (fun k => (k : ℝ) * (k-1)) = n*(n-1)*p^2 := by
  induction n with
  | zero => simp [binomialAverage]
  | succ n ih =>
    rw [binomialAverage_succ]
    have heq : (fun k : ℕ => ((k+1 : ℕ) : ℝ) * (((k+1 : ℕ) : ℝ)-1)) =
        (fun k : ℕ => (k : ℝ)*(k-1) + 2*(k : ℝ)) := by
      funext k
      push_cast
      ring
    rw [heq, binomialAverage_add, binomialAverage_mul, binomialAverage_mean, ih]
    push_cast
    ring

theorem binomialAverage_variance (p : ℝ) (n : ℕ) :
    binomialAverage p n (fun k => ((k : ℝ)-n*p)^2) = n*p*(1-p) := by
  have heq : (fun k : ℕ => ((k : ℝ)-n*p)^2) =
      (fun k : ℕ => (k : ℝ)*(k-1) + (1-2*n*p)*(k : ℝ) + (n*p)^2) := by
    funext k
    ring
  rw [heq, binomialAverage_add, binomialAverage_add, binomialAverage_mul,
    binomialAverage_factorialMoment, binomialAverage_mean, binomialAverage_const]
  ring

def binomialHistogram (p : ℝ) (n : ℕ) : ℤ →₀ ℝ :=
  histogram (BellTensorPower.binomialMass p n) (fun j => (j.val : ℤ))

theorem binomialHistogram_sum (p : ℝ) (n : ℕ) :
    binomialHistogram p n =
      ∑ k ∈ range (n+1), Finsupp.single (k : ℤ) (binomialAtom p n k) := by
  unfold binomialHistogram histogram BellTensorPower.binomialMass
  exact Fin.sum_univ_eq_sum_range
    (fun k => Finsupp.single (k : ℤ) (binomialAtom p n k)) (n+1)

theorem binomialHistogram_apply_nat (p : ℝ) (n k : ℕ) :
    binomialHistogram p n (k : ℤ) = binomialAtom p n k := by
  rw [binomialHistogram_sum]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Nat.cast_inj]
  by_cases hk : k ∈ range (n+1)
  · simp [Finset.sum_ite_eq', hk]
  · have hnk : n < k := by simpa using hk
    simp [Finset.sum_ite_eq', hk, binomialAtom_eq_zero p hnk]

theorem binomialHistogram_apply_neg (p : ℝ) (n : ℕ) {z : ℤ} (hz : z < 0) :
    binomialHistogram p n z = 0 := by
  rw [binomialHistogram_sum]
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro k _
  exact Finsupp.single_eq_of_ne (by omega)

theorem binomialHistogram_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (z : ℤ) : 0 ≤ binomialHistogram p n z := by
  apply histogram_nonneg
  intro k
  exact binomialAtom_nonneg hp hp1 n k.val

theorem binomialHistogram_mass (p : ℝ) (n : ℕ) :
    mass (binomialHistogram p n) = 1 := by
  rw [binomialHistogram_sum, mass_sum]
  simp only [mass_single]
  simpa only [binomialAverage, mul_one] using binomialAverage_one p n

theorem binomialMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (j : Fin (n+1)) : 0 ≤ BellTensorPower.binomialMass p n j :=
  binomialAtom_nonneg hp hp1 n j.val

theorem binomialMass_sum (p : ℝ) (n : ℕ) :
    (∑ j : Fin (n+1), BellTensorPower.binomialMass p n j) = 1 := by
  have h := binomialHistogram_mass p n
  rwa [binomialHistogram, mass_histogram] at h

theorem binomialMass_mean (p : ℝ) (n : ℕ) :
    (∑ j : Fin (n+1), BellTensorPower.binomialMass p n j * (j.val : ℝ)) = n*p := by
  change (∑ j : Fin (n+1), binomialAtom p n j.val * (j.val : ℝ)) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => binomialAtom p n k * (k : ℝ))]
  exact binomialAverage_mean p n

theorem binomialMass_variance (p : ℝ) (n : ℕ) :
    secondMoment (BellTensorPower.binomialMass p n) (fun j => (j.val : ℝ)) (n*p) =
      n*p*(1-p) := by
  change (∑ j : Fin (n+1), binomialAtom p n j.val * ((j.val : ℝ)-n*p)^2) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => binomialAtom p n k * ((k : ℝ)-n*p)^2)]
  exact binomialAverage_variance p n

theorem binomialAtom_raise_success (p : ℝ) (n k : ℕ) :
    ((n+1 : ℕ) : ℝ) * p * binomialAtom p n k =
      ((k+1 : ℕ) : ℝ) * binomialAtom p (n+1) (k+1) := by
  have hc : ((n+1 : ℕ) : ℝ) * (n.choose k : ℝ) =
      ((n+1).choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  simp only [binomialAtom, Nat.add_sub_add_right, pow_succ]
  convert congrArg (fun x : ℝ => x * p ^ (k+1) * (1-p)^(n-k)) hc using 1 <;>
    simp only [pow_succ] <;> ring

theorem binomialAtom_raise_failure (p : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    ((n+1 : ℕ) : ℝ) * (1-p) * binomialAtom p n k =
      (((n+1 : ℕ) : ℝ)-(k : ℝ)) * binomialAtom p (n+1) k := by
  by_cases hkn : k ≤ n
  · have hc : (n.choose k : ℝ) * ((n+1 : ℕ) : ℝ) =
        ((n+1).choose k : ℝ) * (((n+1 : ℕ) : ℝ)-(k : ℝ)) := by
      exact_mod_cast Nat.choose_mul_succ_eq n k
    unfold binomialAtom
    rw [show n+1-k = (n-k)+1 by omega, pow_succ]
    convert congrArg (fun x : ℝ => x * p^k * (1-p)^(n-k+1)) hc using 1 <;>
      simp only [pow_succ] <;> ring
  · have hke : k = n+1 := by omega
    rw [hke, binomialAtom_eq_zero p (by omega)]
    ring

theorem binomialAtom_difference (p : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    ((n+1 : ℕ) : ℝ) * p * (1-p) *
        ((if k = 0 then 0 else binomialAtom p n (k-1)) - binomialAtom p n k) =
      ((k : ℝ)-((n+1 : ℕ) : ℝ)*p) * binomialAtom p (n+1) k := by
  cases k with
  | zero => simp [binomialAtom, pow_succ]; ring
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
    have hs := binomialAtom_raise_success p n k
    have hf := binomialAtom_raise_failure p n (k+1) hk
    nlinarith [congrArg (fun x : ℝ => (1-p)*x) hs, congrArg (fun x : ℝ => p*x) hf]

theorem binomialHistogram_derivative (p : ℝ) (n : ℕ) :
    (((n+1 : ℕ) : ℝ)*p*(1-p)) •
        (shift 1 (binomialHistogram p n) - binomialHistogram p n) =
      ∑ k ∈ range (n+2), Finsupp.single (k : ℤ)
        (((k : ℝ)-((n+1 : ℕ) : ℝ)*p) * binomialAtom p (n+1) k) := by
  ext z
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply, shift_apply,
    Finsupp.finsetSum_apply]
  by_cases hz : 0 ≤ z
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp only [Finsupp.single_apply, Nat.cast_inj, Finset.sum_ite_eq']
    rw [binomialHistogram_apply_nat]
    have hshift : binomialHistogram p n ((k : ℤ)-1) =
        if k = 0 then 0 else binomialAtom p n (k-1) := by
      cases k with
      | zero => simpa using binomialHistogram_apply_neg p n (by norm_num : (-1 : ℤ) < 0)
      | succ k => simp [binomialHistogram_apply_nat]
    rw [hshift]
    by_cases hk : k ∈ range (n+2)
    · rw [if_pos hk]
      exact binomialAtom_difference p n k (by have := Finset.mem_range.mp hk; omega)
    · rw [if_neg hk]
      have hnk : n+1 < k := by simp only [Finset.mem_range] at hk; omega
      rw [if_neg (by omega), binomialAtom_eq_zero p (by omega),
        binomialAtom_eq_zero p (by omega)]
      ring
  · have hnz : z < 0 := by omega
    rw [binomialHistogram_apply_neg p n (by omega), binomialHistogram_apply_neg p n hnz]
    simp only [sub_self, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro k _
    exact Finsupp.single_eq_of_ne (by omega)

/-- Weighted Cauchy--Schwarz bounds the exact first absolute centered moment. -/
theorem binomialAverage_abs_centered_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    binomialAverage p n (fun k => |(k : ℝ)-n*p|) ≤ Real.sqrt (n*p*(1-p)) := by
  have hw : ∀ k ∈ range (n+1), 0 ≤ binomialAtom p n k :=
    fun k _ => binomialAtom_nonneg hp hp1 n k
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n+1))
    (r := fun k => binomialAtom p n k * |(k : ℝ)-n*p|)
    (f := binomialAtom p n)
    (g := fun k => binomialAtom p n k * ((k : ℝ)-n*p)^2)
    hw (fun k _ => mul_nonneg (hw k (by assumption)) (sq_nonneg _))
    (fun k _ => by rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
  have hsum : (∑ k ∈ range (n+1), binomialAtom p n k) = 1 := by
    simpa only [binomialAverage, mul_one] using binomialAverage_one p n
  rw [hsum, one_mul] at hcs
  change (binomialAverage p n (fun k => |(k : ℝ)-n*p|))^2 ≤
    binomialAverage p n (fun k => ((k : ℝ)-n*p)^2) at hcs
  rw [binomialAverage_variance] at hcs
  apply (Real.le_sqrt _ (by positivity)).mpr hcs
  exact Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (abs_nonneg _)

/-- A finite square-root smoothing bound for the actual binomial count law. -/
theorem binomialHistogram_adjacentVariation_le {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (n : ℕ) :
    adjacentVariation (binomialHistogram p n) ≤
      1 / (2 * Real.sqrt (((n+1 : ℕ) : ℝ)*p*(1-p))) := by
  let D := ((n+1 : ℕ) : ℝ)*p*(1-p)
  have hD : 0 < D := by dsimp [D]; positivity
  have hb := l1_sum_le (range (n+2)) (fun k => Finsupp.single (k : ℤ)
    (((k : ℝ)-((n+1 : ℕ) : ℝ)*p) * binomialAtom p (n+1) k))
  rw [← binomialHistogram_derivative, l1_smul, abs_of_pos hD] at hb
  simp only [l1_single, abs_mul,
    abs_of_nonneg (binomialAtom_nonneg hp.le hp1.le (n+1) _)] at hb
  have hmean := binomialAverage_abs_centered_le hp.le hp1.le (n+1)
  have heq : (∑ k ∈ range (n+2), |(k : ℝ)-((n+1 : ℕ) : ℝ)*p| *
      binomialAtom p (n+1) k) =
      binomialAverage p (n+1) (fun k => |(k : ℝ)-((n+1 : ℕ) : ℝ)*p|) := by
    simp only [binomialAverage, mul_comm, Nat.add_assoc]
  rw [heq] at hb
  have hbound : D * l1 (shift 1 (binomialHistogram p n) - binomialHistogram p n) ≤
      Real.sqrt D := hb.trans hmean
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hs2 := Real.sq_sqrt hD.le
  unfold adjacentVariation tv
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt D)).mpr
  nlinarith

/-- Every integer displacement is controlled by the same finite smoothing constant. -/
theorem binomialHistogram_shift_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (n : ℕ) (d : ℤ) :
    tv (shift d (binomialHistogram p n)) (binomialHistogram p n) ≤
      |(d : ℝ)| / (2 * Real.sqrt (((n+1 : ℕ) : ℝ)*p*(1-p))) := by
  calc
    tv (shift d (binomialHistogram p n)) (binomialHistogram p n) ≤
        |(d : ℝ)| * adjacentVariation (binomialHistogram p n) :=
      integer_shift_bound _ d
    _ ≤ |(d : ℝ)| * (1 / (2 * Real.sqrt (((n+1 : ℕ) : ℝ)*p*(1-p)))) :=
      mul_le_mul_of_nonneg_left (binomialHistogram_adjacentVariation_le hp hp1 n)
        (abs_nonneg _)
    _ = _ := by ring

/-- A source window of radius `W` contributes at most `W` times the explicit
binomial smoothing constant in the independent-reserve coupling bound. -/
theorem binomialHistogram_window_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (n : ℕ) (W : ℝ) (hW : 0 ≤ W) :
    W * adjacentVariation (binomialHistogram p n) ≤
      W / (2 * Real.sqrt (((n+1 : ℕ) : ℝ)*p*(1-p))) := by
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (binomialHistogram_adjacentVariation_le hp hp1 n) hW


end Extensions.BellMeanConstraint
