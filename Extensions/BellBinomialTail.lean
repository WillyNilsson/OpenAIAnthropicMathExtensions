import Extensions.BellMeanConstraint
import Extensions.BellBlockLaws
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential lower tails of the actual independent Bell-sign law

The moment generating function is computed from the finite binomial
recursion. A positive Chernoff parameter is obtained from its derivative
at zero. No concentration estimate or large-deviation premise is assumed.
-/

noncomputable section

namespace Extensions.BellBinomialTail

open Finset Filter BellWalsh BellFourierFilter BellBlockLaws BellMeanConstraint
open scoped Topology

def lowerCountMass (p : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ s : Word n, if (plusCount s : ℝ) < (n : ℝ)*t then
    BellTensorPower.productLaw p n s else 0

theorem binomialAverage_exp (p x : ℝ) (n : ℕ) :
    binomialAverage p n (fun k => Real.exp (x*(k : ℝ))) =
      (1-p+p*Real.exp x)^n := by
  induction n with
  | zero => simp [binomialAverage, binomialAtom]
  | succ n ih =>
    rw [binomialAverage_succ]
    have hf : (fun k : ℕ => Real.exp (x*((k+1 : ℕ) : ℝ))) =
        (fun k : ℕ => Real.exp x * Real.exp (x*(k : ℝ))) := by
      funext k
      push_cast
      rw [mul_add, mul_one, Real.exp_add]
      ring
    rw [hf, binomialAverage_mul, ih, pow_succ]
    ring

theorem productLaw_exp_count (p x : ℝ) (n : ℕ) :
    (∑ s : Word n, BellTensorPower.productLaw p n s *
      Real.exp (x*(plusCount s : ℝ))) = (1-p+p*Real.exp x)^n := by
  have h := plusMass_expectation (BellTensorPower.productLaw p n)
    (fun j => Real.exp (x*(j.val : ℝ)))
  rw [BellTensorPower.plusMass_productLaw] at h
  simp only [plusLevel] at h
  rw [← h]
  change (∑ j : Fin (n+1), binomialAtom p n j.val *
    Real.exp (x*(j.val : ℝ))) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun k => binomialAtom p n k * Real.exp (x*(k : ℝ)))]
  exact binomialAverage_exp p x n

def lowerTailBase (p t x : ℝ) : ℝ :=
  (1-p+p*Real.exp (-x))*Real.exp (x*t)

theorem lowerTailBase_pos {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    0 < lowerTailBase p t x := by
  apply mul_pos _ (Real.exp_pos _)
  by_cases hp0 : p = 0
  · simp [hp0]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp1)
      (mul_pos (lt_of_le_of_ne hp (Ne.symm hp0)) (Real.exp_pos _))

theorem lowerCountMass_chernoff {p x : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (n : ℕ) (t : ℝ) :
    lowerCountMass p n t ≤ (lowerTailBase p t x)^n := by
  have hpoint (s : Word n) :
      (if (plusCount s : ℝ) < (n : ℝ)*t then
        BellTensorPower.productLaw p n s else 0) ≤
      Real.exp (x*((n : ℝ)*t)) *
        (BellTensorPower.productLaw p n s * Real.exp (-x*(plusCount s : ℝ))) := by
    have hP := BellTensorPower.productLaw_nonneg hp hp1 n s
    split_ifs with h
    · have he : 1 ≤ Real.exp (x*((n : ℝ)*t-(plusCount s : ℝ))) :=
        Real.one_le_exp_iff.mpr (mul_nonneg hx (sub_nonneg.mpr h.le))
      have hh := mul_le_mul_of_nonneg_left he hP
      calc
        _ ≤ BellTensorPower.productLaw p n s *
            Real.exp (x*((n : ℝ)*t-(plusCount s : ℝ))) := by simpa using hh
        _ = _ := by
          rw [mul_sub, Real.exp_sub,
            show -x*(plusCount s : ℝ) = -(x*(plusCount s : ℝ)) by ring,
            Real.exp_neg]
          ring
    · positivity
  calc
    _ ≤ ∑ s : Word n, Real.exp (x*((n : ℝ)*t)) *
        (BellTensorPower.productLaw p n s * Real.exp (-x*(plusCount s : ℝ))) :=
      Finset.sum_le_sum (fun s _ => hpoint s)
    _ = Real.exp (x*((n : ℝ)*t)) * (1-p+p*Real.exp (-x))^n := by
      rw [← Finset.mul_sum, productLaw_exp_count]
    _ = (lowerTailBase p t x)^n := by
      rw [show x*((n : ℝ)*t) = (n : ℝ)*(x*t) by ring, Real.exp_nat_mul]
      simp only [lowerTailBase, mul_pow]
      ring

theorem lowerTailBase_deriv_zero (p t : ℝ) :
    HasDerivAt (lowerTailBase p t) (t-p) 0 := by
  have hleft := (hasDerivAt_const (0 : ℝ) (1-p)).add
    ((((hasDerivAt_id (0 : ℝ)).neg).exp).const_mul p)
  have hright := ((hasDerivAt_id (0 : ℝ)).mul_const t).exp
  convert hleft.mul hright using 1 <;>
    first | rfl | (norm_num; ring)

theorem exists_lowerTailBase_lt_one {p t : ℝ} (ht : t < p) :
    ∃ x : ℝ, 0 < x ∧ lowerTailBase p t x < 1 := by
  have hd := (lowerTailBase_deriv_zero p t).tendsto_slope_zero_right
  have hn : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      x⁻¹ * (lowerTailBase p t x - 1) < 0 := by
    simpa [lowerTailBase] using hd.eventually (gt_mem_nhds (sub_neg.mpr ht))
  have hx : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hneg, hxpos⟩ := (hn.and hx).exists
  refine ⟨x, hxpos, ?_⟩
  have hi : 0 < x⁻¹ := inv_pos.mpr hxpos
  by_contra h
  have hh : 0 ≤ lowerTailBase p t x - 1 := by linarith
  exact (not_lt_of_ge (mul_nonneg hi.le hh)) hneg

/-- Every fixed threshold below the actual Bernoulli mean has an
exponentially small failure probability at every block length. -/
theorem exists_exponential_lower_tail {p t : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : t < p) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ,
      lowerCountMass p n t ≤ Real.exp (-γ*(n : ℝ)) := by
  obtain ⟨x, hx, hb⟩ := exists_lowerTailBase_lt_one ht
  have hpos := lowerTailBase_pos hp hp1 t x
  refine ⟨-Real.log (lowerTailBase p t x), neg_pos.mpr (Real.log_neg hpos hb), ?_⟩
  intro n
  calc
    _ ≤ (lowerTailBase p t x)^n := lowerCountMass_chernoff hp hp1 hx.le n t
    _ = _ := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hpos]

end Extensions.BellBinomialTail
