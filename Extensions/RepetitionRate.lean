import Extensions.RepetitionLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Actual regularized support and the real-score root limit

Every quantity is the support of literal matrix tensor powers over complex
product vectors. Exact even repetition and actual product-state lower bounds
control the intervening odd copy counts as well.
-/

noncomputable section

namespace Extensions.RepetitionRate

open Matrix Finset Filter RepetitionGram RepetitionPolar RepetitionMarginal
open RepetitionOperational RepetitionPurification RepetitionTensorPower RepetitionPrefactor
open RepetitionLaw
open scoped Classical MatrixOrder ComplexOrder Kronecker Topology

section ProductSupport

variable {L : Type} [Fintype L] [DecidableEq L]
  {H G : L → Type} [∀ l, Fintype (H l)] [∀ l, Fintype (G l)]

omit [∀ l, Fintype (G l)] in
theorem qform_productVector_eq_rt (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (x : ∀ l, H l → ℂ) :
    qform Y (productVector x) = Third.rt (Y * productMatrix (fun l => rankOne (x l))) := by
  rw [← trace_rankOne_mul, rankOne_productVector, Third.rt, Matrix.trace_mul_comm]
  rfl

theorem productVector_tensor_score (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Z : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hY : Y.IsHermitian)
    (x : ∀ l, H l → ℂ) (y : ∀ l, G l → ℂ) :
    qform (localTensor Y Z) (productVector (fun l a => x l a.1 * y l a.2)) =
      qform Y (productVector x) * qform Z (productVector y) := by
  have hr (l : L) : rankOne (fun a : H l × G l => x l a.1 * y l a.2) =
      rankOne (x l) ⊗ₖ rankOne (y l) := by
    ext a b
    simp only [rankOne, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.kroneckerMap_apply, star_mul]
    ring
  rw [qform_productVector_eq_rt]
  simp_rw [hr]
  rw [rt_localTensor_tests Y Z _ _ hY
    (productMatrix_nonneg _ (fun l => rankOne_nonneg (x l))).posSemidef.isHermitian,
    ← qform_productVector_eq_rt, ← qform_productVector_eq_rt]

theorem vecSq_tensorVector {A B : Type} [Fintype A] [Fintype B]
    (x : A → ℂ) (y : B → ℂ) :
    vecSq (fun a : A × B => x a.1 * y a.2) = vecSq x * vecSq y := by
  simp only [vecSq, norm_mul, mul_pow, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- Actual product inputs witness supermultiplicativity of the physical support. -/
theorem support_localTensor_ge (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Z : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hY : 0 ≤ Y) :
    support Y * support Z ≤ support (localTensor Y Z) := by
  rw [mul_comm]
  apply mul_sSup_le (Set.insert_nonempty _ _) (support Z) (support (localTensor Y Z))
    (support_nonneg _) (support_nonneg _)
  rintro a (rfl | ⟨x, hx, rfl⟩)
  · simpa only [mul_zero] using support_nonneg (localTensor Y Z)
  rw [mul_comm]
  apply mul_sSup_le (Set.insert_nonempty _ _) (qform Y (productVector x))
    (support (localTensor Y Z)) (qform_nonneg Y hY _) (support_nonneg _)
  rintro b (rfl | ⟨y, hy, rfl⟩)
  · simpa only [mul_zero] using support_nonneg (localTensor Y Z)
  rw [← productVector_tensor_score Y Z hY.posSemidef.isHermitian]
  apply support_bound
  intro l
  rw [vecSq_tensorVector, hx, hy, mul_one]

end ProductSupport

section PositiveSupport

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

omit [DecidableEq L] [∀ l, Fintype (H l)] in
/-- A global basis vector is a literal product of normalized local basis vectors. -/
theorem productVector_single (e : ∀ l, H l) :
    productVector (fun l => Pi.single (e l) (1 : ℂ)) = Pi.single e 1 := by
  ext a
  simp only [productVector, Pi.single_apply, Fintype.prod_boole, ← funext_iff]

/-- Every nonzero positive score has an actual strictly positive product-input score. -/
theorem support_pos (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hne : Y ≠ 0) : 0 < support Y := by
  have ht := Complex.nonneg_iff.mp hY.posSemidef.trace_nonneg
  have hn : Y.trace.re ≠ 0 := by
    intro hr
    apply hne
    apply hY.posSemidef.trace_eq_zero_iff.mp
    apply Complex.ext
    · exact hr
    · exact ht.2.symm
  have hp : 0 < Y.trace.re := lt_of_le_of_ne ht.1 (Ne.symm hn)
  have hd (x : ∀ l, H l) : 0 ≤ (Y x x).re :=
    (Complex.nonneg_iff.mp (show 0 ≤ Y x x from hY.posSemidef.diag_nonneg)).1
  have hsum : 0 < ∑ x, (Y x x).re := by
    simpa only [Matrix.trace, Matrix.diag, Complex.re_sum] using hp
  obtain ⟨e, _, he⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => hd x)).mp hsum
  have hunit (l : L) : vecSq (Pi.single (e l) (1 : ℂ)) = 1 := by
    simp [vecSq, Pi.single_apply, apply_ite]
  have htest := support_bound Y (fun l => Pi.single (e l) (1 : ℂ)) hunit
  rw [productVector_single] at htest
  have hq : qform Y (Pi.single e 1) = (Y e e).re := by
    simp [qform, dotProduct, Pi.single_apply]
  rw [hq] at htest
  exact he.trans_le htest

omit [∀ l, DecidableEq (H l)] in
theorem support_zero : support (0 : Matrix (∀ l, H l) (∀ l, H l) ℂ) = 0 := by
  apply le_antisymm _ (support_nonneg _)
  simpa only [positiveLocalNorm_zero] using
    (support_le_b (0 : Matrix (∀ l, H l) (∀ l, H l) ℂ))

omit [∀ l, DecidableEq (H l)] in
theorem pairValue_zero : pairValue (0 : Matrix (∀ l, H l) (∀ l, H l) ℂ) = 0 := by
  have he : localTensor (0 : Matrix (∀ l, H l) (∀ l, H l) ℂ)
      (0 : Matrix (∀ l, H l) (∀ l, H l) ℂ)ᵀ = 0 := by
    ext a b
    simp [localTensor]
  rw [pairValue, he, support_zero, Real.sqrt_zero]

/-- Tensor powers inherit supermultiplicativity from actual independent inputs. -/
theorem support_copies_supermultiplicative (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (m n : ℕ) :
    support (copies (K := Fin m) Y) * support (copies (K := Fin n) Y) ≤
      support (copies (K := Fin (m + n)) Y) := by
  rw [support_copies_add]
  exact support_localTensor_ge _ _ (copies_nonneg Y hY)

end PositiveSupport

section ScalarLimit

/-- Positive geometric lower and upper bounds differing by a fixed scalar
have the same actual sequence of real nth-root limits. -/
theorem root_tendsto_of_geometric_bounds (a : ℕ → ℝ) (c g : ℝ)
    (hc : 0 < c) (hg : 0 < g) (ha : ∀ n, 0 ≤ a n)
    (hlo : ∀ n, 0 < n → c * g ^ n ≤ a n)
    (hup : ∀ n, 0 < n → a n ≤ g ^ n) :
    Tendsto (fun n : ℕ => a n ^ ((n : ℝ)⁻¹)) atTop (𝓝 g) := by
  have hr : Tendsto (fun n : ℕ => c ^ ((n : ℝ)⁻¹)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      ((Real.continuous_const_rpow (ne_of_gt hc)).tendsto 0).comp
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hleft : Tendsto (fun n : ℕ => c ^ ((n : ℝ)⁻¹) * g) atTop (𝓝 g) := by
    simpa only [one_mul] using hr.mul_const g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have h := Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hg.le n))
      (hlo n (by omega)) (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hc.le (pow_nonneg hg.le n), Real.pow_rpow_inv_natCast hg.le hn0] at h
    exact h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := Real.rpow_le_rpow (ha n) (hup n (by omega))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast hg.le (by omega)] at h

end ScalarLimit

section RegularizedSupport

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- The actual nth root of the n-copy separable-input support. -/
def supportRoot (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (n : ℕ) : ℝ :=
  support (copies (K := Fin n) Y) ^ ((n : ℝ)⁻¹)

/-- Supremum over all positive copy counts, with zero explicitly included. -/
def regularizedSupport (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) : ℝ :=
  sSup (insert 0 (Set.range (fun n : ℕ => supportRoot Y (n + 1))))

omit [∀ l, DecidableEq (H l)] in
theorem supportRoot_nonneg (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (n : ℕ) :
    0 ≤ supportRoot Y n := Real.rpow_nonneg (support_nonneg _) _

theorem supportRoot_le_pairValue (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (n : ℕ) (hn : 0 < n) : supportRoot Y n ≤ pairValue Y := by
  have h := Real.rpow_le_rpow (support_nonneg _) (support_copies_le_pairValue Y hY n)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  simpa only [supportRoot,
    Real.pow_rpow_inv_natCast (pairValue_nonneg Y) (Nat.ne_of_gt hn)] using h

theorem supportRoots_bddAbove (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hY : 0 ≤ Y) :
    BddAbove (insert 0 (Set.range (fun n : ℕ => supportRoot Y (n + 1)))) := by
  refine ⟨pairValue Y, ?_⟩
  rintro r (rfl | ⟨n, rfl⟩)
  · exact pairValue_nonneg Y
  · exact supportRoot_le_pairValue Y hY (n + 1) (by omega)

theorem regularizedSupport_le_pairValue (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) : regularizedSupport Y ≤ pairValue Y := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro r (rfl | ⟨n, rfl⟩)
  · exact pairValue_nonneg Y
  · exact supportRoot_le_pairValue Y hY (n + 1) (by omega)

theorem support_le_regularizedSupport (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) : support Y ≤ regularizedSupport Y := by
  have h : supportRoot Y 1 ≤ regularizedSupport Y := le_csSup (supportRoots_bddAbove Y hY)
    (show supportRoot Y 1 ∈ insert 0 (Set.range (fun n : ℕ => supportRoot Y (n + 1))) from
      Or.inr ⟨0, rfl⟩)
  simpa only [supportRoot, Nat.cast_one, inv_one, Real.rpow_one, support_copies_one] using h

theorem support_even_eq_pairValue_pow (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hreal : Yᵀ = Y) (n : ℕ) :
    support (copies (K := Fin (2 * n)) Y) = pairValue Y ^ (2 * n) := by
  rw [support_even_eq_pairValue_sq Y hreal, pairValue_copies Y hY, ← pow_mul, Nat.mul_comm]

/-- The odd-copy lower bound is supplied by the actual one-copy product input;
the same bound also holds at even copy counts by the exact even law. -/
theorem support_copies_lower_ratio (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hreal : Yᵀ = Y) (hg : 0 < pairValue Y) (n : ℕ) :
    (support Y / pairValue Y) * pairValue Y ^ n ≤ support (copies (K := Fin n) Y) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have he : n = 2 * (n / 2) := by omega
    rw [he, support_even_eq_pairValue_pow Y hY hreal]
    have hr : support Y / pairValue Y ≤ 1 :=
      (div_le_one hg).mpr (support_le_pairValue Y hY)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hr (pow_nonneg hg.le (2 * (n / 2)))
  · have he : n = 2 * (n / 2) + 1 := by omega
    have h := support_copies_supermultiplicative Y hY (2 * (n / 2)) 1
    rw [support_even_eq_pairValue_pow Y hY hreal, support_copies_one, ← he] at h
    have hp : (support Y / pairValue Y) * pairValue Y ^ n =
        pairValue Y ^ (2 * (n / 2)) * support Y := by
      nth_rw 1 [he]
      rw [pow_succ]
      field_simp
    rwa [hp]

omit [∀ l, DecidableEq (H l)] in
/-- At two copies the root is already the actual conjugate-pair control value. -/
theorem supportRoot_two (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hreal : Yᵀ = Y) :
    supportRoot Y 2 = pairValue Y := by
  rw [supportRoot, ← pairValue_sq_of_symmetric Y hreal,
    Real.pow_rpow_inv_natCast (pairValue_nonneg Y) (by decide : 2 ≠ 0)]

/-- The regularized physical support equals the two-copy value for every
positive score real in a product basis, with complex local inputs retained. -/
theorem regularizedSupport_eq_pairValue (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hreal : Yᵀ = Y) : regularizedSupport Y = pairValue Y := by
  apply le_antisymm (regularizedSupport_le_pairValue Y hY)
  rw [← supportRoot_two Y hreal]
  exact le_csSup (supportRoots_bddAbove Y hY) (Or.inr ⟨1, rfl⟩)

/-- The complete sequence of actual roots converges, including the intervening
odd copy counts and the zero-score case. -/
theorem tendsto_supportRoot (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hreal : Yᵀ = Y) :
    Tendsto (supportRoot Y) atTop (𝓝 (pairValue Y)) := by
  by_cases hz : Y = 0
  · subst Y
    rw [pairValue_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
    · exact Eventually.of_forall (supportRoot_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simpa only [pairValue_zero] using supportRoot_le_pairValue _ hY n (by omega)
  · have hs : 0 < support Y := support_pos Y hY hz
    have hg : 0 < pairValue Y := hs.trans_le (support_le_pairValue Y hY)
    exact root_tendsto_of_geometric_bounds (fun n => support (copies (K := Fin n) Y))
      (support Y / pairValue Y) (pairValue Y) (div_pos hs hg) hg
      (fun _ => support_nonneg _) (fun n _ => support_copies_lower_ratio Y hY hreal hg n)
      (fun n _ => support_copies_le_pairValue Y hY n)

/-- The supremum definition is the genuine root-limit value. -/
theorem tendsto_supportRoot_regularized (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hreal : Yᵀ = Y) :
    Tendsto (supportRoot Y) atTop (𝓝 (regularizedSupport Y)) := by
  rw [regularizedSupport_eq_pairValue Y hY hreal]
  exact tendsto_supportRoot Y hY hreal

/-- The regularized score is determined exactly by the actual two-copy
separable-input optimization. -/
theorem regularizedSupport_eq_sqrt_support_two (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hreal : Yᵀ = Y) :
    regularizedSupport Y = Real.sqrt (support (copies (K := Fin 2) Y)) := by
  rw [regularizedSupport_eq_pairValue Y hY hreal,
    ← pairValue_sq_of_symmetric Y hreal, Real.sqrt_sq (pairValue_nonneg Y)]

end RegularizedSupport

end Extensions.RepetitionRate
