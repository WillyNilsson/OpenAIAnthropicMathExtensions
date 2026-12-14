import Extensions.BellFormationOptimum
import Extensions.BellSymmetry
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Actual tensor powers of the two-qubit Bell-sign mixture

The one-copy state is defined from the two literal Bell projectors. Its
tensor power is independently defined by the product of matrix entries on
the per-copy space. The regrouping equivalence puts all Alice indices and
all Bob indices together. The central identity identifies this actual
tensor with the product-law target of the finite operational theorem.
-/

noncomputable section

namespace Extensions.BellTensorPower

open Matrix Finset BellWalsh
open BellSymmetry (exchangeable hammingWeight plusMass)
open scoped MatrixOrder ComplexOrder ComplexConjugate

/-- `false` denotes the plus Bell sign and `true` the minus sign. -/
def bitLaw (p : ℝ) (s : Bool) : ℝ := if s = true then 1 - p else p

/-- Independent signs with plus probability `p`. -/
def productLaw (p : ℝ) (n : ℕ) (s : Word n) : ℝ :=
  ∏ i, bitLaw p (s i)

theorem bitLaw_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (s : Bool) :
    0 ≤ bitLaw p s := by
  cases s <;> simp [bitLaw, hp, sub_nonneg.mpr hp1]

theorem bitLaw_sum (p : ℝ) : ∑ s : Bool, bitLaw p s = 1 := by
  simp [bitLaw]

theorem productLaw_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) (s : Word n) : 0 ≤ productLaw p n s := by
  exact Finset.prod_nonneg (fun i _ => bitLaw_nonneg hp hp1 (s i))

theorem productLaw_sum (p : ℝ) (n : ℕ) : ∑ s, productLaw p n s = 1 := by
  unfold productLaw
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ s => bitLaw p s)]
  simp only [bitLaw_sum, Finset.prod_const_one]

theorem productLaw_exchangeable (p : ℝ) (n : ℕ) : exchangeable (productLaw p n) := by
  intro π s
  exact Equiv.prod_comp π (fun i => bitLaw p (s i))

theorem productLaw_weight (p : ℝ) (n : ℕ) (s : Word n) :
    productLaw p n s = p ^ (n - hammingWeight s) * (1 - p) ^ hammingWeight s := by
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (p := fun i => s i = true)
  have hnot : (univ.filter (fun i : Fin n => ¬s i = true)).card = n - hammingWeight s := by
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    unfold BellSymmetry.hammingWeight BellSymmetry.ones
    omega
  simp only [productLaw, bitLaw, Finset.prod_ite, Finset.prod_const, hnot]
  change (1 - p) ^ hammingWeight s * p ^ (n - hammingWeight s) = _
  exact mul_comm _ _

theorem productLaw_transform (p : ℝ) (n : ℕ) (u : Word n) :
    transform (productLaw p n) u = ∏ i, if u i = true then 2 * p - 1 else 1 := by
  simp only [transform, productLaw, character, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i s => bitLaw p s * bitCharacter s (u i))]
  apply Finset.prod_congr rfl
  intro i _
  cases u i <;> simp [bitLaw, bitCharacter]
  ring

/-- The literal Fourier one-norm of the i.i.d. target. This is the known
zero-error resource benchmark, with no asymptotic approximation asserted. -/
theorem productLaw_budget (p : ℝ) (n : ℕ) :
    fourierBudget (productLaw p n) = (1 + |2 * p - 1|) ^ n := by
  simp only [fourierBudget, productLaw_transform, Finset.abs_prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun _ b => |if b = true then 2 * p - 1 else 1|)]
  simp [add_comm]

/-- The count law in the paper is exactly the binomial mass function,
including `p=0`, `p=1` and the zero-copy algebraic boundary. -/
theorem productLaw_plusMass (p : ℝ) (n : ℕ) (j : Fin (n+1)) :
    plusMass (productLaw p n) j =
      (n.choose j.val : ℝ) * p ^ j.val * (1 - p) ^ (n - j.val) := by
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hr : j.rev.val = n - j.val := by simp [Fin.val_rev]
  rw [plusMass, BellSymmetry.shellMass_eq (productLaw_exchangeable p n),
    productLaw_weight, BellSymmetry.hammingWeight_representative, hr,
    Nat.sub_sub_self hj, Nat.choose_symm hj]
  ring

/-- Unnormalized `(00 + sign * 11)` vector on one two-qubit copy. -/
def rawBitBell (s : Bool) (x : Bool × Bool) : ℂ :=
  if x.1 = x.2 then (bitCharacter s x.1 : ℂ) else 0

/-- Literal projector onto `(00 ± 11)/sqrt 2`. -/
def bitBell (s : Bool) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec (rawBitBell s) (star (rawBitBell s))

/-- The actual one-copy state with plus-sign probability `p`. -/
def oneCopy (p : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  p • bitBell false + (1 - p) • bitBell true

abbrev CopyWord (n : ℕ) := Fin n → Bool × Bool

/-- Actual tensor-product matrix in per-copy ordering. Its entries are
products of one-copy entries, independently of any sign-law mixture. -/
def tensorPower (p : ℝ) (n : ℕ) : Matrix (CopyWord n) (CopyWord n) ℂ :=
  Matrix.of fun x y => ∏ i, oneCopy p (x i) (y i)

/-- Canonical permutation from Alice/Bob word ordering to per-copy ordering. -/
def regroup (n : ℕ) : (Word n × Word n) ≃ CopyWord n where
  toFun := fun x i => (x.1 i, x.2 i)
  invFun := fun x => (fun i => (x i).1, fun i => (x i).2)
  left_inv := by intro x; rfl
  right_inv := by intro x; funext i; exact Prod.mk.eta

/-- The actual tensor state expressed in the two-laboratory word basis. -/
def groupedTensor (p : ℝ) (n : ℕ) : Matrix (Word n × Word n) (Word n × Word n) ℂ :=
  (tensorPower p n).submatrix (regroup n) (regroup n)

/-- Separate the first physical copy from the remaining copies. -/
def splitCopy (n : ℕ) : CopyWord (n+1) ≃ (Bool × Bool) × CopyWord n where
  toFun := fun x => (x 0, fun i => x i.succ)
  invFun := fun x => Fin.cons x.1 x.2
  left_inv := by
    intro x
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv := by intro x; rfl

theorem tensorPower_zero (p : ℝ) : tensorPower p 0 = 1 := by
  ext x y
  have h : x = y := Subsingleton.elim _ _
  subst y
  simp [tensorPower]

/-- The entry-product construction satisfies the usual Kronecker tensor
recursion, with the explicit first-copy equivalence. -/
theorem tensorPower_succ (p : ℝ) (n : ℕ) :
    tensorPower p (n+1) =
      (Matrix.kronecker (oneCopy p) (tensorPower p n)).submatrix (splitCopy n) (splitCopy n) := by
  ext x y
  change (∏ i : Fin (n+1), oneCopy p (x i) (y i)) =
    oneCopy p (x 0) (y 0) * ∏ i : Fin n, oneCopy p (x i.succ) (y i.succ)
  exact Fin.prod_univ_succ _

theorem bitBell_apply (s : Bool) (x y : Bool × Bool) :
    bitBell s x y =
      if x.1 = x.2 ∧ y.1 = y.2 then
        ((bitCharacter s x.1 * bitCharacter s y.1 / 2 : ℝ) : ℂ) else 0 := by
  simp only [bitBell, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, rawBitBell]
  split_ifs <;> simp_all [Complex.real_smul, mul_comm, div_eq_mul_inv]

theorem bitBell_nonneg (s : Bool) : 0 ≤ bitBell s := by
  exact ((Matrix.posSemidef_vecMulVec_self_star (rawBitBell s)).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).nonneg

theorem bitBell_trace (s : Bool) : (bitBell s).trace = 1 := by
  cases s <;> norm_num [Matrix.trace, Fintype.sum_prod_type, bitBell_apply, bitCharacter]

theorem oneCopy_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ oneCopy p := by
  exact add_nonneg ((bitBell_nonneg false).posSemidef.smul hp).nonneg
    ((bitBell_nonneg true).posSemidef.smul (sub_nonneg.mpr hp1)).nonneg

theorem oneCopy_trace (p : ℝ) : (oneCopy p).trace = 1 := by
  simp [oneCopy, Matrix.trace_add, Matrix.trace_smul, bitBell_trace, Complex.real_smul]

theorem oneCopy_sum (p : ℝ) (x y : Bool × Bool) :
    ∑ s : Bool, (bitLaw p s : ℂ) * bitBell s x y = oneCopy p x y := by
  simp [bitLaw, oneCopy, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, add_comm]

theorem bellProjector_tensor (n : ℕ) (s : Word n) (x y : Word n × Word n) :
    bellProjector s x y =
      ∏ i, bitBell (s i) (x.1 i, x.2 i) (y.1 i, y.2 i) := by
  rw [bellProjector_apply]
  by_cases h : x.1 = x.2 ∧ y.1 = y.2
  · rw [if_pos h]
    have hloc (i : Fin n) : x.1 i = x.2 i ∧ y.1 i = y.2 i :=
      ⟨congrFun h.1 i, congrFun h.2 i⟩
    have hb (i : Fin n) :
        bitBell (s i) (x.1 i, x.2 i) (y.1 i, y.2 i) =
          ((bitCharacter (s i) (x.1 i) * bitCharacter (s i) (y.1 i) / 2 : ℝ) : ℂ) := by
      rw [bitBell_apply, if_pos (hloc i)]
    simp_rw [hb]
    rw [← Complex.ofReal_prod]
    congr 1
    simp [Finset.prod_div_distrib, Finset.prod_mul_distrib, character, dimension]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬(x.1 i = x.2 i ∧ y.1 i = y.2 i) := by
      by_contra! hforall
      exact h ⟨funext (fun i => (hforall i).1), funext (fun i => (hforall i).2)⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bitBell_apply, hi])

/-- The physical tensor power, with the canonical laboratory regrouping,
is exactly the orthogonal Bell-sign mixture of the i.i.d. sign law. -/
theorem groupedTensor_eq_mixture (p : ℝ) (n : ℕ) :
    groupedTensor p n = mixture (productLaw p n) := by
  ext x y
  simp only [groupedTensor, Matrix.submatrix_apply, tensorPower, Matrix.of_apply, regroup,
    Equiv.coe_fn_mk, mixture, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    bellProjector_tensor, productLaw, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i s => (bitLaw p s : ℂ) * bitBell s (x.1 i, x.2 i) (y.1 i, y.2 i))]
  simp only [oneCopy_sum]

theorem groupedTensor_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ groupedTensor p n := by
  rw [groupedTensor_eq_mixture]
  exact mixture_nonneg _ (productLaw_nonneg hp hp1 n)

theorem groupedTensor_rt (p : ℝ) (n : ℕ) : Third.rt (groupedTensor p n) = 1 := by
  rw [groupedTensor_eq_mixture, mixture_rt, productLaw_sum]

open BellCompletion (Mat)
open BellTraceNorm (traceDistance)
open BellChannelInput (bell)
open BellProgramCompactness (feasible error)
open BellChannelRepresentation (CompletelyPositive transposeConjugate)

/-- Exact error threshold for the actual tensor target. All channels in
the quantified class are complex-linear, completely positive, trace
preserving on every matrix, and completely PPT-preserving. -/
theorem tensor_operational_error_iff (n : ℕ) (hn : 0 < n)
    (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (eps : ℝ) :
    (∃ F : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n),
      CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      traceDistance (groupedTensor p n) (F bell) ≤ eps) ↔
    ∃ q, feasible (M : ℝ) q ∧ error (productLaw p n) q ≤ eps := by
  simpa only [groupedTensor_eq_mixture] using
    BellFormationOptimum.operational_finite_error_iff hn M hM (productLaw p n)
      (productLaw_nonneg hp hp1 n) (productLaw_sum p n) eps

/-- Both minima are attained for the actual i.i.d. tensor target. The
classical minimizer is compared with every feasible law and the achieved
error with every allowed quantum channel. -/
theorem tensor_operational_optimum (n : ℕ) (hn : 0 < n)
    (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (q : Word n → ℝ)
      (F : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n)),
      feasible (M : ℝ) q ∧
      CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      traceDistance (groupedTensor p n) (F bell) = error (productLaw p n) q ∧
      (∀ r, feasible (M : ℝ) r → error (productLaw p n) q ≤ error (productLaw p n) r) ∧
      (∀ G : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n),
        CompletelyPositive G → (∀ rho, (G rho).trace = rho.trace) →
        CompletelyPositive (transposeConjugate G) →
        error (productLaw p n) q ≤ traceDistance (groupedTensor p n) (G bell)) := by
  simpa only [groupedTensor_eq_mixture] using
    BellFormationOptimum.operational_finite_optimum hn M hM (productLaw p n)
      (productLaw_nonneg hp hp1 n) (productLaw_sum p n)

/-- The exact zero-error threshold for tensor powers. This recovers the
known logarithmic-negativity benchmark and does not identify a
vanishing-error asymptotic cost. -/
theorem tensor_operational_zero_error_iff (n : ℕ) (hn : 0 < n)
    (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∃ F : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n),
      CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      traceDistance (groupedTensor p n) (F bell) = 0) ↔
    (1 + |2 * p - 1|) ^ n ≤ (M : ℝ) := by
  simpa only [groupedTensor_eq_mixture, productLaw_budget] using
    BellFormationOptimum.operational_zero_error_iff hn M hM (productLaw p n)
      (productLaw_nonneg hp hp1 n) (productLaw_sum p n)

/-- The same benchmark in the manuscript's coherence parameter `c`. -/
theorem coherence_operational_zero_error_iff (n : ℕ) (hn : 0 < n)
    (M : ℕ) (hM : 1 ≤ M) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (∃ F : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n),
      CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      traceDistance (groupedTensor ((1 + c) / 2) n) (F bell) = 0) ↔
    (1 + c) ^ n ≤ (M : ℝ) := by
  have hp : (0 : ℝ) ≤ (1 + c) / 2 := by linarith
  have hp1 : (1 + c) / 2 ≤ 1 := by linarith
  have he : 2 * ((1 + c) / 2) - 1 = c := by ring
  simpa only [he, abs_of_nonneg hc] using
    tensor_operational_zero_error_iff n hn M hM ((1 + c) / 2) hp hp1

/-- The exact binomial count distribution of the actual i.i.d. target. -/
def binomialMass (p : ℝ) (n : ℕ) (j : Fin (n+1)) : ℝ :=
  (n.choose j.val : ℝ) * p ^ j.val * (1 - p) ^ (n - j.val)

theorem plusMass_productLaw (p : ℝ) (n : ℕ) :
    plusMass (productLaw p n) = binomialMass p n := by
  funext j
  exact productLaw_plusMass p n j

/-- The actual tensor target is governed by the explicit `n+1`-variable
Krawtchouk program with the literal binomial target distribution. -/
theorem tensor_operational_count_error_iff (n : ℕ) (hn : 0 < n)
    (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (eps : ℝ) :
    (∃ F : Mat (Fin M × Fin M) →ₗ[ℂ] Mat (Word n × Word n),
      CompletelyPositive F ∧ (∀ rho, (F rho).trace = rho.trace) ∧
      CompletelyPositive (transposeConjugate F) ∧
      traceDistance (groupedTensor p n) (F bell) ≤ eps) ↔
    ∃ m : Fin (n+1) → ℝ, BellSymmetry.countFeasible (M : ℝ) m ∧
      BellSymmetry.shellError (binomialMass p n) m ≤ eps := by
  rw [tensor_operational_error_iff n hn M hM p hp hp1 eps]
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨m, hm, hmin, -, -⟩ := BellSymmetry.exists_count_minimizer
      (productLaw p n) (productLaw_exchangeable p n) (M : ℝ) (Nat.cast_nonneg M)
    refine ⟨m, hm, ?_⟩
    have h := (hmin q hq).trans he
    simpa only [plusMass_productLaw] using h
  · rintro ⟨m, hm, he⟩
    refine ⟨BellSymmetry.lawFromPlusMass m,
      (BellSymmetry.lawFromPlusMass_feasible_iff _ _).mpr hm, ?_⟩
    rwa [BellSymmetry.error_lawFromPlusMass (productLaw_exchangeable p n),
      plusMass_productLaw]

end Extensions.BellTensorPower
