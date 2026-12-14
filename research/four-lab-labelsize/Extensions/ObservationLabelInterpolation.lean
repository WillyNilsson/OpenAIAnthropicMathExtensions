import Extensions.ObservationLabelGrid
import Mathlib.LinearAlgebra.Lagrange

/-!
# Exact interpolation identities for the observation labels

The coefficients in the moving-node differential equation are exactly the
evaluated Lagrange basis.  Consequently their first missing interpolation
moment is the nodal polynomial, with its sign retained explicitly.
-/

noncomputable section

open scoped BigOperators
open Finset Polynomial

namespace Extensions.ObservationLabelInterpolation

open ObservationLabelGrid

variable {m : ℕ}

theorem eval_basis_eq_coefficient (t : ℝ) (y : Fin m → ℝ) (i : Fin m) :
    (Lagrange.basis univ y i).eval t = coefficient t y i := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, coefficient, eval_prod,
    eval_mul, eval_C, eval_sub, eval_X, div_eq_mul_inv, mul_comm]

theorem eval_interpolate_eq_sum (t : ℝ) (y r : Fin m → ℝ) :
    (Lagrange.interpolate univ y r).eval t = ∑ i, coefficient t y i * r i := by
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    eval_basis_eq_coefficient, mul_comm]

/-- Every power strictly below the number of nodes is reproduced exactly. -/
theorem sum_coefficient_mul_pow (t : ℝ) (y : Fin m → ℝ)
    (hy : Function.Injective y) (q : ℕ) (hq : q < m) :
    ∑ i, coefficient t y i * y i ^ q = t ^ q := by
  have hdeg : ((X : ℝ[X]) ^ q).degree < (univ : Finset (Fin m)).card := by
    simpa using hq
  have h := Lagrange.eq_interpolate hy.injOn hdeg
  have he := congrArg (fun p : ℝ[X] => p.eval t) h
  simpa only [eval_pow, eval_X, eval_interpolate_eq_sum] using he.symm

/-- The first unrepresented power has exactly the nodal-polynomial remainder. -/
theorem first_remainder (t : ℝ) (y : Fin m → ℝ)
    (hy : Function.Injective y) :
    t ^ m - ∑ i, coefficient t y i * y i ^ m = ∏ i, (t - y i) := by
  let P : ℝ[X] := X ^ m - Lagrange.nodal univ y
  have hdeg : P.degree < (univ : Finset (Fin m)).card := by
    have heq : ((X : ℝ[X]) ^ m).degree = (Lagrange.nodal univ y).degree := by
      simp
    have hlc : ((X : ℝ[X]) ^ m).leadingCoeff =
        (Lagrange.nodal univ y).leadingCoeff := by
      rw [(monic_X.pow m).leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
    simpa only [degree_X_pow, card_univ, Fintype.card_fin] using
      degree_sub_lt_left heq (pow_ne_zero _ X_ne_zero) hlc
  have heval : ∀ i ∈ (univ : Finset (Fin m)), P.eval (y i) = y i ^ m := by
    intro i hi
    simp only [P, eval_sub, eval_pow, eval_X, Lagrange.eval_nodal_at_node hi,
      sub_zero]
  have hpoly := Lagrange.eq_interpolate_of_eval_eq
    (r := fun i : Fin m => y i ^ m) hy.injOn hdeg heval
  have h := congrArg (fun p : ℝ[X] => p.eval t) hpoly
  simp only [P, eval_sub, eval_pow, eval_X, Lagrange.eval_nodal,
    eval_interpolate_eq_sum] at h
  linarith

/-- Writing the remainder with positive factors exposes its parity sign. -/
theorem signed_first_remainder (t : ℝ) (y : Fin m → ℝ)
    (hy : Function.Injective y) :
    (-1 : ℝ) ^ m * (t ^ m - ∑ i, coefficient t y i * y i ^ m) =
      ∏ i, (y i - t) := by
  rw [first_remainder t y hy]
  calc
    (-1 : ℝ) ^ m * ∏ i, (t - y i) = ∏ i : Fin m, ((-1 : ℝ) * (t - y i)) := by
      rw [prod_mul_distrib]
      simp
    _ = _ := by congr 1; ext i; ring

end Extensions.ObservationLabelInterpolation
