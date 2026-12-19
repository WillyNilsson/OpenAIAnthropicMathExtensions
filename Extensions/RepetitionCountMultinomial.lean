import Extensions.RepetitionCountLaw
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Literal multinomial probabilities of word counts

The coefficient identity below is derived by expanding the actual finite
sum over words. In particular, the multinomial coefficient is not supplied
as a probability axiom or as a count hypothesis.
-/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset RepetitionClassical MvPolynomial
open scoped Classical

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]

def countsFinsupp {n : ℕ} (k : Counts (A := A) n) : A →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm k.1

theorem countsFinsupp_apply {n : ℕ} (k : Counts (A := A) n) (a : A) :
    countsFinsupp k a = k.1 a := rfl

theorem countsFinsupp_injective (n : ℕ) :
    Function.Injective (countsFinsupp (A := A) (n := n)) := by
  intro x y h
  apply Subtype.ext
  exact Finsupp.equivFunOnFinite.symm.injective h

theorem countsFinsupp_sum {n : ℕ} (k : Counts (A := A) n) :
    (countsFinsupp k).sum (fun _ m => m) = n := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact k.2

omit [DecidableEq I] in
theorem countsFinsupp_word (x : I → A) :
    countsFinsupp (wordCounts x) = ∑ i, Finsupp.single (x i) 1 := by
  ext a
  change count x a = (∑ i, Finsupp.single (x i) 1) a
  simp only [count, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem sum_wordMonomial (r : A → ℝ) :
    (∑ x : I → A, monomial (countsFinsupp (wordCounts x)) (iid r x) :
      MvPolynomial A ℝ) = (∑ a, r a • X a) ^ Fintype.card I := by
  simp_rw [countsFinsupp_word, iid, productLaw, monomial_sum_prod,
    ← C_mul_X_eq_monomial]
  rw [← Fintype.prod_sum (fun (_ : I) (a : A) => C (r a) * X a)]
  simp only [Finset.prod_const, Finset.card_univ, smul_eq_C_mul]

theorem countLaw_iid (r : A → ℝ) (k : Counts (A := A) (Fintype.card I)) :
    countLaw (iid (I := I) r) k =
      (Nat.multinomial univ k.1 : ℝ) * ∏ a, r a ^ k.1 a := by
  have h := congrArg (coeff (countsFinsupp k)) (sum_wordMonomial (I := I) r)
  rw [coeff_sum, coeff_linearCombination_X_pow_of_fintype, countsFinsupp_sum, if_pos rfl] at h
  have he (x : I → A) :
      (countsFinsupp (wordCounts x) = countsFinsupp k) ↔ wordCounts x = k :=
    (countsFinsupp_injective _).eq_iff
  simp only [coeff_monomial, he] at h
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] at h
  simpa only [countLaw, fiberMass, Finset.sum_filter, countsFinsupp,
    Finsupp.coe_equivFunOnFinite_symm] using h

theorem countLaw_iid_pos (r : A → ℝ) (hr : ∀ a, 0 < r a)
    (k : Counts (A := A) (Fintype.card I)) : 0 < countLaw (iid (I := I) r) k := by
  rw [countLaw_iid]
  exact mul_pos (by exact_mod_cast Nat.multinomial_pos univ k.1)
    (Finset.prod_pos fun a _ => pow_pos (hr a) _)

end Extensions.RepetitionCountLaw
