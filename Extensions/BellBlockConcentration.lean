import Extensions.BellCountCoupling
import Extensions.BellBlockLaws

/-!
# Concentration of independent finite blocks

These are finite-sum identities for the actual independent product law.
In particular, the variance bound uses independence, not a variance
assumption supplied as a substitute for the block construction.
-/

noncomputable section

namespace Extensions.BellBlockConcentration

open Finset BellCountCoupling BellWalsh BellFourierFilter BellBlockLaws

def mean {ι : Type} [Fintype ι] (w X : ι → ℝ) : ℝ := ∑ i, w i * X i

def independentWeight {ι : Type} [Fintype ι] (w : ι → ℝ) (k : ℕ)
    (x : Fin k → ι) : ℝ := ∏ j, w (x j)

def countSum {ι : Type} (X : ι → ℝ) (k : ℕ) (x : Fin k → ι) : ℝ := ∑ j, X (x j)

def splitSample (ι : Type) (k : ℕ) : (Fin (k+1) → ι) ≃ ι × (Fin k → ι) where
  toFun := fun x => (x 0, fun j => x j.succ)
  invFun := fun x => Fin.cons x.1 x.2
  left_inv := by intro x; funext j; exact Fin.cases rfl (fun _ => rfl) j
  right_inv := by intro x; rfl

theorem sum_split {ι : Type} [Fintype ι] (k : ℕ) (f : (Fin (k+1) → ι) → ℝ) :
    (∑ x, f x) = ∑ a, ∑ x : Fin k → ι, f (Fin.cons a x) := by
  rw [← (splitSample ι k).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem independentWeight_nonneg {ι : Type} [Fintype ι] (w : ι → ℝ) (k : ℕ)
    (hw : ∀ i, 0 ≤ w i) (x : Fin k → ι) : 0 ≤ independentWeight w k x :=
  Finset.prod_nonneg fun j _ => hw (x j)

theorem independentWeight_sum {ι : Type} [Fintype ι] (w : ι → ℝ) (k : ℕ)
    (mw : ∑ i, w i = 1) : ∑ x, independentWeight w k x = 1 := by
  unfold independentWeight
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => ι) (fun _ i => w i)]
  simp [mw]

theorem independentWeight_cons {ι : Type} [Fintype ι] (w : ι → ℝ) (k : ℕ)
    (a : ι) (x : Fin k → ι) :
    independentWeight w (k+1) (Fin.cons a x) = w a * independentWeight w k x := by
  simp [independentWeight, Fin.prod_univ_succ]

theorem countSum_cons {ι : Type} (X : ι → ℝ) (k : ℕ) (a : ι) (x : Fin k → ι) :
    countSum X (k+1) (Fin.cons a x) = X a + countSum X k x := by
  simp [countSum, Fin.sum_univ_succ]

theorem mean_product_add {ι κ : Type} [Fintype ι] [Fintype κ]
    (u X : ι → ℝ) (v Y : κ → ℝ) (mu : ∑ i, u i = 1) (mv : ∑ j, v j = 1) :
    (∑ i, ∑ j, u i * v j * (X i + Y j)) = mean u X + mean v Y := by
  calc
    _ = ∑ i, ∑ j, ((u i*X i)*v j + u i*(v j*Y j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = mean u X + mean v Y := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mv, mul_one,
        ← Finset.sum_mul, mu, one_mul, mean]

theorem centered_mean {ι : Type} [Fintype ι] (w X : ι → ℝ) (c : ℝ)
    (mw : ∑ i, w i = 1) : (∑ i, w i*(X i-c)) = mean w X-c := by
  simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mw, mean]

theorem mean_independent {ι : Type} [Fintype ι] (w X : ι → ℝ)
    (mw : ∑ i, w i = 1) (k : ℕ) :
    mean (independentWeight w k) (countSum X k) = (k : ℝ) * mean w X := by
  induction k with
  | zero => simp [mean, countSum]
  | succ k ih =>
    change (∑ x, independentWeight w (k+1) x * countSum X (k+1) x) =
      ((k+1 : ℕ) : ℝ) * mean w X
    rw [sum_split]
    simp only [independentWeight_cons, countSum_cons]
    rw [mean_product_add w X (independentWeight w k) (countSum X k) mw
      (independentWeight_sum w k mw)]
    rw [show mean (independentWeight w k) (countSum X k) = (k : ℝ)*mean w X from ih]
    push_cast
    ring

theorem product_secondMoment {ι κ : Type} [Fintype ι] [Fintype κ]
    (u X : ι → ℝ) (v Y : κ → ℝ) (c d : ℝ)
    (mu : ∑ i, u i = 1) (mv : ∑ j, v j = 1)
    (cu : mean u X = c) (cv : mean v Y = d) :
    (∑ i, ∑ j, u i * v j * (X i+Y j-(c+d))^2) =
      secondMoment u X c + secondMoment v Y d := by
  have hu : ∑ i, u i*(X i-c) = 0 := by rw [centered_mean u X c mu, cu, sub_self]
  have hv : ∑ j, v j*(Y j-d) = 0 := by rw [centered_mean v Y d mv, cv, sub_self]
  calc
    _ = ∑ i, ∑ j, ((u i*(X i-c)^2)*v j + u i*(v j*(Y j-d)^2) +
        (2*(u i*(X i-c)))*(v j*(Y j-d))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = secondMoment u X c + secondMoment v Y d := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mv, hv, mul_one, mul_zero,
        add_zero, ← Finset.sum_mul, mu, one_mul, secondMoment]

theorem variance_independent {ι : Type} [Fintype ι] (w X : ι → ℝ)
    (mw : ∑ i, w i = 1) (k : ℕ) :
    secondMoment (independentWeight w k) (countSum X k) ((k : ℝ)*mean w X) =
      (k : ℝ) * secondMoment w X (mean w X) := by
  induction k with
  | zero => simp [secondMoment, countSum]
  | succ k ih =>
    change (∑ x, independentWeight w (k+1) x *
      (countSum X (k+1) x - ((k+1 : ℕ) : ℝ) * mean w X)^2) =
      ((k+1 : ℕ) : ℝ) * secondMoment w X (mean w X)
    rw [sum_split]
    simp only [independentWeight_cons, countSum_cons]
    have hc : ((k+1 : ℕ) : ℝ)*mean w X = mean w X + (k : ℝ)*mean w X := by
      push_cast
      ring
    rw [hc, product_secondMoment w X (independentWeight w k) (countSum X k)
      (mean w X) ((k : ℝ)*mean w X) mw (independentWeight_sum w k mw) rfl
      (mean_independent w X mw k), ih]
    push_cast
    ring

theorem secondMoment_at_mean {ι : Type} [Fintype ι] (w X : ι → ℝ)
    (mw : ∑ i, w i = 1) :
    secondMoment w X (mean w X) = (∑ i, w i*(X i)^2) - (mean w X)^2 := by
  calc
    _ = ∑ i, (w i*(X i)^2 - (2*mean w X)*(w i*X i) + (mean w X)^2*w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, w i*(X i)^2) - (mean w X)^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, mw]
      change (∑ i, w i*(X i)^2) - (2*mean w X)*mean w X + (mean w X)^2*1 = _
      ring

/-- Popoviciu's variance bound for an actual finite law on `[0,m]`. -/
theorem variance_le_quarter {ι : Type} [Fintype ι] (w X : ι → ℝ) (m : ℝ)
    (hw : ∀ i, 0 ≤ w i) (mw : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i ∧ X i ≤ m) :
    secondMoment w X (mean w X) ≤ m^2/4 := by
  rw [secondMoment_at_mean w X mw]
  have hi (i : ι) : w i*(X i)^2 ≤ w i*(m*X i) := by
    exact mul_le_mul_of_nonneg_left (by nlinarith [(hX i).1, (hX i).2]) (hw i)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  have he : (∑ i, w i*(m*X i)) = m*mean w X := by
    rw [mean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hs
  nlinarith [sq_nonneg (mean w X-m/2)]

theorem independent_variance_bound {ι : Type} [Fintype ι] (w X : ι → ℝ) (m : ℝ)
    (hw : ∀ i, 0 ≤ w i) (mw : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i ∧ X i ≤ m) (k : ℕ) :
    secondMoment (independentWeight w k) (countSum X k) ((k : ℝ)*mean w X) ≤
      (k : ℝ)*m^2/4 := by
  rw [variance_independent w X mw]
  have h := mul_le_mul_of_nonneg_left (variance_le_quarter w X m hw mw hX)
    (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  nlinarith

/-- A finite pigeonhole estimate restricted to a set carrying half the mass. -/
theorem exists_good_atom (n : ℕ) (v : Fin (n+1) → ℝ) (E : Fin (n+1) → Prop)
    [DecidablePred E] (hE : 1/2 ≤ ∑ j, if E j then v j else 0) :
    ∃ j, E j ∧ 1 / (2 * ((n : ℝ)+1)) ≤ v j := by
  classical
  by_contra hn
  let b : ℝ := 1 / (2 * ((n : ℝ)+1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hp (j : Fin (n+1)) : (if E j then v j else 0) < b := by
    by_cases hj : E j
    · rw [if_pos hj]
      exact lt_of_not_ge (fun h => hn ⟨j,hj,h⟩)
    · simp [hj, hb]
  have hs := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin (n+1))))
    (fun j _ => (hp j).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hp _⟩
  have he : (∑ _j : Fin (n+1), b) = 1/2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [b]
    push_cast
    field_simp
  rw [he] at hs
  linarith

/-- Chebyshev and finite support produce the actual filter center and
the normalizer lower bound used in the manuscript. -/
theorem exists_center_atom (n : ℕ) (v : Fin (n+1) → ℝ) (c d : ℝ)
    (hv : ∀ j, 0 ≤ v j) (mv : ∑ j, v j = 1) (hd : 0 < d)
    (hvar : secondMoment v (fun j => (j.val : ℝ)) c ≤ d^2/2) :
    ∃ j, |(j.val : ℝ)-c| < d ∧ 1 / (2*((n : ℝ)+1)) ≤ v j := by
  classical
  have hcheb := chebyshev_finite v (fun j => (j.val : ℝ)) c d hv hd
  have hhalf : secondMoment v (fun j => (j.val : ℝ)) c / d^2 ≤ 1/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    linarith
  have hsplit : (∑ j, if d ≤ |(j.val : ℝ)-c| then v j else 0) +
      (∑ j, if |(j.val : ℝ)-c| < d then v j else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← mv]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : d ≤ |(j.val : ℝ)-c|
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  exact exists_good_atom n v (fun j => |(j.val : ℝ)-c| < d) (by linarith)

theorem plusCount_eq_countSum {k m : ℕ} (s : Word (k * m)) :
    (plusCount s : ℝ) =
      countSum (fun t : Word m => (plusCount t : ℝ)) k (blockEquiv k m s) := by
  simp only [plusCount_block, Nat.cast_sum, countSum]

/-- Reindex an arbitrary function of the actual total count through the
independent block coordinates. -/
theorem repeatLaw_count_expectation {m : ℕ} (μ : Word m → ℝ) (k : ℕ)
    (f : ℝ → ℝ) :
    (∑ s, repeatLaw μ k s * f (plusCount s : ℝ)) =
      ∑ a : Fin k → Word m,
        independentWeight μ k a *
          f (countSum (fun t : Word m => (plusCount t : ℝ)) k a) := by
  simp only [plusCount_eq_countSum]
  exact (blockEquiv k m).sum_comp (fun a =>
    independentWeight μ k a * f (countSum (fun t : Word m => (plusCount t : ℝ)) k a))

theorem mean_repeatLaw {m : ℕ} (μ : Word m → ℝ) (k : ℕ)
    (mμ : ∑ s, μ s = 1) :
    mean (repeatLaw μ k) (fun s => (plusCount s : ℝ)) =
      (k : ℝ) * mean μ (fun s => (plusCount s : ℝ)) := by
  calc
    _ = mean (independentWeight μ k)
        (countSum (fun s => (plusCount s : ℝ)) k) :=
      repeatLaw_count_expectation μ k id
    _ = _ := mean_independent μ (fun s => (plusCount s : ℝ)) mμ k

theorem variance_repeatLaw {m : ℕ} (μ : Word m → ℝ) (k : ℕ)
    (mμ : ∑ s, μ s = 1) :
    secondMoment (repeatLaw μ k) (fun s => (plusCount s : ℝ))
        ((k : ℝ) * mean μ (fun s => (plusCount s : ℝ))) =
      (k : ℝ) * secondMoment μ (fun s => (plusCount s : ℝ))
        (mean μ (fun s => (plusCount s : ℝ))) := by
  calc
    _ = secondMoment (independentWeight μ k)
        (countSum (fun s => (plusCount s : ℝ)) k)
        ((k : ℝ) * mean μ (fun s => (plusCount s : ℝ))) :=
      repeatLaw_count_expectation μ k
        (fun x => (x - (k : ℝ) * mean μ (fun s => (plusCount s : ℝ)))^2)
    _ = _ := variance_independent μ (fun s => (plusCount s : ℝ)) mμ k

theorem repeatLaw_variance_bound {m : ℕ} (μ : Word m → ℝ) (k : ℕ)
    (hμ : ∀ s, 0 ≤ μ s) (mμ : ∑ s, μ s = 1) :
    secondMoment (repeatLaw μ k) (fun s => (plusCount s : ℝ))
        ((k : ℝ) * mean μ (fun s => (plusCount s : ℝ))) ≤
      (k : ℝ) * (m : ℝ)^2 / 4 := by
  calc
    _ = secondMoment (independentWeight μ k)
        (countSum (fun s => (plusCount s : ℝ)) k)
        ((k : ℝ) * mean μ (fun s => (plusCount s : ℝ))) :=
      repeatLaw_count_expectation μ k
        (fun x => (x - (k : ℝ) * mean μ (fun s => (plusCount s : ℝ)))^2)
    _ ≤ _ := independent_variance_bound μ (fun s => (plusCount s : ℝ)) (m : ℝ)
      hμ mμ (fun s => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (plusCount_le s)⟩) k

theorem repeatLaw_mean_of_mean {m : ℕ} (μ : Word m → ℝ) (k : ℕ) (p : ℝ)
    (mμ : ∑ s, μ s = 1)
    (hmean : ∑ s, μ s * (plusCount s : ℝ) = (m : ℝ) * p) :
    ∑ s, repeatLaw μ k s * (plusCount s : ℝ) = (k : ℝ) * (m : ℝ) * p := by
  change mean (repeatLaw μ k) (fun s => (plusCount s : ℝ)) = _
  rw [mean_repeatLaw μ k mμ]
  change (k : ℝ) * (∑ s, μ s * (plusCount s : ℝ)) = _
  rw [hmean, mul_assoc]

theorem repeatLaw_variance_bound_of_mean {m : ℕ} (μ : Word m → ℝ)
    (k : ℕ) (p : ℝ) (hμ : ∀ s, 0 ≤ μ s) (mμ : ∑ s, μ s = 1)
    (hmean : ∑ s, μ s * (plusCount s : ℝ) = (m : ℝ) * p) :
    secondMoment (repeatLaw μ k) (fun s => (plusCount s : ℝ))
        ((k : ℝ) * (m : ℝ) * p) ≤ (k : ℝ) * (m : ℝ)^2 / 4 := by
  have h := repeatLaw_variance_bound μ k hμ mμ
  change mean μ (fun s => (plusCount s : ℝ)) = (m : ℝ) * p at hmean
  rw [hmean, ← mul_assoc] at h
  exact h

theorem plusMass_secondMoment {n : ℕ} (μ : Word n → ℝ) (c : ℝ) :
    secondMoment (BellSymmetry.plusMass μ) (fun j => (j.val : ℝ)) c =
      secondMoment μ (fun s => (plusCount s : ℝ)) c :=
  plusMass_expectation μ (fun j => ((j.val : ℝ) - c)^2)

theorem plusMass_repeatLaw_mean {m : ℕ} (μ : Word m → ℝ) (k : ℕ) (p : ℝ)
    (mμ : ∑ s, μ s = 1)
    (hmean : ∑ s, μ s * (plusCount s : ℝ) = (m : ℝ) * p) :
    ∑ j, BellSymmetry.plusMass (repeatLaw μ k) j * (j.val : ℝ) =
      (k : ℝ) * (m : ℝ) * p := by
  rw [plusMass_expectation]
  exact repeatLaw_mean_of_mean μ k p mμ hmean

theorem plusMass_repeatLaw_variance_bound {m : ℕ} (μ : Word m → ℝ)
    (k : ℕ) (p : ℝ) (hμ : ∀ s, 0 ≤ μ s) (mμ : ∑ s, μ s = 1)
    (hmean : ∑ s, μ s * (plusCount s : ℝ) = (m : ℝ) * p) :
    secondMoment (BellSymmetry.plusMass (repeatLaw μ k)) (fun j => (j.val : ℝ))
        ((k : ℝ) * (m : ℝ) * p) ≤ (k : ℝ) * (m : ℝ)^2 / 4 := by
  rw [plusMass_secondMoment]
  exact repeatLaw_variance_bound_of_mean μ k p hμ mμ hmean

theorem exists_repeatLaw_center_atom_of_secondMoment {m : ℕ} (μ : Word m → ℝ)
    (k : ℕ) (c d : ℝ) (hμ : ∀ s, 0 ≤ μ s) (mμ : ∑ s, μ s = 1)
    (hd : 0 < d)
    (hvar : secondMoment (repeatLaw μ k) (fun s => (plusCount s : ℝ)) c ≤ d^2/2) :
    ∃ j : Fin (k * m + 1), |(j.val : ℝ) - c| < d ∧
      1 / (2 * ((k * m : ℕ) + 1 : ℝ)) ≤ BellSymmetry.plusMass (repeatLaw μ k) j := by
  apply exists_center_atom (k * m) (BellSymmetry.plusMass (repeatLaw μ k)) c d
  · intro j
    exact BellSymmetry.shellMass_nonneg (repeatLaw_nonneg hμ k) j.rev
  · rw [BellSymmetry.plusMass_sum, repeatLaw_normalized mμ]
  · exact hd
  · rwa [plusMass_secondMoment]

/-- A normalized nonnegative block with the prescribed count mean supplies
the actual filter center, with an explicit polynomial lower bound on its mass. -/
theorem exists_repeatLaw_center_atom {m : ℕ} (μ : Word m → ℝ)
    (k : ℕ) (p d : ℝ) (hμ : ∀ s, 0 ≤ μ s) (mμ : ∑ s, μ s = 1)
    (hmean : ∑ s, μ s * (plusCount s : ℝ) = (m : ℝ) * p)
    (hd : 0 < d) (hscale : (k : ℝ) * (m : ℝ)^2 / 4 ≤ d^2/2) :
    ∃ j : Fin (k * m + 1), |(j.val : ℝ) - (k : ℝ) * (m : ℝ) * p| < d ∧
      1 / (2 * ((k * m : ℕ) + 1 : ℝ)) ≤ BellSymmetry.plusMass (repeatLaw μ k) j := by
  exact exists_repeatLaw_center_atom_of_secondMoment μ k ((k : ℝ) * (m : ℝ) * p) d
    hμ mμ hd ((repeatLaw_variance_bound_of_mean μ k p hμ mμ hmean).trans hscale)

end Extensions.BellBlockConcentration
