import Extensions.RepetitionCountConditional
import Extensions.RepetitionEntropyRemainder

/-!
# Quantitative diagonal-count completion

The inequalities here derive positive diagonal counts and their squared
deviation from the actual target/residual counts. They then apply the
literal multinomial lower bound and the event inclusion proved earlier.
-/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset RepetitionClassical RepetitionCountStirling RepetitionEntropyRemainder
open scoped Classical

variable {A P S : Type*} [Fintype A]

theorem card_pairSites [Fintype P] [Fintype S] :
    Fintype.card (PairSites P S) = 2 * Fintype.card P + Fintype.card S := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

theorem square_three (x y z w : ℝ) (h : 2 * w = x - y + z) :
    w^2 ≤ x^2 + y^2 + z^2 := by
  have hs := congrArg (fun a : ℝ => a^2) h
  nlinarith [sq_nonneg (x + y), sq_nonneg (x - z), sq_nonneg (y + z),
    sq_nonneg x, sq_nonneg y, sq_nonneg z]

theorem filler_square_le (f a : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : a ≤ f) :
    ((f : ℝ) * r - a)^2 ≤ (f : ℝ)^2 := by
  have ha' : (a : ℝ) ≤ f := by exact_mod_cast ha
  have hf : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hp : 0 ≤ (f : ℝ) * r := mul_nonneg hf hr
  have hp1 : (f : ℝ) * r ≤ f := mul_le_of_le_one_right hf hr1
  have hb : |(f : ℝ) * r - a| ≤ f := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hf).mpr hb

/-- The actual parity filler leaves a positive diagonal count in every cell. -/
theorem quantitative_filler [Nonempty A]
    (N f m n : ℕ) (hn : n = 2 * N + f)
    (r : A → ℝ) (hr : IsProb r) (k : Counts (A := A) n) (b : A → ℕ)
    (hbtotal : (∑ i, b i) + 2 * m = 2 * N)
    (hf : Fintype.card A ≤ f) (c η t : ℝ) (hη : 0 < η) (hrlo : ∀ i, η ≤ r i)
    (hmdev : ((m : ℝ) - c * N)^2 ≤ t)
    (hbdev : (∑ i, ((b i : ℝ) - 2 * ((N : ℝ) - m) * r i)^2) ≤ t)
    (hmhalf : Real.sqrt t ≤ c * N / 2)
    (hinterior : Real.sqrt (countDistance r k) + Real.sqrt t + f < c * N * η) :
    ∃ a : Counts (A := A) f, ∃ l : Counts (A := A) m,
      (∀ i, k.1 i = b i + 2 * l.1 i + a.1 i) ∧ (∀ i, 0 < l.1 i) ∧
        countDistance r l ≤ countDistance r k + t + (Fintype.card A : ℝ) * (f : ℝ)^2 := by
  have hmlo : c * N / 2 ≤ (m : ℝ) := by
    have h := Real.neg_sqrt_le_of_sq_le hmdev
    linarith
  have hnc : (n : ℝ) = 2 * N + f := by exact_mod_cast hn
  have hkb (i : A) : b i + f < k.1 i := by
    have hv : -Real.sqrt (countDistance r k) ≤ (k.1 i : ℝ) - n * r i :=
      Real.neg_sqrt_le_of_sq_le (Finset.single_le_sum
        (fun j _ => sq_nonneg ((k.1 j : ℝ) - n * r j)) (mem_univ i))
    have hw : (b i : ℝ) - 2 * ((N : ℝ) - m) * r i ≤ Real.sqrt t :=
      Real.le_sqrt_of_sq_le ((Finset.single_le_sum
        (fun j _ => sq_nonneg ((b j : ℝ) - 2 * ((N : ℝ) - m) * r j))
        (mem_univ i)).trans hbdev)
    have hmr : c * N * η ≤ 2 * (m : ℝ) * r i := by
      calc
        c * N * η ≤ (2 * (m : ℝ)) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (hrlo i) (by positivity)
    have hfr : 0 ≤ (f : ℝ) * r i := mul_nonneg (Nat.cast_nonneg _) (hr.1 i)
    have hlt : (b i : ℝ) + f < k.1 i := by
      rw [hnc] at hv
      nlinarith
    exact_mod_cast hlt
  have hsum : (∑ i, k.1 i) = (∑ i, b i) + f + 2 * m := by
    rw [k.2, hn]
    omega
  obtain ⟨a, l, ha, hl, hfa, hkl⟩ := exists_residual_pair_counts
    (Classical.choice (inferInstance : Nonempty A)) k.1 b f m hf (fun i => (hkb i).le) hsum
  have hpos (i : A) : 0 < l i := by
    have hx := hkb i
    have hy := hfa i
    have hz := hkl i
    omega
  refine ⟨⟨a, ha⟩, ⟨l, hl⟩, (fun i => ?_), hpos, ?_⟩
  · change k.1 i = b i + 2 * l i + a i
    have h := hkl i
    omega
  have hpoint (i : A) :
      ((l i : ℝ) - m * r i)^2 ≤ ((k.1 i : ℝ) - n * r i)^2 +
        ((b i : ℝ) - 2 * ((N : ℝ) - m) * r i)^2 + (f : ℝ)^2 := by
    have hid : 2 * ((l i : ℝ) - m * r i) =
        ((k.1 i : ℝ) - n * r i) - ((b i : ℝ) - 2 * ((N : ℝ) - m) * r i) +
          ((f : ℝ) * r i - a i) := by
      have hk : (k.1 i : ℝ) = b i + a i + 2 * l i := by exact_mod_cast hkl i
      rw [hnc]
      nlinarith
    exact (square_three _ _ _ _ hid).trans (add_le_add le_rfl
      (filler_square_le f (a i) (r i) (hr.1 i) (prob_le_one r hr i) (hfa i)))
  have hs := Finset.sum_le_sum (s := (univ : Finset A)) (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  change (∑ i, ((l i : ℝ) - m * r i)^2) ≤ _
  unfold countDistance
  linarith

/-- A fixed positive lower singleton weight gives a count-event probability. -/
theorem countLaw_iid_lower [Fintype S] [DecidableEq S]
    (u : A → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hu : ∀ a, δ ≤ u a)
    (a : Counts (A := A) (Fintype.card S)) :
    δ ^ Fintype.card S ≤ countLaw (iid (I := S) u) a := by
  have hp : 0 ≤ ∏ i, u i ^ a.1 i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hδ.trans (hu i)) _
  have hm : (1 : ℝ) ≤ Nat.multinomial univ a.1 := by
    exact_mod_cast Nat.multinomial_pos univ a.1
  rw [countLaw_iid]
  calc
    _ = ∏ i, δ ^ a.1 i := by rw [Finset.prod_pow_eq_pow_sum, a.2]
    _ ≤ ∏ i, u i ^ a.1 i := Finset.prod_le_prod
      (fun i _ => pow_nonneg hδ _) (fun i _ => pow_le_pow_left₀ hδ (hu i) _)
    _ ≤ _ := by nlinarith

/-- Finite Gaussian lower bound for each quantitatively good environment. -/
theorem conditionalCount_gaussian_lower [Nonempty A]
    [Fintype P] [Fintype S] [DecidableEq P] [DecidableEq S]
    (r u : A → ℝ) (hr : IsProb r) (e : P → Option (A × A))
    (k : Counts (A := A) (Fintype.card (PairSites P S)))
    (hN : 0 < Fintype.card P) (hf : Fintype.card A ≤ Fintype.card S)
    (hbtotal : (∑ i, residualCount e i) + 2 * Fintype.card (diagonalSites e) =
      2 * Fintype.card P)
    (c η t δ : ℝ) (hc : 0 < c) (hη : 0 < η) (hδ : 0 < δ)
    (hrlo : ∀ i, η ≤ r i) (hulo : ∀ i, δ ≤ u i)
    (hmdev : ((Fintype.card (diagonalSites e) : ℝ) - c * Fintype.card P)^2 ≤ t)
    (hbdev : (∑ i, ((residualCount e i : ℝ) -
      2 * ((Fintype.card P : ℝ) - Fintype.card (diagonalSites e)) * r i)^2) ≤ t)
    (hmhalf : Real.sqrt t ≤ c * Fintype.card P / 2)
    (hinterior : Real.sqrt (countDistance r k) + Real.sqrt t + Fintype.card S <
      c * Fintype.card P * η) :
    Real.exp (-(countDistance r k + t + (Fintype.card A : ℝ) * (Fintype.card S : ℝ)^2) /
      (c * Fintype.card P * η / 2) -
      ((Fintype.card A : ℝ) - 1) / 2 * Real.log (Fintype.card (PairSites P S)) -
      Fintype.card A) * δ ^ Fintype.card S ≤ conditionalCount r u e k := by
  obtain ⟨a, l, hkl, hlpos, hlquad⟩ := quantitative_filler
    (Fintype.card P) (Fintype.card S) (Fintype.card (diagonalSites e))
    (Fintype.card (PairSites P S)) card_pairSites r hr k (residualCount e) hbtotal hf
    c η t hη hrlo hmdev hbdev hmhalf hinterior
  have hnr : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr hN
  have hmlo : c * Fintype.card P / 2 ≤ (Fintype.card (diagonalSites e) : ℝ) := by
    have h := Real.neg_sqrt_le_of_sq_le hmdev
    linarith
  have hmpos : (0 : ℝ) < Fintype.card (diagonalSites e) :=
    lt_of_lt_of_le (by positivity) hmlo
  have hminpos : 0 < c * Fintype.card P * η / 2 := by positivity
  have hden : c * Fintype.card P * η / 2 ≤ (Fintype.card (diagonalSites e) : ℝ) * η := by
    have h := mul_le_mul_of_nonneg_right hmlo hη.le
    nlinarith
  have ht : 0 ≤ t := (sq_nonneg _).trans hmdev
  have hD : 0 ≤ countDistance r k + t + (Fintype.card A : ℝ) * (Fintype.card S : ℝ)^2 :=
    add_nonneg (add_nonneg (countDistance_nonneg r k) ht) (by positivity)
  have hquad : countDistance r l / ((Fintype.card (diagonalSites e) : ℝ) * η) ≤
      (countDistance r k + t + (Fintype.card A : ℝ) * (Fintype.card S : ℝ)^2) /
        (c * Fintype.card P * η / 2) := by
    exact (div_le_div_of_nonneg_right hlquad (mul_pos hmpos hη).le).trans
      (div_le_div_of_nonneg_left hD hminpos hden)
  have hcard : Fintype.card (diagonalSites e) ≤ Fintype.card (PairSites P S) := by
    have h := Fintype.card_subtype_le (fun i => e i = none)
    rw [card_pairSites]
    omega
  have hlog := Real.log_le_log hmpos (Nat.cast_le.mpr hcard)
  have hα : 0 ≤ ((Fintype.card A : ℝ) - 1) / 2 := by
    have h : 1 ≤ Fintype.card A := Fintype.card_pos
    have h' : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast h
    linarith
  have hexp := Real.exp_le_exp.mpr (show
      -(countDistance r k + t + (Fintype.card A : ℝ) * (Fintype.card S : ℝ)^2) /
          (c * Fintype.card P * η / 2) -
        ((Fintype.card A : ℝ) - 1) / 2 * Real.log (Fintype.card (PairSites P S)) -
        Fintype.card A ≤
      -countDistance r l / ((Fintype.card (diagonalSites e) : ℝ) * η) -
        ((Fintype.card A : ℝ) - 1) / 2 * Real.log (Fintype.card (diagonalSites e)) -
        Fintype.card A from by
    have h := mul_le_mul_of_nonneg_left hlog hα
    rw [neg_div, neg_div]
    linarith)
  have hmass := countMass_gaussian_lower (Fintype.card (diagonalSites e))
    (Nat.cast_pos.mp hmpos) r hr l hlpos η hη hrlo
  rw [countMass_eq_countLaw] at hmass
  have hsingle := countLaw_iid_lower u δ hδ.le hulo a
  have hu : ∀ i, 0 ≤ u i := fun i => hδ.le.trans (hulo i)
  calc
    _ ≤ Real.exp (-countDistance r l / ((Fintype.card (diagonalSites e) : ℝ) * η) -
        ((Fintype.card A : ℝ) - 1) / 2 * Real.log (Fintype.card (diagonalSites e)) -
        Fintype.card A) * δ ^ Fintype.card S :=
      mul_le_mul_of_nonneg_right hexp (pow_nonneg hδ.le _)
    _ ≤ countLaw (iid (I := diagonalSites e) r) l * countLaw (iid (I := S) u) a :=
      mul_le_mul hmass hsingle (pow_nonneg hδ.le _)
        ((countLaw_isProb _ (iid_isProb r hr)).1 l)
    _ ≤ _ := conditionalCount_ge r u hr hu e k l a hkl

end Extensions.RepetitionCountLaw
