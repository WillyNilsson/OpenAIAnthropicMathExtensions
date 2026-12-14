import Extensions.BellSymmetry
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Finsupp.Order

/-!
# Integer count laws and the independent reserve construction

The distributions in this file are actual finite histograms. Their total
variation is half the sum of absolute differences. The coupling estimate
keeps the clipping event and the filtered-count tail explicit.
-/

noncomputable section

namespace Extensions.BellCountCoupling

open Finset

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def mass (q : α →₀ ℝ) : ℝ := q.sum fun _ x => x

def l1 (q : α →₀ ℝ) : ℝ := q.sum fun _ x => |x|

def tv (q r : α →₀ ℝ) : ℝ := l1 (q-r) / 2

omit [DecidableEq α] in
theorem l1_nonneg (q : α →₀ ℝ) : 0 ≤ l1 q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq α] in
theorem l1_on (q : α →₀ ℝ) (s : Finset α) (h : q.support ⊆ s) :
    l1 q = ∑ a ∈ s, |q a| := by
  exact Finsupp.sum_of_support_subset q h _ (by intro a ha; simp)

omit [DecidableEq α] in
@[simp] theorem mass_zero : mass (0 : α →₀ ℝ) = 0 := by simp [mass]

omit [DecidableEq α] in
@[simp] theorem l1_zero : l1 (0 : α →₀ ℝ) = 0 := by simp [l1]

omit [DecidableEq α] in
@[simp] theorem mass_single (a : α) (x : ℝ) : mass (Finsupp.single a x) = x := by
  simp [mass]

omit [DecidableEq α] in
@[simp] theorem l1_single (a : α) (x : ℝ) : l1 (Finsupp.single a x) = |x| := by
  simp [l1]

omit [DecidableEq α] in
theorem mass_add (q r : α →₀ ℝ) : mass (q+r) = mass q + mass r := by
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

def massHom : (α →₀ ℝ) →+ ℝ where
  toFun := mass
  map_zero' := mass_zero
  map_add' := mass_add

omit [DecidableEq α] in
theorem mass_sum {ι : Type} (s : Finset ι) (q : ι → α →₀ ℝ) :
    mass (∑ i ∈ s, q i) = ∑ i ∈ s, mass (q i) :=
  map_sum (massHom : (α →₀ ℝ) →+ ℝ) q s

omit [DecidableEq α] in
theorem l1_of_nonneg (q : α →₀ ℝ) (hq : ∀ a, 0 ≤ q a) : l1 q = mass q := by
  exact Finset.sum_congr rfl fun a _ => abs_of_nonneg (hq a)

theorem l1_add_le (q r : α →₀ ℝ) : l1 (q+r) ≤ l1 q + l1 r := by
  let s := q.support ∪ r.support
  rw [l1_on (q+r) s Finsupp.support_add,
    l1_on q s Finset.subset_union_left, l1_on r s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => abs_add_le (q a) (r a)

omit [DecidableEq α] in
theorem l1_neg (q : α →₀ ℝ) : l1 (-q) = l1 q := by
  simp [l1, Finsupp.sum, Finsupp.support_neg]

theorem l1_sub_le (q r : α →₀ ℝ) : l1 (q-r) ≤ l1 q + l1 r := by
  simpa [sub_eq_add_neg, l1_neg] using l1_add_le q (-r)

omit [DecidableEq α] in
theorem l1_smul (c : ℝ) (q : α →₀ ℝ) : l1 (c • q) = |c| * l1 q := by
  rw [l1_on (c • q) q.support Finsupp.support_smul]
  simp [l1, Finsupp.sum, abs_mul, Finset.mul_sum]

theorem l1_sum_le {ι : Type} (s : Finset ι) (q : ι → α →₀ ℝ) :
    l1 (∑ i ∈ s, q i) ≤ ∑ i ∈ s, l1 (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (l1_add_le _ _).trans (add_le_add le_rfl ih)

omit [DecidableEq α] in
theorem tv_nonneg (q r : α →₀ ℝ) : 0 ≤ tv q r := by
  exact div_nonneg (l1_nonneg _) (by norm_num)

omit [DecidableEq α] in
theorem tv_symm (q r : α →₀ ℝ) : tv q r = tv r q := by
  unfold tv
  rw [← neg_sub q r, l1_neg]

theorem tv_triangle (q r s : α →₀ ℝ) : tv q s ≤ tv q r + tv r s := by
  have h := l1_add_le (q-r) (r-s)
  rw [sub_add_sub_cancel] at h
  unfold tv
  linarith

theorem tv_le_one (q r : α →₀ ℝ)
    (hq : ∀ a, 0 ≤ q a) (hr : ∀ a, 0 ≤ r a)
    (mq : mass q = 1) (mr : mass r = 1) : tv q r ≤ 1 := by
  have h := l1_sub_le q r
  rw [l1_of_nonneg q hq, l1_of_nonneg r hr, mq, mr] at h
  unfold tv
  linarith

def histogram {ι : Type} [Fintype ι] (w : ι → ℝ) (X : ι → α) : α →₀ ℝ :=
  ∑ i, Finsupp.single (X i) (w i)

theorem histogram_apply {ι : Type} [Fintype ι] (w : ι → ℝ) (X : ι → α) (a : α) :
    histogram w X a = ∑ i, if X i = a then w i else 0 := by
  simp [histogram, Finsupp.single_apply, eq_comm]

theorem histogram_nonneg {ι : Type} [Fintype ι] (w : ι → ℝ) (X : ι → α)
    (hw : ∀ i, 0 ≤ w i) (a : α) : 0 ≤ histogram w X a := by
  rw [histogram_apply]
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw]

omit [DecidableEq α] in
theorem mass_histogram {ι : Type} [Fintype ι] (w : ι → ℝ) (X : ι → α) :
    mass (histogram w X) = ∑ i, w i := by
  rw [histogram, mass_sum]
  simp

theorem l1_single_sub_le (a b : α) (x : ℝ) (hx : 0 ≤ x) :
    l1 (Finsupp.single a x - Finsupp.single b x) ≤
      2 * (if a = b then 0 else x) := by
  by_cases hab : a = b
  · simp [hab]
  · have h := l1_sub_le (Finsupp.single a x) (Finsupp.single b x)
    simpa [hab, abs_of_nonneg hx, two_mul] using h

/-- The actual histogram coupling bound, with no supplied distance inequality. -/
theorem coupling_bound {ι : Type} [Fintype ι] (w : ι → ℝ)
    (X Y : ι → α) (hw : ∀ i, 0 ≤ w i) :
    tv (histogram w X) (histogram w Y) ≤ ∑ i, if X i = Y i then 0 else w i := by
  have heq : histogram w X - histogram w Y =
      ∑ i, (Finsupp.single (X i) (w i) - Finsupp.single (Y i) (w i)) := by
    simp [histogram, Finset.sum_sub_distrib]
  have h := (l1_sum_le Finset.univ
    (fun i => Finsupp.single (X i) (w i) - Finsupp.single (Y i) (w i))).trans
      (Finset.sum_le_sum fun i _ => l1_single_sub_le (X i) (Y i) (w i) (hw i))
  rw [← heq, ← Finset.mul_sum] at h
  unfold tv
  linarith

theorem tv_mixture_le {ι : Type} [Fintype ι] (w : ι → ℝ)
    (q r : ι → α →₀ ℝ) (hw : ∀ i, 0 ≤ w i) :
    tv (∑ i, w i • q i) (∑ i, w i • r i) ≤ ∑ i, w i * tv (q i) (r i) := by
  have heq : (∑ i, w i • q i) - (∑ i, w i • r i) =
      ∑ i, w i • (q i-r i) := by simp [smul_sub, Finset.sum_sub_distrib]
  have h := l1_sum_le Finset.univ (fun i => w i • (q i-r i))
  simp_rw [l1_smul, abs_of_nonneg (hw _)] at h
  unfold tv
  rw [heq]
  calc
    l1 (∑ i, w i • (q i-r i)) / 2 ≤ (∑ i, w i * l1 (q i-r i)) / 2 := by linarith
    _ = ∑ i, w i * (l1 (q i-r i) / 2) := by simp [Finset.sum_div, mul_div_assoc]

def shift (d : ℤ) (q : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  Finsupp.equivMapDomain (Equiv.addRight d) q

theorem shift_apply (d : ℤ) (q : ℤ →₀ ℝ) (j : ℤ) : shift d q j = q (j-d) := rfl

@[simp] theorem shift_zero (q : ℤ →₀ ℝ) : shift 0 q = q := by
  ext j
  simp [shift_apply]

theorem shift_add (a b : ℤ) (q : ℤ →₀ ℝ) : shift a (shift b q) = shift (a+b) q := by
  ext j
  simp only [shift_apply]
  congr 1
  omega

theorem shift_sub (d : ℤ) (q r : ℤ →₀ ℝ) : shift d (q-r) = shift d q - shift d r := by
  ext j
  simp [shift_apply]

theorem l1_shift (d : ℤ) (q : ℤ →₀ ℝ) : l1 (shift d q) = l1 q := by
  exact Finsupp.sum_equivMapDomain _ _ _

theorem tv_shift (d : ℤ) (q r : ℤ →₀ ℝ) : tv (shift d q) (shift d r) = tv q r := by
  unfold tv
  rw [← shift_sub, l1_shift]

def adjacentVariation (q : ℤ →₀ ℝ) : ℝ := tv (shift 1 q) q

theorem natural_shift_bound (q : ℤ →₀ ℝ) (k : ℕ) :
    tv (shift (k : ℤ) q) q ≤ (k : ℝ) * adjacentVariation q := by
  induction k with
  | zero => simp [tv]
  | succ k ih =>
    have h := tv_triangle (shift 1 (shift (k : ℤ) q)) (shift 1 q) q
    rw [tv_shift, shift_add] at h
    have hs : (1 : ℤ) + (k : ℤ) = ((k+1 : ℕ) : ℤ) := by omega
    rw [hs] at h
    simp only [Nat.cast_add, Nat.cast_one]
    change tv (shift ((k+1 : ℕ) : ℤ) q) q ≤ ((k : ℝ)+1) * adjacentVariation q
    change _ ≤ _ + adjacentVariation q at h
    nlinarith

theorem integer_shift_bound (q : ℤ →₀ ℝ) (d : ℤ) :
    tv (shift d q) q ≤ |(d : ℝ)| * adjacentVariation q := by
  cases d with
  | ofNat k => simpa using natural_shift_bound q k
  | negSucc k =>
    have h := natural_shift_bound q (k+1)
    have he : tv (shift (Int.negSucc k) q) q = tv (shift ((k+1 : ℕ) : ℤ) q) q := by
      rw [← tv_shift ((k+1 : ℕ) : ℤ), shift_add]
      have hz : ((k+1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
      rw [hz, shift_zero, tv_symm]
    rw [he]
    have heq : ((Int.negSucc k : ℤ) : ℝ) = -((k : ℝ)+1) := by simp
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    simpa using h

theorem mass_shift (d : ℤ) (q : ℤ →₀ ℝ) : mass (shift d q) = mass q := by
  exact Finsupp.sum_equivMapDomain _ _ _

theorem shift_nonneg (d : ℤ) (q : ℤ →₀ ℝ) (hq : ∀ j, 0 ≤ q j) (j : ℤ) :
    0 ≤ shift d q j := hq (j-d)

theorem shift_single (d j : ℤ) (x : ℝ) :
    shift d (Finsupp.single j x) = Finsupp.single (j+d) x := by
  exact Finsupp.equivMapDomain_single _ _ _

theorem shift_sum {ι : Type} (s : Finset ι) (q : ι → ℤ →₀ ℝ) (d : ℤ) :
    shift d (∑ i ∈ s, q i) = ∑ i ∈ s, shift d (q i) :=
  map_sum (Finsupp.domCongr (Equiv.addRight d)) q s

theorem shift_histogram {ι : Type} [Fintype ι] (w : ι → ℝ) (X : ι → ℤ) (d : ℤ) :
    shift d (histogram w X) = histogram w (fun i => X i+d) := by
  simp only [histogram, shift_sum, shift_single]

def productWeight {ι κ : Type} (u : ι → ℝ) (v : κ → ℝ) (x : ι × κ) : ℝ :=
  u x.1 * v x.2

theorem productWeight_nonneg {ι κ : Type} (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ k, 0 ≤ v k) (x : ι × κ) :
    0 ≤ productWeight u v x := mul_nonneg (hu x.1) (hv x.2)

omit [DecidableEq α] in
theorem histogram_product {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (X : ι × κ → α) :
    histogram (productWeight u v) X = ∑ i, u i • histogram v (fun k => X (i,k)) := by
  simp [histogram, productWeight, Fintype.sum_prod_type, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul]

theorem raw_count_mixture {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (J : ι → ℤ) (T : κ → ℤ) (j0 : ℤ) :
    histogram (productWeight u v) (fun x => J x.1 + (T x.2-j0)) =
      ∑ i, u i • shift (J i-j0) (histogram v T) := by
  rw [histogram_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [shift_histogram]
  congr 2
  funext k
  ring

omit [DecidableEq α] in
theorem constant_mixture {ι : Type} [Fintype ι] (u : ι → ℝ) (q : α →₀ ℝ)
    (hu : ∑ i, u i = 1) : (∑ i, u i • q) = q := by
  rw [← Finset.sum_smul, hu, one_smul]

/-- Independently adding an almost-fixed integer to an arbitrary finite law.
The target's actual adjacent variation is retained explicitly. -/
theorem raw_count_bound {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (J : ι → ℤ) (T : κ → ℤ) (j0 : ℤ) (W : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ k, 0 ≤ v k)
    (mu : ∑ i, u i = 1) (mv : ∑ k, v k = 1) (hW : 0 ≤ W) :
    tv (histogram (productWeight u v) (fun x => J x.1 + (T x.2-j0))) (histogram v T)
      ≤ (∑ i, if W < |((J i-j0 : ℤ) : ℝ)| then u i else 0)
        + W * adjacentVariation (histogram v T) := by
  classical
  let q := histogram v T
  have hq : ∀ j, 0 ≤ q j := histogram_nonneg v T hv
  have mq : mass q = 1 := (mass_histogram v T).trans mv
  have hD : 0 ≤ adjacentVariation q := tv_nonneg _ _
  have h := tv_mixture_le u (fun i => shift (J i-j0) q) (fun _ => q) hu
  rw [constant_mixture u q mu] at h
  have hpoint (i : ι) : u i * tv (shift (J i-j0) q) q ≤
      u i * (W * adjacentVariation q) +
        (if W < |((J i-j0 : ℤ) : ℝ)| then u i else 0) := by
    by_cases hbad : W < |((J i-j0 : ℤ) : ℝ)|
    · rw [if_pos hbad]
      have hunit := tv_le_one (shift (J i-j0) q) q (shift_nonneg _ q hq) hq
        ((mass_shift _ q).trans mq) mq
      have hb := mul_le_mul_of_nonneg_left hunit (hu i)
      have hn : 0 ≤ u i * (W * adjacentVariation q) := mul_nonneg (hu i) (mul_nonneg hW hD)
      nlinarith
    · rw [if_neg hbad, add_zero]
      exact mul_le_mul_of_nonneg_left
        ((integer_shift_bound q (J i-j0)).trans
          (mul_le_mul_of_nonneg_right (le_of_not_gt hbad) hD)) (hu i)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, mu, one_mul] at hs
  rw [raw_count_mixture]
  exact h.trans (hs.trans_eq (add_comm _ _))

def reserve (l : ℕ) (j0 t : ℤ) : ℤ := max 0 (min (l : ℤ) (t-j0))

theorem reserve_nonneg (l : ℕ) (j0 t : ℤ) : 0 ≤ reserve l j0 t := le_max_left _ _

theorem reserve_le (l : ℕ) (j0 t : ℤ) : reserve l j0 t ≤ l := by
  exact max_le (by exact_mod_cast Nat.zero_le l) (min_le_left _ _)

theorem reserve_exact (l : ℕ) (j0 t : ℤ) (hlo : j0 ≤ t) (hhi : t ≤ j0+l) :
    reserve l j0 t = t-j0 := by
  unfold reserve
  rw [min_eq_right (by omega), max_eq_right (by omega)]

/-- Clipping an independent reserve changes its joint output by at most
the target count's actual clipping probability. -/
theorem clipping_bound {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (J : ι → ℤ) (T : κ → ℤ) (j0 : ℤ) (l : ℕ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ k, 0 ≤ v k) (mu : ∑ i, u i = 1) :
    tv (histogram (productWeight u v) (fun x => J x.1 + reserve l j0 (T x.2)))
      (histogram (productWeight u v) (fun x => J x.1 + (T x.2-j0)))
      ≤ ∑ k, if T k < j0 ∨ j0+l < T k then v k else 0 := by
  classical
  have h := coupling_bound (productWeight u v)
    (fun x => J x.1 + reserve l j0 (T x.2))
    (fun x => J x.1 + (T x.2-j0)) (productWeight_nonneg u v hu hv)
  have hp (x : ι × κ) :
      (if J x.1 + reserve l j0 (T x.2) = J x.1 + (T x.2-j0)
        then 0 else productWeight u v x) ≤
      u x.1 * (if T x.2 < j0 ∨ j0+l < T x.2 then v x.2 else 0) := by
    by_cases hb : T x.2 < j0 ∨ j0+l < T x.2
    · rw [if_pos hb]
      split_ifs
      · exact mul_nonneg (hu _) (hv _)
      · rfl
    · rw [if_neg hb, mul_zero]
      have he := reserve_exact l j0 (T x.2) (by omega) (by omega)
      simp [he]
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hp x)
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, mu, one_mul] at hs
  apply h.trans
  simpa only [Fintype.sum_prod_type] using hs

/-- The exact finite count error of the manuscript's clipped independent
reserve construction. No asymptotic or binomial estimate is assumed. -/
theorem clipped_count_bound {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (J : ι → ℤ) (T : κ → ℤ) (j0 : ℤ) (l : ℕ) (W : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ k, 0 ≤ v k)
    (mu : ∑ i, u i = 1) (mv : ∑ k, v k = 1) (hW : 0 ≤ W) :
    tv (histogram (productWeight u v) (fun x => J x.1 + reserve l j0 (T x.2)))
      (histogram v T) ≤
        (∑ k, if T k < j0 ∨ j0+l < T k then v k else 0) +
        (∑ i, if W < |((J i-j0 : ℤ) : ℝ)| then u i else 0) +
        W * adjacentVariation (histogram v T) := by
  have h := tv_triangle
    (histogram (productWeight u v) (fun x => J x.1 + reserve l j0 (T x.2)))
    (histogram (productWeight u v) (fun x => J x.1 + (T x.2-j0)))
    (histogram v T)
  have hc := clipping_bound u v J T j0 l hu hv mu
  have hr := raw_count_bound u v J T j0 W hu hv mu mv hW
  linarith

def filterNormalizer {ι : Type} [Fintype ι] (w h : ι → ℝ) : ℝ := ∑ i, w i * h i

def filteredWeight {ι : Type} [Fintype ι] (w h : ι → ℝ) (i : ι) : ℝ :=
  w i * h i / filterNormalizer w h

theorem filterNormalizer_nonneg {ι : Type} [Fintype ι] (w h : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i) : 0 ≤ filterNormalizer w h :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hh i)

theorem filterNormalizer_ge_atom {ι : Type} [Fintype ι] (w h : ι → ℝ) (i0 : ι)
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i) (hc : h i0 = 1) :
    w i0 ≤ filterNormalizer w h := by
  have hs := Finset.single_le_sum (f := fun i => w i*h i)
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (hw i) (hh i)) (Finset.mem_univ i0)
  simpa [hc, filterNormalizer] using hs

theorem filteredWeight_nonneg {ι : Type} [Fintype ι] (w h : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i) (i : ι) :
    0 ≤ filteredWeight w h i :=
  div_nonneg (mul_nonneg (hw i) (hh i)) (filterNormalizer_nonneg w h hw hh)

theorem filteredWeight_sum {ι : Type} [Fintype ι] (w h : ι → ℝ)
    (hZ : 0 < filterNormalizer w h) : ∑ i, filteredWeight w h i = 1 := by
  unfold filteredWeight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hZ)

/-- Conditioning by a nonnegative filter preserves an explicit tail bound,
including the actual normalizer. -/
theorem filtered_tail {ι : Type} [Fintype ι] (w h : ι → ℝ) (E : ι → Prop)
    [DecidablePred E] (t : ℝ) (hw : ∀ i, 0 ≤ w i) (mw : ∑ i, w i = 1)
    (hZ : 0 < filterNormalizer w h) (ht : 0 ≤ t) (hE : ∀ i, E i → h i ≤ t) :
    (∑ i, if E i then filteredWeight w h i else 0) ≤ t / filterNormalizer w h := by
  have hp (i : ι) : (if E i then filteredWeight w h i else 0) ≤
      w i * t / filterNormalizer w h := by
    by_cases hi : E i
    · rw [if_pos hi]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hE i hi) (hw i))
        (le_of_lt hZ)
    · rw [if_neg hi]
      exact div_nonneg (mul_nonneg (hw i) ht) (le_of_lt hZ)
  calc
    (∑ i, if E i then filteredWeight w h i else 0) ≤
        ∑ i, w i*t / filterNormalizer w h := Finset.sum_le_sum fun i _ => hp i
    _ = t / filterNormalizer w h := by rw [← Finset.sum_div, ← Finset.sum_mul, mw, one_mul]

def secondMoment {ι : Type} [Fintype ι] (w X : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ i, w i * (X i-c)^2

theorem secondMoment_nonneg {ι : Type} [Fintype ι] (w X : ι → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ secondMoment w X c :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-- Finite Chebyshev bound for an actual weighted law. The supplied center
need not be its mean: the exact centered second moment appears on the right. -/
theorem chebyshev_finite {ι : Type} [Fintype ι] (w X : ι → ℝ) (c d : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : 0 < d) :
    (∑ i, if d ≤ |X i-c| then w i else 0) ≤ secondMoment w X c / d^2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : d ≤ |X i-c|
  · rw [if_pos hi]
    have hs : d^2 ≤ (X i-c)^2 := by nlinarith [sq_abs (X i-c)]
    exact mul_le_mul_of_nonneg_left hs (hw i)
  · rw [if_neg hi, zero_mul]
    exact mul_nonneg (hw i) (sq_nonneg _)

/-- A mean-centered safety margin controls the actual clipping event. -/
theorem clipping_chebyshev {κ : Type} [Fintype κ] (v : κ → ℝ) (T : κ → ℤ)
    (j0 : ℤ) (l : ℕ) (c d : ℝ) (hv : ∀ k, 0 ≤ v k) (hd : 0 < d)
    (hlo : (j0 : ℝ)+d ≤ c) (hhi : c+d ≤ (j0 : ℝ)+l) :
    (∑ k, if T k < j0 ∨ j0+l < T k then v k else 0) ≤
      secondMoment v (fun k => (T k : ℝ)) c / d^2 := by
  classical
  have hp (k : κ) : (if T k < j0 ∨ j0+l < T k then v k else 0) ≤
      (if d ≤ |(T k : ℝ)-c| then v k else 0) := by
    by_cases hb : T k < j0 ∨ j0+l < T k
    · rw [if_pos hb]
      have hfar : d ≤ |(T k : ℝ)-c| := by
        rcases hb with hb | hb
        · have hb' : (T k : ℝ) < (j0 : ℝ) := by exact_mod_cast hb
          have hsign : (T k : ℝ)-c ≤ 0 := by linarith
          rw [abs_of_nonpos hsign]
          linarith
        · have hb' : (j0 : ℝ)+(l : ℝ) < (T k : ℝ) := by exact_mod_cast hb
          have hsign : 0 ≤ (T k : ℝ)-c := by linarith
          rw [abs_of_nonneg hsign]
          linarith
      simp [hfar]
    · rw [if_neg hb]
      split_ifs <;> simp [hv]
  exact (Finset.sum_le_sum fun k _ => hp k).trans (chebyshev_finite v _ c d hv hd)

/-- A fully finite version with an explicit target second moment and filter
normalizer. The target's adjacent variation is a computed finite quantity. -/
theorem filtered_reserve_error {ι κ : Type} [Fintype ι] [Fintype κ]
    (w h : ι → ℝ) (v : κ → ℝ) (J : ι → ℤ) (T : κ → ℤ)
    (j0 : ℤ) (l : ℕ) (W c d t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ h i) (hv : ∀ k, 0 ≤ v k)
    (mw : ∑ i, w i = 1) (mv : ∑ k, v k = 1)
    (hZ : 0 < filterNormalizer w h) (hW : 0 ≤ W) (hd : 0 < d) (ht : 0 ≤ t)
    (hlo : (j0 : ℝ)+d ≤ c) (hhi : c+d ≤ (j0 : ℝ)+l)
    (hTail : ∀ i, W < |((J i-j0 : ℤ) : ℝ)| → h i ≤ t) :
    tv (histogram (productWeight (filteredWeight w h) v)
      (fun x => J x.1 + reserve l j0 (T x.2))) (histogram v T) ≤
      secondMoment v (fun k => (T k : ℝ)) c / d^2 +
      t / filterNormalizer w h + W * adjacentVariation (histogram v T) := by
  have hc := clipped_count_bound (filteredWeight w h) v J T j0 l W
    (filteredWeight_nonneg w h hw hh) hv (filteredWeight_sum w h hZ) mv hW
  have hclip := clipping_chebyshev v T j0 l c d hv hd hlo hhi
  have htail := filtered_tail w h (fun i => W < |((J i-j0 : ℤ) : ℝ)|) t hw mw hZ ht hTail
  linarith

end Extensions.BellCountCoupling
