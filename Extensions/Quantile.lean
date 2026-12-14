import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar shape criterion for a Gaussian quantile. The approximation
uses finitely many global affine minorants, with nonnegative slopes and
intercepts. The probabilistic input is separate. -/
namespace Extensions.Quantile
open Set
noncomputable section

def Shape (f : ℝ → ℝ) :=
  Monotone f ∧ ConvexOn ℝ univ f ∧ ∀ x t : ℝ, 1 ≤ t → f (t*x) ≤ t*f x

def Minorant (f : ℝ → ℝ) (a b : ℝ) :=
  0 ≤ a ∧ 0 ≤ b ∧ ∀ y, a*y+b ≤ f y

def Supports (f : ℝ → ℝ) :=
  ∀ x, ∃ a b, Minorant f a b ∧ f x = a*x+b

def FiniteApprox (f : ℝ → ℝ) :=
  ∀ (R ε : ℝ), 0 < ε → ∃ t : Finset (ℝ × ℝ),
    (∀ p ∈ t, Minorant f p.1 p.2) ∧
    ∀ x ∈ Icc (-R) R, ∃ p ∈ t, f x - ε < p.1*x+p.2

theorem supporting {f : ℝ → ℝ} (hf : Shape f) : Supports f := by
  obtain ⟨hm,hc,hd⟩ := hf
  intro x
  let L : Set ℝ := {r | ∃ y < x, r = (f x-f y)/(x-y)}
  have ex : (f x-f (x-1))/(x-(x-1)) ∈ L := ⟨x-1,by linarith,rfl⟩
  have ub (z : ℝ) (hz : x < z) : ∀ r ∈ L, r ≤ (f z-f x)/(z-x) := by
    rintro _ ⟨y,hy,rfl⟩
    exact hc.slope_mono_adjacent (mem_univ _) (mem_univ _) hy hz
  have hb : BddAbove L := ⟨_,ub (x+1) (by linarith)⟩
  let a := sSup L
  have ha : 0 ≤ a := le_trans
    (div_nonneg (sub_nonneg.mpr (hm (show x-1 ≤ x by linarith))) (by linarith))
    (le_csSup hb ex)
  have he (y : ℝ) : a*y+(f x-a*x) ≤ f y := by
    rcases lt_trichotomy y x with h|rfl|h
    · have h1 : (f x-f y)/(x-y) ≤ a := le_csSup hb ⟨y,h,rfl⟩
      linarith [(div_le_iff₀ (sub_pos.mpr h)).mp h1]
    · linarith
    · have h1 : a ≤ (f y-f x)/(y-x) := csSup_le ⟨_,ex⟩ (ub y h)
      linarith [(le_div_iff₀ (sub_pos.mpr h)).mp h1]
  exact ⟨a,f x-a*x,⟨ha,by linarith [he (2*x),hd x 2 (by norm_num)],he⟩,by ring⟩

theorem approx {f : ℝ → ℝ} (hf : Shape f) : FiniteApprox f := by
  intro R ε hε
  classical
  have c := continuousOn_univ.mp (hf.2.1.continuousOn isOpen_univ)
  choose a b h he using supporting hf
  let U : ℝ → Set ℝ := fun x => {y | f y-ε < a x*y+b x}
  have o (x) : IsOpen (U x) := isOpen_lt (c.sub continuous_const)
    ((continuous_const.mul continuous_id).add continuous_const)
  have v : Icc (-R) R ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,show f x-ε < a x*x+b x by rw [he x]; linarith⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U o v
  refine ⟨s.image (fun i => (a i,b i)),?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact h i
  · intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨(a i,b i),Finset.mem_image.mpr ⟨i,hi,rfl⟩,hx'⟩

theorem compare {f : ℝ → ℝ} (hf : FiniteApprox f) (x u : ℝ)
    (h : ∀ a b, Minorant f a b → a*x+b ≤ u) : f x ≤ u := by
  by_contra! h'
  obtain ⟨s,hs,hh⟩ := hf |x| (f x-u) (sub_pos.mpr h')
  obtain ⟨p,hp,e⟩ := hh x ⟨neg_abs_le x,le_abs_self x⟩
  linarith [h p.1 p.2 (hs p hp)]

theorem of_approx {f : ℝ → ℝ} (hf : FiniteApprox f) : Shape f := by
  refine ⟨?_,⟨convex_univ,?_⟩,?_⟩
  · intro x y hxy
    apply compare hf
    rintro a b ⟨ha,_,h⟩
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hxy ha) b).trans (h y)
  · intro x _ y _ u v hu hv he
    simp only [smul_eq_mul]
    apply compare hf
    rintro a b ⟨_,_,h⟩
    linarith [mul_le_mul_of_nonneg_left (h x) hu, mul_le_mul_of_nonneg_left (h y) hv,
      congrArg (fun w : ℝ => w*b) he]
  · intro x t ht
    apply compare hf
    rintro a b ⟨_,hb,h⟩
    linarith [mul_le_mul_of_nonneg_left (h x) (show 0 ≤ t by linarith),
      mul_le_mul_of_nonneg_right ht hb]

/-- Compact approximation by finite maxima is equivalent to the
three scalar conditions. The approximation is from below globally. -/
theorem shape_iff_finite (f : ℝ → ℝ) : Shape f ↔ FiniteApprox f :=
  ⟨approx,of_approx⟩

theorem excluded : ¬Shape (fun x : ℝ => max 0 (x-1)) := by
  intro h
  have e := h.2.2 1 2 (by norm_num)
  norm_num at e

open Filter Topology

/-- The ray limit can be evaluated on the Gaussian side. No smoothness
of the quantile, including at a possible atom, is required. -/
theorem shape_of_ray_limits {f : ℝ → ℝ} (hm : Monotone f) (hc : ConvexOn ℝ univ f)
    (tail : ∀ x : ℝ, ∃ l ≤ f x, Tendsto (fun u : ℝ => f (u*x)/u) atTop (𝓝 l)) :
    Shape f := by
  refine ⟨hm,hc,?_⟩
  intro x t ht
  rcases ht.eq_or_lt with h|h
  · rw [← h,one_mul,one_mul]
  let g : ℝ → ℝ := fun u => f (u*x)
  have hg : ConvexOn ℝ univ g := by
    refine ⟨convex_univ,?_⟩
    intro y _ z _ a b ha hb e
    simpa [g,smul_eq_mul,add_mul,mul_assoc] using
      hc.2 (mem_univ (y*x)) (mem_univ (z*x)) ha hb e
  let a := (f (t*x)-f x)/(t-1)
  obtain ⟨l,hl,lim⟩ := tail x
  have cmp : a ≤ l := by
    let b := f (t*x)-a*t
    have tend : Tendsto (fun u : ℝ => a + b/u) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x:=a) (f:=atTop)).add
        (tendsto_const_nhds (x:=b) |>.div_atTop tendsto_id)
    apply le_of_tendsto_of_tendsto tend lim
    filter_upwards [eventually_gt_atTop t] with u hu
    have e : a ≤ (f (u*x)-f (t*x))/(u-t) := by
      simpa [g,a] using hg.slope_mono_adjacent (mem_univ 1) (mem_univ u) h hu
    have hpos : 0 < u := by linarith
    have h1 := (le_div_iff₀ (sub_pos.mpr hu)).mp e
    rw [show a+b/u=(a*u+b)/u by field_simp]
    apply (div_le_div_iff_of_pos_right hpos).mpr
    unfold b
    linarith
  have bound : (f (t*x)-f x)/(t-1) ≤ f x := cmp.trans hl
  linarith [(div_le_iff₀ (sub_pos.mpr h)).mp bound]

theorem pointwise_limit {q : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ i, Shape (q i)) (lim : ∀ x, Tendsto (fun i => q i x) atTop (𝓝 (f x))) :
    Shape f := by
  refine ⟨?_,⟨convex_univ,?_⟩,?_⟩
  · intro x y he
    exact le_of_tendsto_of_tendsto (lim x) (lim y) (Eventually.of_forall fun i => (h i).1 he)
  · intro x hx y hy a b ha hb e
    simp only [smul_eq_mul]
    apply le_of_tendsto_of_tendsto (lim _) (((lim x).const_mul a).add ((lim y).const_mul b))
    exact Eventually.of_forall fun i => (h i).2.1.2 hx hy ha hb e
  · intro x t ht
    exact le_of_tendsto_of_tendsto (lim _) ((lim x).const_mul t)
      (Eventually.of_forall fun i => (h i).2.2 x t ht)

/-- The weighted signed count equation in the rank-one obstruction
has at most one tilt. All list multiplicities have positive weight. -/
theorem tilt_unique {n : ℕ} (a w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (ne : ∃ i, a i ≠ 0) :
    Function.Injective (fun t : ℝ => ∑ i, w i*a i*Real.exp (-t*a i)) := by
  apply StrictAnti.injective
  intro t u htu
  obtain ⟨k,hk⟩ := ne
  have cmp (i) (hi : a i ≠ 0) :
      w i*a i*Real.exp (-u*a i) < w i*a i*Real.exp (-t*a i) := by
    rcases lt_or_gt_of_ne hi with h|h
    · exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_neg_right (neg_lt_neg htu) h)) (mul_neg_of_pos_of_neg (hw i) h)
    · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_right (neg_lt_neg htu) h)) (mul_pos (hw i) h)
  refine Finset.sum_lt_sum ?_ ⟨k,Finset.mem_univ _,cmp k hk⟩
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  · exact (cmp i hi).le

end
end Extensions.Quantile
