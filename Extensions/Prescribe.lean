import Extensions.Laws
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A rational channel realizing several prescribed information variances at
the same capacity. The formulas use nats, so division by (log 2)^2 converts
the reported variances to bits squared. -/
namespace Extensions.Prescribe
open Finset Real Laws
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

def mass (c : I → ℚ) (m : ℕ) : Option (I × Bool) → ℚ
  | none => 1 - (∑ i, c i) / m
  | some (i,true) => c i / ((m:ℚ)*(m+1))
  | some (i,false) => c i / ((m:ℚ)+1)

def ratio (B : ℚ) (r : I → ℚ) (m : ℕ) : Option (I × Bool) → ℚ
  | none => B
  | some (i,true) => B*(r i)^m
  | some (i,false) => B/r i

def target (c r : I → ℚ) := ∑ i, (c i:ℝ)*(log (r i : ℝ))^2

def variance (L : Law I) (C : ℝ) :=
  ∑ i, (L.p i:ℝ) * (log (L.r i:ℝ) - C)^2

private lemma sum_div {K : Type*} [Field K] (f : I → K) (m : K) :
    (∑ i, f i) / m = ∑ i, f i / m := by simp [div_eq_mul_inv,sum_mul]

private lemma total_mass (c : I → ℚ) {m : ℕ} (hm : 0 < m) :
    ∑ i, mass c m i = 1 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,mass,sum_add_distrib,← sum_div]
  have pos : 0 < (m:ℚ) := by exact_mod_cast hm
  field_simp
  ring

private lemma cell (B r c : ℚ) (m : ℕ) (hb : 0 < B) (hr : 1 ≤ r)
    (hc : 0 ≤ c) (hm : 0 < m) :
    B * ((c / ((m:ℚ)*(m+1)))/(B*r^m) + (c / ((m:ℚ)+1))/(B/r)) ≤
      c/m + c*(r-1)/((m:ℚ)+1) := by
  have pos : 0 < (m:ℚ) := by exact_mod_cast hm
  have rp : 0 < r := by linarith
  have le := div_le_self (show 0 ≤ c / ((m:ℚ)*(m+1)) by positivity) (one_le_pow₀ hr (n:=m))
  calc
    _ = (c / ((m:ℚ)*(m+1)))/r^m + c*r/((m:ℚ)+1) := by field_simp
    _ ≤ c / ((m:ℚ)*(m+1)) + c*r/((m:ℚ)+1) := add_le_add_left le _
    _ = _ := by field_simp; ring

private lemma fits (B : ℚ) (c r : I → ℚ) (m : ℕ) (hb : 1 < B)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 1 ≤ r i) (hm : 0 < m)
    (budget : (∑ i, c i*(r i-1)) ≤ ((m:ℚ)+1)*(B-1)) :
    ∑ i, mass c m i / ratio B r m i ≤ 1 := by
  have pos : 0 < (m:ℚ) := by exact_mod_cast hm
  have bp : 0 < B := by linarith
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  apply (mul_le_mul_iff_right₀ bp).mp
  rw [mul_add,mul_sum]
  simp only [Fintype.sum_bool,mass,ratio,mul_div_cancel₀ _ bp.ne',mul_one]
  have b := sum_le_sum (s := (univ : Finset I))
    (fun i _ => cell B (r i) (c i) m bp (hr i) (hc i) hm)
  rw [sum_add_distrib,← sum_div,← sum_div] at b
  have h : (∑ i, c i*(r i-1))/((m:ℚ)+1) ≤ B-1 :=
    (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (B-1)])
  linarith only [b,h]

/-- At each index the two rare atoms cancel in the first log moment
and supply exactly one prescribed summand in the second. -/
def law (B : ℚ) (c r : I → ℚ) (m : ℕ) (hb : 1 < B)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 1 ≤ r i) (hm : 0 < m)
    (room : (∑ i, c i) ≤ m)
    (budget : (∑ i, c i*(r i-1)) ≤ ((m:ℚ)+1)*(B-1)) :
    Law (Option (I × Bool)) where
  p := mass c m
  r := ratio B r m
  nonneg := by
    have pos : 0 < (m:ℚ) := by exact_mod_cast hm
    rintro (_|⟨i,_|_⟩)
    · exact sub_nonneg.mpr ((div_le_one pos).mpr room)
    · exact div_nonneg (hc i) (by positivity)
    exact div_nonneg (hc i) (by positivity)
  unit := total_mass c hm
  pos := by
    have b : 0 < B := by linarith
    have k (i : I) : 0 < r i := zero_lt_one.trans_le (hr i)
    rintro (_|⟨i,_|_⟩)
    · exact b
    · exact div_pos b (k i)
    exact mul_pos b (pow_pos (k i) _)
  fit := fits B c r m hb hc hr hm budget

private lemma raw (B : ℚ) (c r : I → ℚ) (m : ℕ) (hb : 1 < B)
    (hr : ∀ i, 1 ≤ r i) (hm : 0 < m) (i : I) :
    let P := fun t => (mass c m (some (i,t)):ℝ)
    let L := fun t => log (ratio B r m (some (i,t)) : ℝ)
    (∑ t, P t * L t) = (c i:ℝ) * log B / m ∧
    (∑ t, P t * (L t - log B)^2) = (c i:ℝ)*(log (r i:ℝ))^2 := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have bp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by linarith)
  have rp : (0:ℝ) < r i := by exact_mod_cast (zero_lt_one.trans_le (hr i))
  dsimp only
  simp only [Fintype.sum_bool,mass,ratio]
  push_cast
  rw [Real.log_mul bp.ne' (pow_ne_zero _ rp.ne'),Real.log_pow,Real.log_div bp.ne' rp.ne']
  constructor <;> field_simp <;> ring

/-- The prescribed law has the required two log moments. -/
theorem law_moments (B : ℚ) (c r : I → ℚ) (m : ℕ) (hb : 1 < B)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 1 ≤ r i) (hm : 0 < m)
    (room : (∑ i, c i) ≤ m)
    (budget : (∑ i, c i*(r i-1)) ≤ ((m:ℚ)+1)*(B-1)) :
    let L := law B c r m hb hc hr hm room budget
    L.mean = log B ∧ variance L (log B) = target c r := by
  intro L
  have a := raw B c r m hb hr hm
  dsimp only at a
  constructor
  · unfold Law.mean
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [L,law,fun i => (a i).1]
    simp only [mass,ratio]
    push_cast
    rw [← sum_div,← sum_mul]
    ring
  unfold variance
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [L,law,fun i => (a i).2]
  simp only [ratio,sub_self,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_add,target]

/-- A common parameter for every prescribed sum in a finite list. -/
theorem prescribe (B : ℚ) (hb : 1 < B) (c r : A → I → ℚ)
    (hc : ∀ a i, 0 ≤ c a i) (hr : ∀ a i, 1 ≤ r a i) :
    ∃ L : A → Law (Option (I × Bool)), ∀ a,
      (L a).mean = log B ∧ variance (L a) (log B) = target (c a) (r a) := by
  let cost := fun a => (∑ i, c a i) + (∑ i, c a i*(r a i-1))/(B-1)
  have dn := sub_pos.mpr hb
  have pn (a : A) : 0 ≤ ∑ i, c a i := sum_nonneg fun i _ => hc a i
  have rn (a : A) : 0 ≤ (∑ i, c a i*(r a i-1))/(B-1) :=
    div_nonneg (sum_nonneg fun i _ => mul_nonneg (hc a i) (sub_nonneg.mpr (hr a i))) dn.le
  have nn (a : A) : 0 ≤ cost a := add_nonneg (pn a) (rn a)
  obtain ⟨m,hm⟩ := exists_nat_gt (∑ a, cost a)
  have pos : 0 < m := by
    exact_mod_cast lt_of_le_of_lt (sum_nonneg fun a _ => nn a) hm
  have bound (a : A) : cost a < m :=
    lt_of_le_of_lt (single_le_sum (f:=cost) (fun i _ => nn i) (mem_univ a)) hm
  have room (a : A) : (∑ i, c a i) ≤ m :=
    le_trans (le_add_of_nonneg_right (rn a)) (bound a).le
  have fit (a : A) : (∑ i, c a i*(r a i-1)) ≤ ((m:ℚ)+1)*(B-1) := by
    apply (div_le_iff₀ dn).mp
    exact (le_add_of_nonneg_left (pn a)).trans ((bound a).le.trans (by linarith))
  exact ⟨fun a => law B (c a) (r a) m hb (hc a) (hr a) pos (room a) (fit a),
    fun a => law_moments B (c a) (r a) m hb (hc a) (hr a) pos (room a) (fit a)⟩

def joint {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (W : X → Y → ℝ) :=
  ∑ x, p x * ∑ y, W x y *
    (log (W x y / out p W y) - information p W)^2

def possible {X Y : Type*} [Fintype X] [Fintype Y] (W : X → Y → ℝ) (v : ℝ) :=
  ∃ p, Prob p ∧ information p W = capacity W ∧ joint p W = v

/-- All and only the convex combinations of the prescribed targets occur
at capacity on one finite stochastic matrix with rational entries. -/
theorem prescribe_channel [Nonempty A] (B : ℚ) (hb : 1 < B) (c r : A → I → ℚ)
    (hc : ∀ a i, 0 ≤ c a i) (hr : ∀ a i, 1 ≤ r a i) :
    ∃ (n : ℕ) (_hn : NeZero n) (W : A → Fin n → ℚ),
     (∀ z, Prob (Law.channel W z)) ∧ capacity (Law.channel W) = log B ∧
     ∀ v, possible (Law.channel W) v ↔
       ∃ u, Prob u ∧ (∑ a, u a * target (c a) (r a)) = v := by
  obtain ⟨L,hl⟩ := prescribe B hb c r hc hr
  obtain ⟨n,hn,W,carry,cap,centered,allmix⟩ := Law.realization L (fun a => (hl a).1)
  have moments (p : A × Fin n → ℝ) (hp : Prob p)
      (opt : information p (Law.channel W) = log B) :
      joint p (Law.channel W) = ∑ a, Law.mixed p a * target (c a) (r a) := by
    have output := (centered p hp).mp opt
    unfold joint
    rw [opt,output]
    have mix := Law.mixture carry p (fun t => (log t - log B)^2)
    calc
      _ = ∑ a, Law.mixed p a * variance (L a) (log B) := by
        simpa only [Law.uniform,variance,one_div, div_inv_eq_mul,mul_comm (n:ℝ)] using mix
      _ = _ := sum_congr rfl fun a _ => congrArg (fun v => Law.mixed p a*v) (hl a).2
  refine ⟨n,hn,W,?_,cap,?_⟩
  · intro z
    refine ⟨fun y => (carry z.1).prob.1 (y+z.2),?_⟩
    exact (Fintype.sum_equiv (Equiv.addRight z.2) _ (fun j => (W z.1 j : ℝ))
      (fun _ => rfl)).trans (carry z.1).prob.2
  intro v
  constructor
  · rintro ⟨p,hp,e,h⟩
    exact ⟨Law.mixed p,Law.mixed_prob hp,(moments p hp (e.trans cap)).symm.trans h⟩
  rintro ⟨u,hu,eq⟩
  obtain ⟨hp,op,id⟩ := allmix u hu
  refine ⟨Law.prior n u,hp,op.trans cap.symm,?_⟩
  rw [moments _ hp op,id,eq]

private lemma two_weights (g : Bool → ℝ) (h : g false ≤ g true) (v : ℝ) :
    (∃ u, Prob u ∧ (∑ a, u a * g a) = v) ↔ v ∈ Set.Icc (g false) (g true) := by
  constructor
  · rintro ⟨u,hp,eq⟩
    rw [← eq]
    have s := hp.2
    rw [Fintype.sum_bool] at s
    rw [Fintype.sum_bool]
    constructor
    · nlinarith only [congrArg (fun x => x * g false) s,
        mul_le_mul_of_nonneg_left h (hp.1 true)]
    nlinarith only [congrArg (fun x => x * g true) s,
      mul_le_mul_of_nonneg_left h (hp.1 false)]
  rintro ⟨lo,hi⟩
  rcases h.eq_or_lt with he|lt
  · refine ⟨fun i => if i then 0 else 1,⟨?_,by simp⟩,?_⟩
    · intro i
      cases i <;> norm_num
    simp
    linarith
  let t := (v - g false)/(g true - g false)
  have dn := sub_pos.mpr lt
  have a : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) dn.le
  have b : t ≤ 1 := (div_le_one dn).mpr (by linarith)
  refine ⟨fun i => if i then t else 1-t,⟨?_,by simp⟩,?_⟩
  · intro i
    cases i
    · exact sub_nonneg.mpr b
    exact a
  simp
  unfold t
  field_simp
  ring

/-- Prescribing exactly the interval of variances of the actual
information density, with no restriction on the optimizing priors. -/
theorem prescribe_interval (B : ℚ) (hb : 1 < B) (c r : Bool → I → ℚ)
    (hc : ∀ a i, 0 ≤ c a i) (hr : ∀ a i, 1 ≤ r a i)
    (h : target (c false) (r false) ≤ target (c true) (r true)) :
    ∃ (n : ℕ) (_hn : NeZero n) (W : Bool → Fin n → ℚ),
     (∀ z, Prob (Law.channel W z)) ∧ capacity (Law.channel W) = log B ∧
     ∀ v, possible (Law.channel W) v ↔
       v ∈ Set.Icc (target (c false) (r false)) (target (c true) (r true)) := by
  obtain ⟨n,hn,W,prob,cap,all⟩ := prescribe_channel B hb c r hc hr
  exact ⟨n,hn,W,prob,cap,fun v =>
    (all v).trans (two_weights (fun a => target (c a) (r a)) h v)⟩

end
end Extensions.Prescribe
