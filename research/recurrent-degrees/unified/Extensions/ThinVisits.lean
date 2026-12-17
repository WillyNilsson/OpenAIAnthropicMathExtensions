import Extensions.ThinDecoder
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A finite trigonometric moment suffices for the three simultaneous hits.
The scale and moment conditions are explicit. The analytic estimate for
nonconstant frequencies in the application is a separate input. -/
namespace Extensions.ThinVisits
open ThinDecoder Finset

noncomputable def turn (j : GroupId) (t : ℕ) : ℝ :=
  ((gaussian j t).1 : ℝ) / (d j : ℝ)^t

noncomputable def peak (r : ℕ) (j : GroupId) (t : ℕ) : ℝ :=
  ((1 + turn j t)/2)^(r*r)

noncomputable def joint (r x n : ℕ) : ℝ :=
  peak r 0 n * peak r 1 (n+x) * peak r 2 (n+2*x)

def Moments (m : ℕ) : Prop :=
  ∀ x : ℕ, ∃ r N : ℕ, 0 < r ∧ 2*(2*N+2*x)*2^m < r^m ∧
    (N : ℝ) * (1/2 : ℝ)^r < ∑ i ∈ range N, joint r x (N+i)

private theorem dpos (j : GroupId) : (0:ℝ) < d j := by
  have h : 0 < d j := by unfold d; split_ifs <;> decide
  exact_mod_cast h

theorem turn_bounds (j : GroupId) (t : ℕ) : -1 ≤ turn j t ∧ turn j t ≤ 1 := by
  have e : ((gaussian j t).1 : ℝ)^2 + ((gaussian j t).2 : ℝ)^2 =
      ((d j : ℝ)^t)^2 := by exact_mod_cast norm_sq j t
  have h := pow_pos (dpos j) t
  unfold turn
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> nlinarith [sq_nonneg ((gaussian j t).2 : ℝ)]

theorem peak_bounds (r : ℕ) (j : GroupId) (t : ℕ) :
    0 ≤ peak r j t ∧ peak r j t ≤ 1 := by
  obtain ⟨l,u⟩ := turn_bounds j t
  have h : 0 ≤ (1 + turn j t)/2 := by linarith
  exact ⟨pow_nonneg h _,pow_le_one₀ h (by linarith)⟩

private theorem close {r : ℕ} {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1)
    (e : (1/2:ℝ)^r < u^(r*r)) : (r:ℝ)*(1-u) < 1 := by
  by_contra! h
  have f : (2:ℝ) ≤ (1 + (1-u))^r :=
    le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ 1-u) r)
  have g : u^r ≤ 1/2 := by
    have m := mul_le_mul_of_nonneg_right f (pow_nonneg a r)
    rw [← mul_pow] at m
    have p := pow_le_one₀ (show 0 ≤ (1+(1-u))*u by nlinarith)
      (by nlinarith [sq_nonneg (1-u)]) (n := r)
    linarith
  exact e.not_ge (by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg a _) g r)

theorem hit_of_peak {r m t : ℕ} {j : GroupId} (hr : 0 < r)
    (scale : 2*t*2^m < r^m) (high : (1/2:ℝ)^r < peak r j t) :
    0 < values m j t := by
  obtain ⟨l,u⟩ := turn_bounds j t
  have h := close (by linarith : 0 ≤ (1+turn j t)/2) (by linarith) high
  have b : (r:ℝ)*(1-turn j t) ≤ 2 := by linarith
  have w := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr u)) b m
  rw [mul_pow] at w
  have c : (2:ℝ)*t*2^m < (r:ℝ)^m := by exact_mod_cast scale
  have k := lt_of_le_of_lt (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 2*(t:ℝ))) c
  have gap : 2*(t:ℝ)*(1-turn j t)^m < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ (r:ℝ)^m)
    nlinarith only [k]
  have dp := pow_pos (dpos j) t
  have a : (d j:ℝ)^t * (1-turn j t) = (d j:ℝ)^t - (gaussian j t).1 := by
    unfold turn
    rw [mul_sub, mul_one, mul_div_cancel₀ _ dp.ne']
  have good : (2:ℝ)*t*((d j:ℝ)^t - (gaussian j t).1)^m < (d j:ℝ)^(m*t) := by
    rw [← a,mul_pow,Nat.mul_comm m t,pow_mul]
    nlinarith only [mul_lt_mul_of_pos_left gap (pow_pos dp m)]
  unfold values
  rw [sub_pos]
  exact_mod_cast good

theorem hits_of_moments {m : ℕ} (a : Moments m) : Hits (values m) := by
  intro x
  obtain ⟨r,N,p,h,s⟩ := a x
  obtain ⟨i,hi,e⟩ : ∃ i ∈ range N, (1/2:ℝ)^r < joint r x (N+i) := by
    by_contra! f
    have b := Finset.sum_le_sum f
    rw [sum_const,card_range,nsmul_eq_mul] at b
    exact s.not_ge b
  rw [mem_range] at hi
  have scale (t) (l : t ≤ 2*N+2*x) : 2*t*2^m < r^m :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 l)) h
  obtain ⟨a₀,b₀⟩ := peak_bounds r 0 (N+i)
  obtain ⟨a₁,b₁⟩ := peak_bounds r 1 (N+i+x)
  obtain ⟨a₂,b₂⟩ := peak_bounds r 2 (N+i+2*x)
  unfold joint at e
  have ab := mul_nonneg a₀ a₁
  have v := e.trans_le (mul_le_of_le_one_right ab b₂)
  exact ⟨N+i,hit_of_peak p (scale _ (by omega)) (v.trans_le (mul_le_of_le_one_right a₀ b₁)),
    hit_of_peak p (scale _ (by omega)) (v.trans_le (mul_le_of_le_one_left a₁ b₀)),
    hit_of_peak p (scale _ (by omega))
      (e.trans_le (mul_le_of_le_one_left a₂ ((mul_le_of_le_one_right a₀ b₁).trans b₀)))⟩

end Extensions.ThinVisits
