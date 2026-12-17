import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Extensions.Paths

/-! Simultaneous rotations in a late interval. Subtract the first visit
to a popular box from all its late visits. This gives many distinct
returns without requiring rational independence of the speeds. -/
namespace Extensions.Rotation
open Finset Filter Paths Windows
open scoped Classical

variable {v : ℤ → ℝ} {J : Finset ℤ} {P Q : ℕ}

/-- A finite coloring supplies many distinct differences in every
sufficiently long interval. Both endpoints of each difference agree. -/
theorem popular {ι : Type} [Fintype ι] (f : ℕ → ι) :
    ∃ B, ∀ x y : ℕ, 2*B ≤ y → ∃ D : Finset ℕ,
      y < 2*Fintype.card ι*D.card ∧
      ∀ H ∈ D, x ≤ H ∧ H ≤ x+y ∧ ∃ n, f (n+H) = f n := by
  let first (c : Set.range f) := Classical.choose c.property
  obtain ⟨B,hB⟩ := (Set.finite_range first).bddAbove
  refine ⟨B,fun x y hx => ?_⟩
  let s := Icc (x+B) (x+y)
  have size : y < 2*s.card := by simp only [s,Nat.card_Icc]; omega
  let fiber (c : ι) := s.filter (fun i => f i = c)
  obtain ⟨c,_,g⟩ := univ.exists_max_image (fun c => (fiber c).card)
    (show (univ : Finset ι).Nonempty from ⟨f 0,mem_univ _⟩)
  have count : s.card ≤ Fintype.card ι*(fiber c).card := by
    rw [card_eq_sum_card_fiberwise (s := s) (t := univ) (f := f) (by simp [Set.MapsTo])]
    simpa [fiber] using sum_le_card_nsmul univ (fun d => (fiber d).card) (fiber c).card g
  have ne : (fiber c).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,mul_zero] at count
    omega
  obtain ⟨k,hk⟩ := ne
  let key : Set.range f := ⟨c,k,(mem_filter.mp hk).2⟩
  let n := first key
  have nb : n ≤ B := hB (Set.mem_range_self key)
  have init : f n = c := Classical.choose_spec key.property
  have bounds (i) (hi : i ∈ fiber c) : x+B ≤ i ∧ i ≤ x+y :=
    mem_Icc.mp (mem_filter.mp hi).1
  refine ⟨(fiber c).image (fun i => i-n),?_,?_⟩
  · rw [card_image_of_injOn,mul_assoc]
    · omega
    · intro a ha b hb e
      have := bounds _ ha
      have := bounds _ hb
      dsimp at e
      omega
  · intro H h
    obtain ⟨i,p,rfl⟩ := mem_image.mp h
    have := bounds i p
    exact ⟨by omega,by omega,n,by rw [show n+(i-n)=i by omega,init,(mem_filter.mp p).2]⟩

def Raw (v : ℤ → ℝ) (J : Finset ℤ) (P Q H : ℕ) :=
  ∀ j ∈ J, ∃ k : ℕ, |v j*H-(P:ℝ)*k| * Q < 1

private theorem close {a : ℝ} (p : 0 ≤ a) (n H P Q : ℕ)
    (e : ⌊a*(n+H:ℕ)*Q⌋₊ % (P*Q) = ⌊a*n*Q⌋₊ % (P*Q)) :
    ∃ k : ℕ, |a*H-(P:ℝ)*k| * Q < 1 := by
  let u := a*(n+H:ℕ)*Q
  let w := a*n*Q
  let k := ⌊u⌋₊ / (P*Q) - ⌊w⌋₊ / (P*Q)
  have le : ⌊w⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono (by
    unfold w u; gcongr; omega)
  have eq : ⌊u⌋₊ = ⌊w⌋₊ + P*Q*k := by
    unfold k
    rw [Nat.mul_sub]
    have f := Nat.mod_add_div ⌊u⌋₊ (P*Q)
    have g := Nat.mod_add_div ⌊w⌋₊ (P*Q)
    change ⌊u⌋₊ % (P*Q) = ⌊w⌋₊ % (P*Q) at e
    omega
  have e' : (⌊u⌋₊:ℝ) = ⌊w⌋₊ + (P:ℝ)*Q*k := by exact_mod_cast eq
  have move : (a*H-(P:ℝ)*k)*Q = (u-⌊u⌋₊)-(w-⌊w⌋₊) := by
    rw [e']; unfold u w; push_cast; ring
  refine ⟨k,?_⟩
  rw [← abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ) ≤ Q),← abs_mul,move,abs_lt]
  have h := Nat.floor_le (show 0 ≤ u by unfold u; positivity)
  have g := Nat.floor_le (show 0 ≤ w by unfold w; positivity)
  constructor <;> linarith [Nat.lt_floor_add_one u,Nat.lt_floor_add_one w]

/-- At least y/(2(PQ)^r) choices, for r speeds, precision 1/Q and
common period P. The starting threshold can depend on all three. -/
theorem supply (hv : ∀ j, 0 < v j) (J : Finset ℤ) (p : 0 < P) (q : 0 < Q) :
    ∃ b, ∀ x y, b ≤ y → ∃ D : Finset ℕ, y < 2*(P*Q)^J.card*D.card ∧
      ∀ H ∈ D, x ≤ H ∧ H ≤ x+y ∧ Raw v J P Q H := by
  let box (n : ℕ) (j : J) : Fin (P*Q) :=
    ⟨⌊v j*n*Q⌋₊ % (P*Q),Nat.mod_lt _ (Nat.mul_pos p q)⟩
  obtain ⟨b,h⟩ := popular box
  refine ⟨2*b,fun x y hx => ?_⟩
  obtain ⟨D,g,f⟩ := h x y hx
  refine ⟨D,by simpa [Fintype.card_fun] using g,fun H w => ?_⟩
  obtain ⟨a,c,n,e⟩ := f H w
  exact ⟨a,c,fun j hj => close (hv j).le n H P Q (congrArg Fin.val (congrFun e ⟨j,hj⟩))⟩

variable {ι : Type} {C : ι → ℕ → Prop}

/-- Finite lists of additional tests C can reject some of the raw returns.
The precision can be increased and further speeds included first. -/
def Rare (v : ℤ → ℝ) (C : ι → ℕ → Prop) : Prop :=
  ∀ (J : Finset ℤ) (K : Finset ι) (P Q A : ℕ), 0 < P → 0 < Q → 0 < A →
    ∃ (I : Finset ℤ) (R b : ℕ), J ⊆ I ∧ Q ≤ R ∧
      ∀ x ≥ b, ∃ E : Finset ℕ, 2*(P*R)^I.card*E.card ≤ x ∧
        ∀ H, A*x ≤ H → H ≤ A*x+x → Raw v I P R H → H ∉ E → ∀ i ∈ K, C i H

theorem empty (v : ℤ → ℝ) : Rare v (fun _ : Empty => fun _ => True) :=
  fun J _ _ Q _ _ _ _ => ⟨J,Q,0,le_rfl,le_rfl,fun _ _ =>
    ⟨∅,by simp,fun _ _ _ _ _ _ _ => trivial⟩⟩

noncomputable def shift (v : ℤ → ℝ) (H : ℕ) : Move :=
  fun j => ⌊v j*H+1/2⌋₊

theorem base (e : v 0 = 1) (H : ℕ) : shift v H 0 = H := by
  unfold shift
  rw [e,Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

theorem Raw.mono {I : Finset ℤ} {R T H : ℕ} (a : Raw v J P Q H)
    (h : I ⊆ J) (p : R ∣ P) (q : T ≤ Q) : Raw v I R T H := by
  intro j hj
  obtain ⟨k,g⟩ := a j (h hj)
  obtain ⟨d,rfl⟩ := p
  refine ⟨d*k,?_⟩
  push_cast at *
  rw [← mul_assoc]
  exact lt_of_le_of_lt (by gcongr) g

/-- Each basis condition combines a lower threshold, finitely many
speeds, finite precision, one modulus and finitely many decorations. -/
def moves (v : ℤ → ℝ) (C : ι → ℕ → Prop) : Filter Move where
  sets := {s | ∃ (J : Finset ℤ) (K : Finset ι) (P Q b : ℕ), 0 < P ∧ 0 < Q ∧
    ∀ H ≥ b, Raw v J P Q H → (∀ i ∈ K, C i H) → shift v H ∈ s}
  univ_sets := ⟨∅,∅,1,1,0,by decide,by decide,fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro x y ⟨J,K,P,Q,b,p,q,e⟩ h
    exact ⟨J,K,P,Q,b,p,q,fun H l a c => h (e H l a c)⟩
  inter_sets := by
    rintro x y ⟨J,K,P,Q,b,p,q,e⟩ ⟨I,M,R,T,d,r,t,g⟩
    refine ⟨J∪I,K∪M,P*R,Q+T,b+d,by positivity,by positivity,fun H l a c => ?_⟩
    exact ⟨e H (by omega) (a.mono subset_union_left (dvd_mul_right _ _) (by omega))
        (fun i f => c i (mem_union_left _ f)),
      g H (by omega) (a.mono subset_union_right (dvd_mul_left _ _) (by omega))
        (fun i f => c i (mem_union_right _ f))⟩

theorem proportional (hv : ∀ j, 0 < v j) (e : v 0 = 1) (r : Rare v C) (a : ℕ) (ha : 0 < a) (A : Move → Prop)
    (h : ∀ᶠ z in moves v C, A z) :
    ∃ n, ∀ x ≥ n, ∃ z, A z ∧ a*x ≤ z 0 ∧ z 0 ≤ a*x+x := by
  obtain ⟨J,K,P,Q,b,p,q,f⟩ := h
  obtain ⟨I,R,d,l,u,g⟩ := r J K P Q a p q ha
  obtain ⟨c,w⟩ := supply hv I p (q.trans_le u)
  refine ⟨b+c+d,fun x hx => ?_⟩
  obtain ⟨D,s,k⟩ := w (a*x) x (by omega)
  obtain ⟨E,m,y⟩ := g x (by omega)
  have diff : ¬ D ⊆ E := fun a => s.not_ge
    ((Nat.mul_le_mul_left _ (card_le_card a)).trans m)
  obtain ⟨H,j,z⟩ := not_subset.mp diff
  obtain ⟨a,t,o⟩ := k H j
  refine ⟨shift v H,f H (by have := Nat.le_mul_of_pos_left x ha; omega) (o.mono l (dvd_refl _) u) (y H a t o z),?_⟩
  rw [base e]
  exact ⟨a,t⟩

theorem returns (hv : ∀ j, 0 < v j) (e : v 0 = 1) (r : Rare v C) :
    Returns (moves v C) := by
  refine ⟨fun A h => by simpa [two_mul] using proportional hv e r 1 (by decide) A h,?_,?_⟩
  · intro j n
    obtain ⟨b,f⟩ := exists_nat_gt ((n:ℝ)/v j)
    refine ⟨∅,∅,1,1,b,by decide,by decide,fun H h _ _ => ?_⟩
    change n ≤ shift v H j
    apply Nat.le_floor
    have := (div_lt_iff₀ (hv j)).mp (f.trans_le (Nat.cast_le.mpr h))
    linarith
  · intro j
    obtain ⟨k,f⟩ := exists_nat_gt (v j+1)
    refine ⟨k,∅,∅,1,1,0,by decide,by decide,fun H h _ _ => ?_⟩
    change shift v H j ≤ k*(shift v H 0+1)
    rw [base e]
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [hv j,mul_le_mul_of_nonneg_right f.le (Nat.cast_nonneg H : (0:ℝ) ≤ H)]

theorem periods (hv : ∀ j, 0 < v j) (C : ι → ℕ → Prop)
    (m : ℕ) (p : 0 < m) (j : ℤ) : ∀ᶠ h in moves v C, m ∣ h j := by
  refine ⟨{j},∅,m,2,0,p,by decide,fun H _ a _ => ?_⟩
  obtain ⟨k,g⟩ := a j (by simp)
  have h := hv j
  change m ∣ shift v H j
  refine ⟨k,?_⟩
  unfold shift
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast at *
  constructor <;> linarith [le_abs_self (v j*H-(m:ℝ)*k),neg_le_abs (v j*H-(m:ℝ)*k)]

theorem decorate (v : ℤ → ℝ) (e : v 0 = 1) (C : ι → ℕ → Prop)
    (i : ι) : ∀ᶠ h in moves v C, C i (h 0) := by
  refine ⟨∅,{i},1,1,0,by decide,by decide,fun H _ _ c => ?_⟩
  change C i (shift v H 0)
  rw [base e]
  exact c i (by simp)

theorem precise (hv : ∀ j, 0 < v j) (e : v 0 = 1) (C : ι → ℕ → Prop)
    (j : ℤ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ h in moves v C, |v j*h 0-h j| < ε := by
  obtain ⟨Q,g⟩ := exists_nat_gt (1/ε)
  have f := (div_lt_iff₀ p).mp g
  refine ⟨{j},∅,1,Q+2,0,by decide,by omega,fun H _ a _ => ?_⟩
  obtain ⟨k,d⟩ := a j (by simp)
  have pos := hv j
  change |v j*shift v H 0-shift v H j| < ε
  simp only [Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_ofNat] at d
  have t := abs_nonneg (v j*H-k)
  have h : |v j*H-k| * 2 < 1 := by
    nlinarith [mul_nonneg t (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
  have l : shift v H j = k := by
    unfold shift
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith [le_abs_self (v j*H-k),neg_le_abs (v j*H-k)]
  rw [base e,l]
  by_contra! r
  nlinarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]

/-- A fixed open comparison recurs. This is the undecorated step
for floor codings and also applies with extra return tests. -/
theorem floorPath (hv : ∀ j, 0 < v j) (e : v 0 = 1) (C : ι → ℕ → Prop)
    (s : ℤ) (a : ℝ) (p : 0 < a) (mul : ∀ j, v (j+s) = a*v j)
    (irr : ∀ n : ℕ, 0 < n → (⌊a*n⌋₊:ℝ) < a*n) :
    ∃ f : Path (moves v C) s, ∀ n, f.f n = ⌊a*n⌋₊ := by
  refine ⟨⟨fun n => ⌊a*n⌋₊,fun x y h => Nat.floor_mono (by gcongr),1,?_⟩,fun _ => rfl⟩
  intro x hx j
  let d := min (a*x-⌊a*x⌋₊) ((⌊a*x⌋₊:ℝ)+1-a*x) / 2
  have l := irr x hx
  have u := Nat.lt_floor_add_one (a*x)
  have t : 0 < d := by unfold d; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  filter_upwards [precise hv e C j (div_pos t p),precise hv e C (j+s) t] with h b c
  rw [mul] at c
  rw [abs_lt] at c
  have y := abs_lt.mp b
  have bl := (div_lt_iff₀ p).mp (by rw [neg_div]; exact y.1 : (-d)/a < v j*h 0-h j)
  have bu := (lt_div_iff₀ p).mp y.2
  have dl : d*2 ≤ a*x-⌊a*x⌋₊ := by unfold d; linarith [min_le_left (a*x-⌊a*x⌋₊) ((⌊a*x⌋₊:ℝ)+1-a*x)]
  have du : d*2 ≤ (⌊a*x⌋₊:ℝ)+1-a*x := by unfold d; linarith [min_le_right (a*x-⌊a*x⌋₊) ((⌊a*x⌋₊:ℝ)+1-a*x)]
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast
  constructor <;> linarith
end Extensions.Rotation
