import Extensions.Interpolation

/-! A finite threshold computed from any integer recurrence.
Finiteness of its nonnegative range reduces to ultimate positivity
of an explicitly shifted recurrence. Zero roots are allowed. -/
namespace Extensions.Ultimate
open NormalForm Interpolation Recurrences Finset

variable {r p : ℕ} {u : Seq} {c : Fin r → ℤ}

def stepSize (p r : ℕ) := ((p^2)^r).factorial
def Large (p : ℕ) (c : Fin r → ℤ) := ∀ i, (c i).natAbs < p

theorem prime (c : Fin r → ℤ) : ∃ p, p.Prime ∧ Large p c := by
  obtain ⟨p,h,t⟩ := Nat.exists_infinite_primes (univ.sup (fun i => (c i).natAbs)+1)
  exact ⟨p,t,fun i => (le_sup (s := univ) (f := fun i => (c i).natAbs) (mem_univ i)).trans_lt h⟩

private theorem diffEq (h : Equation c u) (s : ℕ) :
    Equation c (fun n => u (n+s)-u n) := by
  intro n
  dsimp only
  rw [Nat.add_right_comm n r s,h (n+s),h n,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sub,Nat.add_right_comm]

/-- Pull divisibility back through the earliest nonzero coefficient.
The initial r positions need no inverse. -/
private theorem back (h : Equation c u) (hp : p.Prime) (l : Large p c)
    {k n : ℕ} (a : r ≤ n) (b : ∀ i > n, (p:ℤ)^k ∣ u i) :
    (p:ℤ)^k ∣ u n := by
  let t := univ.filter (fun i => c i ≠ 0)
  by_cases f : t.Nonempty
  · let i := t.min' f
    have e : c i ≠ 0 := (mem_filter.mp (t.min'_mem f)).2
    have g : p.Coprime (c i).natAbs := hp.coprime_iff_not_dvd.mpr
      (fun d => (l i).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr e) d))
    let m := n-i.val
    have y := b (m+r) (by unfold m; omega)
    rw [h m,← sum_erase_add _ _ (mem_univ i)] at y
    have z : (p:ℤ)^k ∣ ∑ j ∈ univ.erase i, c j*u (m+j.val) := by
      apply dvd_sum
      intro j hj
      by_cases d : c j = 0
      · simp [d]
      have s : i ≤ j := min'_le _ _ (mem_filter.mpr ⟨mem_univ j,d⟩)
      have v : i.val < j.val := lt_of_le_of_ne s (fun h => (mem_erase.mp hj).1 (Fin.ext h.symm))
      exact dvd_mul_of_dvd_right (b _ (by unfold m; omega)) _
    have w := (dvd_add_right z).mp y
    rw [show m+i.val=n by unfold m; omega,← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul] at w
    rw [← Nat.cast_pow,Int.natCast_dvd]
    exact (g.pow_left k).dvd_of_dvd_mul_left w
  · have z (i : Fin r) : c i = 0 := by
      by_contra x
      exact f ⟨i,mem_filter.mpr ⟨mem_univ _,x⟩⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' a
    simp [h m,z]

/-- If a block repeats modulo p^k, its difference vanishes on the
entire tail modulo p^k. -/
private theorem spread (h : Equation c u) (hp : p.Prime) (l : Large p c)
    {k m : ℕ} (g : ∀ i : Fin r, (p:ℤ)^k ∣ u (m+i.val)) :
    ∀ n ≥ r, (p:ℤ)^k ∣ u n := by
  have f (i : ℕ) : (p:ℤ)^k ∣ u (m+i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases a : i < r
      · exact g ⟨i,a⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt a)
      rw [← add_assoc,h (m+j)]
      apply dvd_sum
      intro y _
      rw [add_assoc]
      exact dvd_mul_of_dvd_right (ih _ (by omega)) _
  have down (d : ℕ) (n : ℕ) (hn : r ≤ n) (b : m ≤ n+d) : (p:ℤ)^k ∣ u n := by
    induction d generalizing n with
    | zero =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
      exact f j
    | succ d ih =>
      exact back h hp l hn (fun i hi => ih i (by omega) (by omega))
  exact fun n hn => down m n hn (by omega)

private theorem collision (p : ℕ) (hp : p.Prime) (r : ℕ) (v : Seq) :
    ∃ a s : ℕ, 0 < s ∧ s ≤ (p^2)^r ∧
      ∀ i : Fin r, (p:ℤ)^2 ∣ v (a+i.val+s)-v (a+i.val) := by
  have t : 0 < (p:ℤ)^2 := by have := hp.pos; positivity
  let val (n : ℕ) : Fin (p^2) := ⟨(v n % (p:ℤ)^2).toNat,by
    have := Int.emod_lt_of_pos (v n) t
    have e : (↑(p^2:ℕ):ℤ) = (p:ℤ)^2 := by push_cast; rfl
    omega⟩
  let row (j : Fin ((p^2)^r+1)) (i : Fin r) := val (j.val+i.val)
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt row (by simp)
  have pair (a b : Fin ((p^2)^r+1)) (h : a < b) (e : row a = row b) :
      ∃ x s : ℕ, 0 < s ∧ s ≤ (p^2)^r ∧
        ∀ i : Fin r, (p:ℤ)^2 ∣ v (x+i.val+s)-v (x+i.val) := by
    refine ⟨a.val,b.val-a.val,by omega,by omega,fun i => ?_⟩
    rw [show a.val+i.val+(b.val-a.val)=b.val+i.val by omega]
    have y := congrArg Fin.val (congrFun e i)
    simp only [row,val] at y
    have q : v (a.val+i.val) % (p:ℤ)^2 = v (b.val+i.val) % (p:ℤ)^2 := by
      have := Int.emod_nonneg (v (a.val+i.val)) t.ne'
      have := Int.emod_nonneg (v (b.val+i.val)) t.ne'
      omega
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,q,sub_self,Int.zero_emod]
  rcases ne.lt_or_gt with h|h
  · exact pair a b h eq
  · exact pair b a h eq.symm

theorem lift (h : Equation c u) (hp : p.Prime) (l : Large p c)
    (k : ℕ) (g : ∀ n ≥ r, (p:ℤ)^k ∣ u n) :
    ∀ n ≥ r, (p:ℤ)^(k+2) ∣ u (n+stepSize p r)-u n := by
  let v (i : ℕ) := u (r+i)/(p:ℤ)^k
  obtain ⟨a,s,b,d,f⟩ := collision p hp r v
  have w (i) : u (r+i) = (p:ℤ)^k*v i := (Int.mul_ediv_cancel' (g (r+i) (by omega))).symm
  have m : ∀ i : Fin r, (p:ℤ)^(k+2) ∣ u (r+a+i.val+s)-u (r+a+i.val) := by
    intro i
    rw [add_assoc r a,add_assoc r (a+i.val),w,w,← mul_sub,pow_add]
    exact mul_dvd_mul_left _ (f i)
  have z := spread (diffEq h s) hp l (m := r+a) m
  have multi (j n : ℕ) (t : r ≤ n) : (p:ℤ)^(k+2) ∣ u (n+s*j)-u n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,← add_assoc]
      simpa only [sub_add_sub_cancel] using dvd_add (z (n+s*j) (by omega)) ih
  obtain ⟨j,hj⟩ := Nat.dvd_factorial b d
  unfold stepSize
  rw [hj]
  exact multi j

theorem powers (h : Equation c u) (hp : p.Prime) (l : Large p c) (k : ℕ) :
    Equation c (delta (stepSize p r) u k) ∧
    ∀ n ≥ r, (p:ℤ)^(2*k) ∣ delta (stepSize p r) u k n := by
  induction k with
  | zero => exact ⟨h,by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    exact ⟨diffEq ih.1 _,lift ih.1 hp l _ ih.2⟩

theorem repeated (h : Equation c u) (hp : p.Prime) (l : Large p c)
    (a : ℕ) (t : r ≤ a) (y : ℤ)
    (e : {n : ℕ | u (a+stepSize p r*n) = y}.Infinite) : u a = y :=
  Interpolation.repeated hp u a _ (fun i => (powers h hp l i).2 _ t) y e

/-- Uniform arithmetic progressions for each fiber. On a given
progression either the value never changes or its fiber is finite.
This is the Skolem–Mahler–Lech property for integral recurrences. -/
theorem progression (h : Equation c u) (hp : p.Prime) (l : Large p c)
    (a : ℕ) (t : r ≤ a) (y : ℤ) :
    {n : ℕ | u (a+stepSize p r*n) = y}.Finite ∨
    ∀ n, u (a+stepSize p r*n) = y := by
  by_cases e : {n : ℕ | u (a+stepSize p r*n) = y}.Finite
  · exact Or.inl e
  right
  intro n
  apply repeated h hp l _ (by omega)
  intro f
  apply e
  apply ((Set.finite_Iio n).union (f.image (fun i => n+i))).subset
  intro i hi
  rcases lt_or_ge i n with w|w
  · exact Or.inl w
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le w
    refine Or.inr ⟨j,?_,rfl⟩
    change u (a+stepSize p r*n+stepSize p r*j) = y
    rw [add_assoc,← Nat.mul_add]
    exact hi

def bound (p r : ℕ) (u : Seq) : ℕ :=
  (range (stepSize p r)).sup (fun i => (u (r+i)).toNat)

theorem finite_fiber (h : Equation c u) (hp : p.Prime) (l : Large p c)
    (y : ℕ) (b : bound p r u < y) : {n : ℕ | u n = (y:ℤ)}.Finite := by
  let s := stepSize p r
  let f (i : ℕ) := {n : ℕ | u (r+i+s*n) = (y:ℤ)}
  have g (i : ℕ) (hi : i ∈ Set.Iio s) : (f i).Finite := by
    rcases progression h hp l (r+i) (by omega) y with z|z
    · exact z
    have e : (u (r+i)).toNat ≤ bound p r u := le_sup
      (s := range s) (f := fun i => (u (r+i)).toNat) (mem_range.mpr hi)
    have := z 0
    rw [mul_zero,add_zero] at this
    omega
  apply ((Set.finite_Iio r).union ((Set.finite_Iio s).biUnion
    (fun i hi => (g i hi).image (fun n => r+i+s*n)))).subset
  intro n hn
  rcases lt_or_ge n r with a|a
  · exact Or.inl a
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  have t : 0 < s := Nat.factorial_pos _
  have e : r+k%s+s*(k/s) = r+k := by rw [add_assoc,Nat.mod_add_div]
  right
  apply Set.mem_iUnion₂.mpr
  refine ⟨k%s,Nat.mod_lt _ t,k/s,?_,e⟩
  change u (r+k%s+s*(k/s)) = (y:ℤ)
  rw [e]
  exact hn

/-- Multiply the characteristic polynomial by X-1, so that the
equation also annihilates the constant term of the affine change. -/
def affine (c : Fin r → ℤ) (i : Fin (r+1)) :=
  (Fin.cons 0 c : Fin (r+1) → ℤ) i + (Fin.snoc (fun j => -c j) 1 : Fin (r+1) → ℤ) i

theorem affine_equation (h : Equation c u) (b : ℤ) :
    Equation (affine c) (fun n => b-u n) := by
  intro n
  simp only [affine,add_mul,sum_add_distrib]
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i =>
    (Fin.snoc (fun j => -c j) 1 : Fin (r+1) → ℤ) i * (b-u (n+i.val)))]
  simp only [Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add,Fin.snoc_castSucc,
    Fin.snoc_last,Fin.val_last,one_mul,Fin.val_succ,Fin.val_castSucc]
  rw [← add_assoc,← add_assoc,← sum_add_distrib]
  have z := diffEq h 1 n
  dsimp only at z
  rw [show u (n+r+1) = _ from sub_eq_iff_eq_add.mp z]
  have g : (∑ i, (c i*(b-u (n+(i.val+1))) + -c i*(b-u (n+i.val)))) =
      -(∑ i, c i*(u (n+i.val+1)-u (n+i.val))) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_assoc n i.val]
    ring
  rw [g]
  ring

theorem finite_iff (h : Equation c u) (hp : p.Prime) (l : Large p c) :
    (Range u).Finite ↔ ∃ k, ∀ n ≥ k, 0 ≤ (bound p r u:ℤ)-u n := by
  constructor
  · intro f
    have g := (f.inter_of_left {y | bound p r u < y}).biUnion
      (t := fun y => {n : ℕ | u n = (y:ℤ)}) (fun y hy => finite_fiber h hp l y hy.2)
    obtain ⟨m,e⟩ := g.bddAbove
    refine ⟨m+1,fun i hi => ?_⟩
    by_contra! a
    have z := e (a := i) (Set.mem_iUnion₂.mpr
      ⟨(u i).toNat,⟨⟨i,Int.toNat_of_nonneg (by omega)⟩,show bound p r u < (u i).toNat by omega⟩,
        show u i = ((u i).toNat:ℤ) by omega⟩)
    omega
  · rintro ⟨k,f⟩
    exact finite_of_bound (B := bound p r u) ⟨k,fun i hi => sub_nonneg.mp (f i hi)⟩

end Extensions.Ultimate
