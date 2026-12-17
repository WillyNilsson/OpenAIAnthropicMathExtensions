import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A decoder for fifteen tagged recurrence rows. The only analytic
input to the square test is the existence of three simultaneous hits.
The predicate is specified extensionally, without a formula coding. -/
namespace Extensions.ThinDecoder

abbrev GroupId := Fin 3
abbrev Slot := Fin 5
abbrev Data := GroupId → ℕ → ℤ

structure Bounds (H : ℕ) (v : Data) : Prop where
  large : 16 ≤ H
  even : 2 ∣ H
  odd : ∀ j n, ¬ (2:ℤ) ∣ v j n
  upper : ∀ j, ∃ d : ℕ, 2*d ≤ H ∧ ∀ n : ℕ, v j n ≤ (d:ℤ)^n

def Hits (v : Data) : Prop :=
  ∀ x : ℕ, ∃ n : ℕ, 0 < v 0 n ∧ 0 < v 1 (n+x) ∧ 0 < v 2 (n+2*x)

def off (q : Slot) (n : ℕ) :=
  if q.val = 0 then 0 else
  if q.val = 1 then n else
  if q.val = 2 then 2*n else
  if q.val = 3 then n^2 else 2*n^2

def tag (j : GroupId) (q : Slot) := 5*j.val + q.val

def pool (H : ℕ) (v : Data) (x : ℕ) :=
  ∃ (j : GroupId) (q : Slot) (n : ℕ),
    (x:ℤ) = 15*((H:ℤ)^n * v j n + off q n) + tag j q

def slot (U : ℕ → Prop) (j : GroupId) (q : Slot) (a : ℕ) := U (15*a + tag j q)
def mark (H : ℕ) (v : Data) (j : GroupId) (n : ℕ) := H^n * (v j n).toNat

variable {H : ℕ} {v : Data}

theorem gap (h : 16 ≤ H) (n : ℕ) : 8*n^2 < H^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ h)
    have m : 8*n^2+1 ≤ H^n := ih
    change 8*(n+1)^2 < H^n*16
    nlinarith [Nat.le_mul_self n]

theorem off_bound (q : Slot) (n : ℕ) : off q n ≤ 2*n^2 := by
  unfold off
  split_ifs <;> nlinarith [Nat.le_mul_self n]

theorem decode (b : Bounds H v) (j : GroupId) (q : Slot) (a : ℕ) :
    slot (pool H v) j q a ↔ ∃ n, 0 < v j n ∧ a = mark H v j n + off q n := by
  constructor
  · rintro ⟨i,r,n,e⟩
    push_cast at e
    unfold tag at e
    push_cast at e
    have ij : i = j := Fin.ext (by omega)
    have rq : r = q := Fin.ext (by omega)
    subst i r
    have d : 0 < v j n := by
      by_contra f
      have odd := b.odd j n
      have neg : v j n ≤ -1 := by omega
      have p := mul_le_mul_of_nonneg_left neg (by positivity : 0 ≤ (H:ℤ)^n)
      have k : (off q n:ℤ) < (H:ℤ)^n := by
        exact_mod_cast (show off q n < H^n by have := off_bound q n; have := gap b.large n; omega)
      omega
    refine ⟨n,d,?_⟩
    unfold mark
    have y : (a:ℤ) = (H:ℤ)^n * ((v j n).toNat:ℤ) + (off q n:ℤ) := by
      rw [Int.toNat_of_nonneg d.le]; omega
    exact_mod_cast y
  · rintro ⟨n,d,rfl⟩
    refine ⟨j,q,n,?_⟩
    unfold mark
    push_cast
    rw [Int.toNat_of_nonneg d.le]

theorem mark_injective (b : Bounds H v) (j : GroupId) {r t : ℕ}
    (ar : 0 < v j r) (at' : 0 < v j t)
    (e : mark H v j r = mark H v j t) : r = t := by
  have g (i k : ℕ) (a : 0 < v j i)
      (f : mark H v j i = mark H v j k) : k ≤ i := by
    by_contra! h
    have p : 0 < H := by have := b.large; omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
    unfold mark at f
    rw [pow_add,pow_succ,mul_assoc,mul_assoc] at f
    have y := Nat.eq_of_mul_eq_mul_left (pow_pos p i) f
    have d : 2 ∣ (v j i).toNat := by rw [y]; exact dvd_mul_of_dvd_left b.even _
    apply b.odd j i
    rw [← Int.toNat_of_nonneg a.le]
    exact_mod_cast d
  exact le_antisymm (g t r at' e.symm) (g r t ar e)

theorem spread (b : Bounds H v) (j : GroupId) (q : Slot) (n : ℕ) (h : 0 < v j n) :
    H^n ≤ mark H v j n + off q n ∧ mark H v j n + off q n ≤ H^(2*n) := by
  obtain ⟨d,p,u⟩ := b.upper j
  have t : 1 ≤ (v j n).toNat := by omega
  have z : (v j n).toNat ≤ d^n := by
    have y : v j n ≤ (↑(d^n:ℕ):ℤ) := by exact_mod_cast u n
    omega
  have l : H^n ≤ mark H v j n := Nat.le_mul_of_pos_right _ t
  refine ⟨by omega,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|a
  · have := off_bound q 0
    simp only [mark,mul_zero,pow_zero] at *
    omega
  have y : 2*(v j n).toNat ≤ H^n := by
    calc
      _ ≤ 2^n*d^n := Nat.mul_le_mul (Nat.le_self_pow (by omega) _) z
      _ = (2*d)^n := (Nat.mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left p _
  have f : 2 * mark H v j n ≤ H^(2*n) := by
    rw [two_mul n,pow_add,mark,mul_left_comm]
    exact Nat.mul_le_mul_left _ y
  have := off_bound q n
  have := gap b.large n
  omega

theorem compare_indices (large : 16 ≤ H) (r s : ℕ) (h : H^r ≤ 2*H^(2*s)) :
    r ≤ 2*s := by
  by_contra! p
  have t := Nat.pow_le_pow_right (show 0 < H by omega) (show 2*s+1 ≤ r by omega)
  rw [pow_succ] at t
  have g : 0 < H^(2*s) := pow_pos (by omega) _
  nlinarith

/-- Two slots in arithmetic progression with a common anchor
must be drawn from that very index. -/
theorem synchrony (b : Bounds H v) (j : GroupId) (q w : Slot)
    (f : ℕ → ℕ) (inj : Function.Injective f)
    (one : ∀ i, off q i = f i) (two : ∀ i, off w i = 2*f i)
    {r s t : ℕ} (a : 0 < v j r) (y : 0 < v j s) (z : 0 < v j t)
    (lo : mark H v j r ≤ mark H v j s + off q s)
    (mid : mark H v j s + off q s ≤ mark H v j t + off w t)
    (hi : mark H v j t + off w t ≤ 2*mark H v j r)
    (eq : mark H v j r + (mark H v j t + off w t) = 2*(mark H v j s + off q s)) :
    r = s ∧ s = t := by
  let h := min r (min s t)
  have hr : h ≤ r := by unfold h; omega
  have hs : h ≤ s := by unfold h; omega
  have ht : h ≤ t := by unfold h; omega
  obtain ⟨_,ar⟩ := spread b j 0 r a
  obtain ⟨ls,as'⟩ := spread b j q s y
  obtain ⟨lt,at'⟩ := spread b j w t z
  have small : mark H v j r ≤ H^(2*h) := by
    rcases (show h=r ∨ h=s ∨ h=t by unfold h; omega) with e|e|e <;> rw [e] <;> omega
  have ps := compare_indices b.large s h (by omega)
  have pt := compare_indices b.large t h (by omega)
  have ff (i : ℕ) (p : i ≤ 2*h) : 2*f i < H^h := by
    rw [← two]
    apply lt_of_le_of_lt (off_bound w i)
    nlinarith [gap b.large h,Nat.pow_le_pow_left p 2]
  have dvd (i : ℕ) (p : h ≤ i) : H^h ∣ mark H v j i :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ p) _
  rw [one,two] at eq
  have e : 2*f t = 2*f s := by
    have rr := Nat.mod_eq_zero_of_dvd (dvd r hr)
    have ss := Nat.mod_eq_zero_of_dvd (dvd s hs)
    have tt := Nat.mod_eq_zero_of_dvd (dvd t ht)
    rw [mul_add 2 (mark H v j s)] at eq
    have g := congrArg (fun x => x % (H^h)) eq
    have hss := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd s hs) 2)
    rw [Nat.add_mod,rr,Nat.add_mod (mark H v j t),tt,zero_add,zero_add,Nat.mod_mod,
      Nat.mod_mod,Nat.add_mod (2*mark H v j s),hss,zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (ff s ps),Nat.mod_eq_of_lt (ff t pt)] at g
    exact g
  obtain rfl : s = t := inj (by omega)
  exact ⟨mark_injective b j a y (by omega),rfl⟩

def readOffset (U : ℕ → Prop) (j : GroupId) (q w : Slot) (a x : ℕ) :=
  x+x ≤ a ∧ slot U j q (a+x) ∧ slot U j w (a+(x+x))

theorem offset_iff (b : Bounds H v) (j : GroupId) (q w : Slot)
    (f : ℕ → ℕ) (inj : Function.Injective f)
    (one : ∀ i, off q i = f i) (two : ∀ i, off w i = 2*f i)
    (r : ℕ) (a : 0 < v j r) (x : ℕ) :
    readOffset (pool H v) j q w (mark H v j r) x ↔ x = f r := by
  rw [readOffset,decode b,decode b]
  constructor
  · rintro ⟨l,⟨s,y,g⟩,⟨t,z,d⟩⟩
    obtain ⟨rfl,rfl⟩ := synchrony b j q w f inj one two a y z
      (by omega) (by omega) (by omega) (by omega)
    rw [one] at g
    omega
  · rintro rfl
    refine ⟨?_,⟨r,a,by rw [one]⟩,r,a,by rw [two,two_mul]⟩
    have := off_bound w r
    rw [two] at this
    have m : H^r ≤ mark H v j r := Nat.le_mul_of_pos_right _ (by omega)
    have := gap b.large r
    omega

def partialSquare (U : ℕ → Prop) (j : GroupId) (t y : ℕ) :=
  ∃ a : ℕ, slot U j 0 a ∧ readOffset U j 1 2 a t ∧ readOffset U j 3 4 a y

theorem partial_iff (b : Bounds H v) (j : GroupId) (t y : ℕ) :
    partialSquare (pool H v) j t y ↔ 0 < v j t ∧ y = t^2 := by
  have inj : Function.Injective (fun i : ℕ => i^2) := by
    intro m n e
    change m^2 = n^2 at e
    nlinarith
  have g (i) (p : 0 < v j i) := offset_iff b j 1 2 id Function.injective_id
    (fun _ => rfl) (fun _ => rfl) i p t
  have h (i) (p : 0 < v j i) := offset_iff b j 3 4 (fun n => n^2) inj
    (fun _ => rfl) (fun _ => rfl) i p y
  constructor
  · rintro ⟨a,u,c,d⟩
    obtain ⟨i,p,e⟩ := (decode b j 0 a).mp u
    change a = mark H v j i + 0 at e
    rw [add_zero] at e
    subst a
    have r : t = i := (g i p).mp c
    exact r.symm ▸ (show 0 < v j i ∧ y = i^2 from ⟨p,(h i p).mp d⟩)
  · rintro ⟨p,l⟩
    exact ⟨mark H v j t,(decode b j 0 _).mpr ⟨t,p,rfl⟩,(g t p).mpr rfl,(h t p).mpr l⟩

def square (U : ℕ → Prop) (x y : ℕ) :=
  ∃ n y₀ y₁ y₂ : ℕ, partialSquare U 0 n y₀ ∧ partialSquare U 1 (n+x) y₁ ∧
    partialSquare U 2 (n+(x+x)) y₂ ∧ y₀+y₂=y₁+y₁+(y+y)

theorem square_iff (b : Bounds H v) (e : Hits v) (x y : ℕ) :
    square (pool H v) x y ↔ y = x^2 := by
  simp only [square,partial_iff b,← two_mul]
  constructor
  · rintro ⟨n,u,w,z,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,g⟩
    nlinarith
  · rintro rfl
    obtain ⟨n,a,c,d⟩ := e x
    exact ⟨n,_,_,_,⟨a,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩,by ring⟩

def product (U : ℕ → Prop) (x y z : ℕ) :=
  ∃ r s t : ℕ, square U x r ∧ square U y s ∧ square U (x+y) t ∧ t=r+s+(z+z)

theorem product_iff (b : Bounds H v) (e : Hits v) (x y z : ℕ) :
    product (pool H v) x y z ↔ z = x*y := by
  simp only [product,square_iff b e]
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,t⟩
    nlinarith
  · rintro rfl
    exact ⟨_,_,_,rfl,rfl,rfl,by ring⟩

/-! Concrete powers of 3+4i, 5+12i and 15+8i. -/
def d (j : GroupId) : ℕ := if j.val = 0 then 5 else if j.val = 1 then 13 else 17
def re (j : GroupId) : ℤ := if j.val = 0 then 3 else if j.val = 1 then 5 else 15
def im (j : GroupId) : ℤ := if j.val = 0 then 4 else if j.val = 1 then 12 else 8

def gaussian (j : GroupId) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let z := gaussian j n
    (re j*z.1 - im j*z.2,im j*z.1 + re j*z.2)

theorem norm_sq (j : GroupId) (n : ℕ) :
    (gaussian j n).1^2 + (gaussian j n).2^2 = ((d j:ℤ)^n)^2 := by
  have step : (re j)^2 + (im j)^2 = (d j:ℤ)^2 := by
    unfold re im d
    split_ifs <;> norm_num
  induction n with
  | zero => simp [gaussian]
  | succ n ih =>
    rw [gaussian,pow_succ (d j:ℤ) n,mul_pow,←step,←ih]
    dsimp
    ring

def base (m : ℕ) := 2^(5*m+4)
def values (m : ℕ) : Data := fun j n =>
  (d j:ℤ)^(m*n) - 2*n*((d j:ℤ)^n - (gaussian j n).1)^m

theorem concrete_bounds (m : ℕ) : Bounds (base m) (values m) := by
  have form : base m = 32^m * 16 := by rw [base,pow_add,pow_mul]; norm_num
  have pos : 0 < 32^m := by positivity
  refine ⟨by omega,by omega,?_,?_⟩
  · intro j n
    have d_odd : ∀ k : ℕ, ∃ t : ℤ, (d j:ℤ)^k = 2*t+1 := by
      have g : ∃ t : ℤ, (d j:ℤ) = 2*t+1 := by
        unfold d
        split_ifs
        · exact ⟨2,by norm_num⟩
        · exact ⟨6,by norm_num⟩
        · exact ⟨8,by norm_num⟩
      obtain ⟨q,h⟩ := g
      intro k
      induction k with
      | zero => exact ⟨0,by norm_num⟩
      | succ k ih =>
        obtain ⟨t,e⟩ := ih
        exact ⟨t*(2*q+1)+q,by rw [pow_succ,e,h]; ring⟩
    obtain ⟨k,e⟩ := d_odd (m*n)
    unfold values
    rw [e,mul_assoc]
    omega
  · intro j
    have h : d j ≤ 32 := by unfold d; split_ifs <;> omega
    refine ⟨d j^m,by have := Nat.pow_le_pow_left h m; omega,?_⟩
    intro n
    have z : 0 ≤ (d j:ℤ)^n - (gaussian j n).1 := by
      nlinarith [norm_sq j n, sq_nonneg (gaussian j n).2,
        show 0 ≤ (d j:ℤ)^n by positivity]
    unfold values
    rw [Nat.cast_pow,pow_mul]
    exact sub_le_self _ (by positivity)

theorem concrete_square (m : ℕ) (e : Hits (values m)) (x y : ℕ) :
    square (pool (base m) (values m)) x y ↔ y = x^2 :=
  square_iff (concrete_bounds m) e x y

theorem concrete_product (m : ℕ) (e : Hits (values m)) (x y z : ℕ) :
    product (pool (base m) (values m)) x y z ↔ z = x*y :=
  product_iff (concrete_bounds m) e x y z

end Extensions.ThinDecoder
