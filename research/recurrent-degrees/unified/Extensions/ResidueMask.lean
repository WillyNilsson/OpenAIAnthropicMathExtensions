import Extensions.Parity

/-! A residue obstruction already on roots 1 and -1. All parameters
have the same leading terms, even after splitting into progressions.
Changing one constant switches the degree of the pooled predicate. -/
namespace Extensions.ResidueMask
open NormalForm Recurrences Content Substitution Pooling FixedQuery Formula Clock Terms Clipping

def row (t n : ℕ) : ℤ :=
  if n%2 = 0 then (n:ℤ)+2 else 2*((n/2:ℕ):ℤ)^2+2+t

theorem even (t i : ℕ) : row t (2*i) = (2:ℤ)*i+2 := by simp [row]

theorem odd (t i : ℕ) : row t (2*i+1) = 2*(i:ℤ)^2+2+t := by
  simp [row,show (2*i+1)/2=i by omega]

theorem positive (t n : ℕ) : 0 < row t n := by
  unfold row; split <;> positivity

theorem expansion (t n : ℕ) :
    4*row t n = (n:ℤ)^2+9+2*t+(-1:ℤ)^n*(-(n:ℤ)^2+4*n-1-2*t) := by
  obtain ⟨i,rfl|rfl⟩ : ∃ i, n=2*i ∨ n=2*i+1 := ⟨n/2,by omega⟩
  · rw [even]; simp [pow_mul]; ring
  · rw [odd]; simp [pow_add,pow_mul]; ring

theorem split (t : ℕ) :
    applyRoots [1,-1,1,-1,1,-1] (row t) = 0 := by
  have g (v : Seq) : diff (-1) (diff 1 v) = fun n => v (n+2)-v n := by
    funext; unfold diff; ring
  funext n
  simp only [applyRoots,g,Pi.zero_apply]
  obtain ⟨i,rfl|rfl⟩ : ∃ i, n=2*i ∨ n=2*i+1 := ⟨n/2,by omega⟩
  · simp [row]
  · simp [row,Nat.add_mod,show (2*i+1+2+2+2)/2=i+3 by omega,
      show (2*i+1+2+2)/2=i+2 by omega,show (2*i+1+2)/2=i+1 by omega,
      show (2*i+1)/2=i by omega]; ring

/-- An integral functional that vanishes on the first five shifts
and takes the value 16 on the sixth. -/
private def probe (t : ℕ) (u : Seq) (n : ℕ) : ℤ :=
  (6-(t:ℤ))*u n + 2*u (n+1) + (2*(t:ℤ)-2)*u (n+2) - 2*u (n+3) - t*u (n+4)

theorem minimal (t : ℕ) : Content.Minimal 6 (row t) := by
  have g (k : ℕ) (e : k ≤ 5) : probe t (row t) k = if k=5 then 16 else 0 := by
    interval_cases k <;> norm_num [probe,row] <;> ring
  intro j hj a ha f
  let n := 5-j
  have move (k : ℕ) :
      probe t (fun i => row t (i+k)) n = probe t (row t) (n+k) := by
    simp only [probe,Nat.add_right_comm n _ k]
  have z {w : Seq} (h : Span (row t) (· < j) w) : probe t w n = 0 := by
    induction h with
    | nil => simp [probe]
    | @shift k e =>
      rw [move,g _ (by unfold n; omega),ite_eq_right (by unfold n; omega)]
    | sub _ _ ih gh =>
      unfold probe at *
      linear_combination ih - gh
    | scale b _ ih =>
      unfold probe at *
      linear_combination b * ih
  have m := move j
  rw [show n+j=5 by unfold n; omega,g 5 le_rfl,ite_eq_left rfl] at m
  have y := z f
  apply ha
  have h : 16*a = 0 := by
    unfold probe at m y
    linear_combination y - a*m
  omega

def evens (x : ℕ) := 0 < x ∧ x%2 = 0
private theorem periodic : Masked.Periodic evens :=
  ⟨1,2,by decide,fun x a y b e => by unfold evens; omega⟩

theorem image (t x : ℕ) :
    (∃ i, (x:ℤ) = row t i) ↔ evens x ∨ ∃ y : ℕ, (∃ i, y = i*i) ∧ x=y*2+(2+t) := by
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨n,rfl|rfl⟩ : ∃ n, i=2*n ∨ i=2*n+1 := ⟨i/2,by omega⟩
    · left; rw [even] at e; unfold evens; omega
    · right
      rw [odd,pow_two,← Nat.cast_mul] at e
      exact ⟨n*n,⟨n,rfl⟩,by omega⟩
  · rintro (a|⟨y,⟨i,rfl⟩,g⟩)
    · unfold evens at a
      exact ⟨2*(x/2-1),by rw [even]; omega⟩
    · exact ⟨2*i+1,by rw [odd,pow_two,← Nat.cast_mul]; omega⟩

theorem hidden (t : ℕ) (h : t%2=0) :
    observed (row t) = single evens := by
  funext j x
  apply propext
  rw [observed,single,single,image]
  unfold evens
  constructor
  · rintro (g|⟨y,_,e⟩) <;> omega
  · exact Or.inl

theorem easy (t : ℕ) (h : t%2=0) : TwoRoots.Easy (observed (row t)) := by
  apply TwoRoots.easy_of (by decide : 2 ≤ 2)
  rw [hidden t h]
  exact single_tr (close (Masked.periodic_form periodic _))

theorem revealed (t : ℕ) (h : t%2=1) :
    Masked.Equivalent (observed (row t)) Arithmetic.arithmetic := by
  constructor
  · apply single_tr
    apply close
    let S := Arithmetic.arithmetic
    have q : Masked.Top S (fun x => ∃ y : ℕ, (∃ i, y = i*i) ∧ x=y*2+(2+t)) := by
      apply Form.ex
      apply ((arg S top).member 3 (Or.inl rfl)).and
      exact (((arg S top).scale 2).add (num S _ (2+t))).eqVar atTop.up
    apply ((Masked.periodic_form periodic S).not.and q.not).not.change
    intro _ x
    rw [image]
    dsimp only
    rw [← not_or,not_not]
  · apply single_tr
    apply close
    let R := observed (row t)
    apply ((((arg R atTop).scale 2).add (num R _ (2+t))).member 3 (Or.inl rfl)).change
    intro _ x
    change (∃ i, (_:ℤ) = row t i) ↔ _
    rw [image]
    unfold evens
    constructor
    · rintro (e|⟨y,f,g⟩)
      · omega
      · rwa [show Tarski.lookup x 0 = y by omega]
    · exact fun f => Or.inr ⟨_,f,rfl⟩

theorem complete (t : ℕ) (h : t%2=1) : Degrees.Complete (observed (row t)) := by
  have m := revealed t h
  have g : Exposes (observed (row t)) := by
    constructor
    · intro X E u v f a
      exact liftForm m.2 (Arithmetic.exposed.graph f a)
    · obtain ⟨i,hi⟩ := Arithmetic.exposed.ternary
      obtain ⟨f,_,hf⟩ := m.2
      exact ⟨f i,fun x => (hf _ _).trans (hi x)⟩
  exact Degrees.complete g m.1
end Extensions.ResidueMask
