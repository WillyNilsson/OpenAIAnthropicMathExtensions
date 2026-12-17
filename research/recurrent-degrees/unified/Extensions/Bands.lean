import Extensions.WindowBound

/-! Arithmetic separation via overlapping magnitude intervals.
A static total cannot jump across a moving interval if it is excluded
at every intermediate centre. -/
namespace Extensions.Bands
open Windows FixedQuery Eliminate WindowBound
open scoped Classical

variable {F : System} {X I A C : Type} {S : Scene X} {u : ℕ → ℕ}

abbrev Row (J : Type) := List (ℤ × J)
def total {J : Type} (u : ℕ → ℕ) (f : J → ℕ) (l : Row J) : ℤ :=
  (l.map (fun p => p.1 * (u (f p.2) : ℤ))).sum

def weight {J : Type} (l : Row J) : ℕ := (l.map (fun p => p.1.natAbs)).sum

def Times {J : Type} (a : ℤ) (l : Row J) := l.map fun i => (a*i.1,i.2)

private theorem total_add {J : Type} (u : ℕ → ℕ) (f : J → ℕ) (l r : Row J) :
    total u f (l++r) = total u f l + total u f r := by simp [total]

private theorem total_mul {J : Type} (u : ℕ → ℕ) (f : J → ℕ) (l : Row J) (a : ℤ) :
    total u f (Times a l) = a*total u f l := by
  induction l with
  | nil => simp [total,Times]
  | cons p l ih =>
    simp [Times,total] at ih ⊢
    rw [ih,mul_add,mul_assoc]

def Remote (u : ℕ → ℕ) (F : System) (r : F.R) (K t : ℕ) (b : ℤ) :=
  ∃ (l : Row ℕ) (z : ℤ), weight l ≤ K ∧ (∀ p ∈ l, ¬F.near r t p.2) ∧
    z.natAbs ≤ t ∧ b = z + total u id l

structure Band where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  overlap : ∀ t, lo (t+1) ≤ hi t ∧ lo t ≤ hi (t+1)

/-- For each moving sum a finite palette of bands suffices. The colour
includes the sign, with a special colour for zero. -/
structure Separation (u : ℕ → ℕ) (F : System) (S : Scene X) (K : ℕ) (a : X → ℤ) where
  paint : Paint F S
  band : paint.Hue → Band
  r : F.R
  start : ℕ
  sign : ∀ x y, S.live x → S.live y → start ≤ S.center x → start ≤ S.center y →
    paint.color x = paint.color y → Anchors.Agree (a x) (a y)
  fit : ∀ x, S.live x → start ≤ S.center x → a x ≠ 0 →
    (band (paint.color x)).lo (S.center x) ≤ (a x).natAbs ∧
    (a x).natAbs ≤ (band (paint.color x)).hi (S.center x)
  exclude : ∀ x, S.live x → start ≤ S.center x → a x ≠ 0 → ∀ t ≥ start,
    ∀ b, Remote u F r K t b →
    b.natAbs < (band (paint.color x)).lo t ∨ (band (paint.color x)).hi t < b.natAbs

private theorem same_side (w : Band) (x y b : ℕ)
    (e : ∀ t, min x y ≤ t → t ≤ max x y → b < w.lo t ∨ w.hi t < b) :
    (b < w.lo x ∧ b < w.lo y) ∨ (w.hi x < b ∧ w.hi y < b) := by
  have move (t : ℕ) (l : min x y ≤ t) (h : t ≤ max x y) :
      (b < w.lo (min x y) ∧ b < w.lo t) ∨
      (w.hi (min x y) < b ∧ w.hi t < b) := by
    induction t, l using Nat.le_induction with
    | base => have := e _ le_rfl h; tauto
    | succ t l ih =>
      have := w.overlap t
      rcases ih (by omega) with a|a <;> rcases e (t+1) (by omega) h with f|f <;> omega
  have := move (max x y) (by omega) le_rfl
  rcases le_total x y with h|h
  · simpa only [min_eq_left h,max_eq_right h] using this
  · rw [min_eq_right h,max_eq_left h] at this
    tauto

theorem separate {K : ℕ} {a : X → ℤ} (w : Separation u F S K a)
    {x y : X} {b : ℤ} (hx : S.live x) (hy : S.live y)
    (h : ∀ t, min (S.center x) (S.center y) ≤ t → t ≤ max (S.center x) (S.center y) →
      w.start ≤ t ∧ Remote u F w.r K t b)
    (eq : w.paint.color x = w.paint.color y) :
    (0 ≤ b + a x ↔ 0 ≤ b + a y) := by
  have xh := (h _ (min_le_left _ _) (le_max_left _ _)).1
  have yh := (h _ (min_le_right _ _) (le_max_right _ _)).1
  obtain ⟨sg,z⟩ := w.sign x y hx hy xh yh eq
  by_cases n : a x = 0
  · rw [n,z.mp n]
  have k := w.fit x hx xh n
  have l := w.fit y hy yh (mt z.mpr n)
  rw [← eq] at l
  have g := same_side (w.band (w.paint.color x)) (S.center x) (S.center y) b.natAbs
    (fun t m p => w.exclude x hx xh n t (h _ m p).1 b (h _ m p).2)
  rcases g with g|g <;> omega

/-- Arithmetic input only. Terms, quantifiers and all numerical variables
have been removed. The sum has constant coefficients and mobile indices. -/
def HasBands (u : ℕ → ℕ) (F : System) :=
  ∀ {X : Type} (S : Scene X), Admissible F S → ∀ (K : ℕ) (l : Row (X → ℕ)),
    (∀ p ∈ l, Mobile F S p.2) →
    Nonempty (Separation u F S K (fun x => total u (fun f => f x) l))

theorem split_sum (t : Term Unit A I) (s : I → Label X C)
    (ctx : C → Params A) (hs : ∀ i, Legal F S (s i)) (u : ℕ → ℕ) :
    ∃ (m : Row (X → ℕ)) (l : Row (C → ℕ)) (z : C → ℤ) (k : ℕ),
      (∀ p ∈ m, Mobile F S p.2) ∧ (∀ p ∈ l, ∃ i, s i = .inr p.2) ∧
      (∀ c, (z c).natAbs ≤ k*((ctx c).size+1)) ∧ ∀ x c,
      t.eval (seq u) (ctx c).value (fun i => Windows.read (s i) x c) =
        z c + total u (fun f => f c) l + total u (fun f => f x) m := by
  induction t with
  | lit a =>
    exact ⟨[],[],fun _ => a,a.natAbs,by simp,by simp,fun _ => Nat.le_mul_of_pos_right _ (by omega),
      by simp [total,Term.eval]⟩
  | var i =>
    exact ⟨[],[],fun c => (ctx c).value i,1,by simp,by simp,
      fun c => by simp; exact ((ctx c).le i).trans (Nat.le_succ _),by simp [total,Term.eval]⟩
  | seq _ i =>
    have h := hs i
    cases e : s i with
    | inr f =>
      exact ⟨[],[(1,f)],fun _ => 0,0,by simp,by simp; exact ⟨i,e⟩,by simp,
        by simp [total,Term.eval,seq,Windows.read,e]⟩
    | inl f =>
      rw [e] at h
      exact ⟨[(1,f)],[],fun _ => 0,0,by simp; exact h,by simp,by simp,
        by simp [total,Term.eval,seq,Windows.read,e]⟩
  | add _ _ h g =>
    obtain ⟨m,l,z,k,u₁,u₂,u₃,u₄⟩ := h
    obtain ⟨n,r,y,a,v₁,v₂,v₃,v₄⟩ := g
    refine ⟨m++n,l++r,fun c => z c + y c,k+a,?_,?_,?_,?_⟩
    · exact fun p e => (List.mem_append.mp e).elim (u₁ p) (v₁ p)
    · exact fun p e => (List.mem_append.mp e).elim (u₂ p) (v₂ p)
    · intro c; rw [Nat.add_mul]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (u₃ c) (v₃ c))
    · intro x c; rw [Term.eval,u₄,v₄,total_add,total_add]; ring
  | scale a _ h =>
    obtain ⟨m,l,z,k,u₁,u₂,u₃,u₄⟩ := h
    refine ⟨Times a m,Times a l,fun c => a*z c,a.natAbs*k,?_,?_,?_,?_⟩
    · intro p e; obtain ⟨v,f,rfl⟩ := List.mem_map.mp e; exact u₁ v f
    · intro p e; obtain ⟨v,f,rfl⟩ := List.mem_map.mp e; exact u₂ v f
    · intro c; rw [Int.natAbs_mul,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (u₃ c)
    · intro x c; rw [Term.eval,u₄,total_mul,total_mul]; ring

theorem signs (h : HasBands u F) (t : Term Unit A I) :
    Respect F (Params.size (A := A)) (fun d v => 0 ≤ t.eval (seq u) d.value v) := by
  intro X C S a s hs ctx
  obtain ⟨m,l,z,k,v,w,e,g⟩ := split_sum t s ctx hs u
  obtain ⟨p⟩ := h S a (weight l) m v
  refine ⟨p.r,k+p.start,p.paint,fun x y c hx hy ap eq => ?_⟩
  dsimp only
  rw [g,g]
  apply separate p hx hy _ eq
  intro n left right
  obtain ⟨big,o⟩ := ap n left right
  change (k+p.start)*((ctx c).size+1) ≤ n at big
  rw [Nat.add_mul] at big
  have ge : p.start ≤ p.start*((ctx c).size+1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega,l.map (fun i => (i.1,i.2 c)),z c,?_,?_,(e c).trans (by omega),?_⟩
  · simp [weight,Function.comp_def]
  · intro j f
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp f
    obtain ⟨r,er⟩ := w i hi
    have := o r
    rw [er] at this
    exact this
  · simp [total,Function.comp_def]

end Extensions.Bands
