import Extensions.TwoRoots
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Local finite descriptions and the least witness principle.

Moves translate a finite number of bands at different rates. A window
relates its centre to finitely many moving pieces. Reflection and
composition may require larger windows. No projection principle for
formulas is part of the window hypotheses. -/
namespace Extensions.Windows
open Filter FixedQuery.Eliminate
open scoped Classical

abbrev Move := ℤ → ℕ

/-- An orbit of tuples, with a distinguished index. A point is used
only when live. The speed at level j is indexed by a shift of j. -/
structure Scene (X : Type) where
  center : X → ℕ
  live : X → Prop
  move : X → ℤ → Move → X

def Chart (X : Type) (a : X → ℕ) (g : X → ℤ → Move → X) (s : ℤ) (l : Filter Move)
    (live : X → Prop) (b : X → ℕ) : Prop :=
  ∃ N, ∀ x, live x → N ≤ a x → ∀ j, ∀ᶠ h in l, b (g x j h) = b x + h (j+s)

def Straight (l : Filter Move) (X Y : Type) (A : Scene X) (c : X → Y) : Prop :=
  ∃ N, ∀ x, A.live x → N ≤ A.center x → ∀ j, ∀ᶠ h in l, c (A.move x j h) = c x

structure Piece (l : Filter Move) where
  inside : ℕ → ℕ → Prop
  speed : ℤ
  finite : ∀ x, Set.Finite {y | inside x y}
  copy : ∃ N, ∀ x ≥ N, ∀ j, ∀ᶠ h in l, ∀ y, inside (x+h j) y ↔
    ∃ z, inside x z ∧ y = z + h (j+speed)

/-- Recurrence for colours of one point, and geometric properties
of the neighbourhoods. Parameters of formulas are absent here. -/
structure System where
  moves : Filter Move
  R : Type
  near : R → ℕ → ℕ → Prop
  unit : R
  refl : ∀ x, near unit x x
  join : ∀ a b, ∃ d, ∀ x y, near a x y ∨ near b x y → near d x y
  flip : ∀ a, ∃ b, ∀ x y, near a x y → near b y x
  chain : ∀ a b, ∃ d, ∀ x y z, near a x y → near b y z → near d x z
  linear : ∀ a, ∃ k, ∀ x y, near a x y → y ≤ k*(x+1)
  split : ∀ a, ∃ (I : Type) (_ : Finite I) (f : I → Piece moves),
    ∀ x y, near a x y ↔ ∃ i, (f i).inside x y
  repeatPoint : ∀ (Y : Type) [Finite Y] (c : ℕ → Y),
    (∃ N, ∀ x ≥ N, ∀ j, ∀ᶠ h in moves, c (x+h j) = c x) →
    ∃ a N, ∀ x ≥ N, ∃ y < x, c x = c y ∧
      ∀ z, y ≤ z → z ≤ x → near a x z

variable {F : System} {X Y I C D : Type} {A : Scene X}

/-- A mobile coordinate has one fixed speed relative to the centre. -/
structure Mobile (F : System) (A : Scene X) (v : X → ℕ) : Prop where
  close : ∃ r, ∀ x, A.live x → F.near r (A.center x) (v x)
  speed : ∃ s, Chart X A.center A.move s F.moves A.live v

structure Admissible (F : System) (A : Scene X) : Prop where
  base : Chart X A.center A.move 0 F.moves A.live A.center
  stable : ∃ N, ∀ x, A.live x → N ≤ A.center x → ∀ j, ∀ᶠ h in F.moves, A.live (A.move x j h)

abbrev Label (X C : Type) := (X → ℕ) ⊕ (C → ℕ)
def read (s : Label X C) (x : X) (c : C) := Sum.elim (fun f => f x) (fun f => f c) s

def Legal (F : System) (A : Scene X) (s : Label X C) : Prop :=
  Sum.elim (Mobile F A) (fun _ => True) s

def Outside (F : System) (r : F.R) (v : Label X C) (z : ℕ) (c : C) : Prop :=
  Sum.elim (fun _ => True) (fun f => ¬F.near r z (f c)) v

/-- Test the whole interval between the two possible centres. -/
def Apart (F : System) (r : F.R) (d : ℕ) (A : Scene X) (x y : X)
    (s : I → Label X C) (b : C → ℕ) (c : C) : Prop :=
  ∀ z, min (A.center x) (A.center y) ≤ z → z ≤ max (A.center x) (A.center y) →
    d*(b c+1) ≤ z ∧ ∀ i, Outside F r (s i) z c

theorem Apart.rev {r : F.R} {d : ℕ} {x y : X} {s : I → Label X C} {b : C → ℕ} {c : C}
    (h : Apart F r d A x y s b c) : Apart F r d A y x s b c := by
  simpa only [Apart,min_comm (A.center x),max_comm (A.center x)] using h

def Assignment (D I : Type) := D → (I → ℕ) → Prop

structure Paint (F : System) (A : Scene X) where
  Hue : Type
  fin : Finite Hue
  color : X → Hue
  stable : Straight F.moves X Hue A color

attribute [instance] Paint.fin

def Paint.pair (p q : Paint F A) : Paint F A where
  Hue := p.Hue × q.Hue
  fin := inferInstance
  color := fun x => (p.color x,q.color x)
  stable := by
    obtain ⟨n,h⟩ := p.stable
    obtain ⟨m,g⟩ := q.stable
    refine ⟨n+m,fun x a b j => ?_⟩
    filter_upwards [h x a (by omega) j,g x a (by omega) j] with t e f
    exact Prod.ext e f

def Paint.panel {J : Type} [Finite J] (p : J → Paint F A) : Paint F A where
  Hue := ∀ j, (p j).Hue
  fin := inferInstance
  color := fun x i => (p i).color x
  stable := by
    choose N h using fun i => (p i).stable
    obtain ⟨n,g⟩ := (Set.finite_range N).bddAbove
    refine ⟨n,fun x a b j => ?_⟩
    simp only [funext_iff,eventually_all]
    exact fun i => h i x a ((g (Set.mem_range_self i)).trans b) j

def Respect (F : System) (B : D → ℕ) (P : Assignment D I) : Prop :=
  ∀ {X C : Type} (A : Scene X) (_ : Admissible F A) (s : I → Label X C)
    (_ : ∀ i, Legal F A (s i)) (ctx : C → D),
    ∃ (r : F.R) (d : ℕ) (p : Paint F A),
    ∀ x y c, A.live x → A.live y → Apart F r d A x y s (B ∘ ctx) c →
    p.color x = p.color y →
    (P (ctx c) (fun i => read (s i) x c) ↔ P (ctx c) (fun i => read (s i) y c))

variable {B : D → ℕ} {P Q : Assignment D I}

theorem Respect.neg (h : Respect F B P) : Respect F B (fun u v => ¬P u v) := by
  intro X C A a s hs ctx
  obtain ⟨r,d,p,g⟩ := h A a s hs ctx
  exact ⟨r,d,p,fun x y c l m b k => not_congr (g x y c l m b k)⟩

theorem Respect.conj (h : Respect F B P) (k : Respect F B Q) :
    Respect F B (fun u v => P u v ∧ Q u v) := by
  intro X C A a s hs ctx
  obtain ⟨r,d,p,g⟩ := h A a s hs ctx
  obtain ⟨t,e,q,f⟩ := k A a s hs ctx
  obtain ⟨w,j⟩ := F.join r t
  refine ⟨w,d+e,p.pair q,fun x y c l m b a => and_congr (g x y c l m ?_ (congrArg Prod.fst a))
    (f x y c l m ?_ (congrArg Prod.snd a))⟩
  · intro z lo hi
    obtain ⟨h,t⟩ := b z lo hi
    refine ⟨(Nat.mul_le_mul_right _ (by omega : d ≤ d+e)).trans h,fun i => ?_⟩
    have := t i
    generalize s i = v at this ⊢
    cases v <;> simp [Outside] at this ⊢
    exact fun u => this (j _ _ (.inl u))
  · intro z lo hi
    obtain ⟨h,t⟩ := b z lo hi
    refine ⟨(Nat.mul_le_mul_right _ (by omega : e ≤ d+e)).trans h,fun i => ?_⟩
    have := t i
    generalize s i = v at this ⊢
    cases v <;> simp [Outside] at this ⊢
    exact fun u => this (j _ _ (.inr u))

def axis : Scene ℕ := ⟨id,fun _ => True,fun x j h => x+h j⟩

theorem axis_ok (F : System) : Admissible F axis := by
  refine ⟨⟨0,fun _ _ _ _ => ?_⟩,⟨0,fun _ _ _ _ => Eventually.of_forall fun _ => trivial⟩⟩
  exact Eventually.of_forall fun _ => by simp [axis]

variable {R : Assignment D (Option I)}

def LocalWitness (F : System) (B : D → ℕ) (R : Assignment D (Option I)) :=
  ∃ (r : F.R) (k : ℕ), ∀ d v, (∃ i, R d (push i v)) →
    ∃ i, R d (push i v) ∧ (i ≤ k*(B d+1) ∨ ∃ j, F.near r (v j) i)

/-- Repetition of just one unary colour suffices. If the least witness
is too far from every parameter, replace it by the earlier occurrence.
The whole interval must be free of contacts with the context. -/
theorem least (a : Respect F B R) : LocalWitness F B R := by
  let C := D × (I → ℕ)
  let s : Option I → Label ℕ C := push (.inl id) (fun i => .inr (fun c => c.2 i))
  have hs : ∀ i, Legal F axis (s i) := by
    rintro (_|i)
    · exact show Mobile F axis id from ⟨⟨F.unit,fun n _ => F.refl n⟩,0,(axis_ok F).base⟩
    · trivial
  obtain ⟨r,k,p,h⟩ := a axis (axis_ok F) s hs (fun c : C => c.1)
  obtain ⟨m,e⟩ := p.stable
  obtain ⟨b,N,g⟩ := F.repeatPoint p.Hue p.color ⟨m,fun x l => e x trivial l⟩
  obtain ⟨f,mirror⟩ := F.flip b
  obtain ⟨t,back⟩ := F.flip r
  obtain ⟨w,combine⟩ := F.chain t f
  obtain ⟨K,L⟩ := F.linear f
  refine ⟨w,N+K*k,fun d v ex => ?_⟩
  let x := Nat.find ex
  have yes : R d (push x v) := Nat.find_spec ex
  refine ⟨x,yes,?_⟩
  by_contra! no
  have big := no.1
  rw [Nat.add_mul,Nat.mul_assoc] at big
  obtain ⟨y,lt,eq,close⟩ := g x (by have count : N ≤ N*(B d+1) := Nat.le_mul_of_pos_right N (Nat.succ_pos (B d)); omega)
  have ap : Apart F r k axis x y s (B ∘ (fun c : C => c.1)) (d,v) := by
    intro z lo hi
    change min x y ≤ z at lo
    change z ≤ max x y at hi
    have link := mirror x z (close z (by omega) (by omega))
    constructor
    · change k*(B d+1) ≤ z
      by_contra! small
      have := (L z x link).trans (Nat.mul_le_mul_left K small)
      omega
    · rintro (_|i)
      · trivial
      · exact fun col => no.2 i (combine _ _ _ (back z (v i) col) link)
  have env (y : ℕ) : (fun i => read (s i) y (d,v)) = push y v := by
    funext i; cases i <;> rfl
  have t := h x y (d,v) trivial trivial ap eq
  rw [env,env] at t
  exact Nat.find_min ex lt (t.mp yes)

end Extensions.Windows
