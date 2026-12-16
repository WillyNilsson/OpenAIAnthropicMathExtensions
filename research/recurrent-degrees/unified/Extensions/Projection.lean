import Extensions.Windows

/-! Quantifier elimination at the level of finite descriptions. -/
namespace Extensions.Windows
open Filter FixedQuery.Eliminate
open scoped Classical

variable {F : System} {X I C D : Type} {A : Scene X} {s : I → Label X C}
  {B : D → ℕ} {R : Assignment D (Option I)} {ctx : C → D}

def extend (A : Scene X) (p : Piece F.moves) : Scene (X × ℕ) where
  center := fun x => A.center x.1
  live := fun x => A.live x.1 ∧ p.inside (A.center x.1) x.2
  move := fun x j h => (A.move x.1 j h,x.2+h (j+p.speed))

private theorem extend_ok (a : Admissible F A) (p : Piece F.moves) : Admissible F (extend A p) := by
  obtain ⟨n,h⟩ := a.base
  obtain ⟨m,e⟩ := a.stable
  obtain ⟨l,g⟩ := p.copy
  refine ⟨⟨n,fun x k b j => h x.1 k.1 b j⟩,⟨n+m+l,?_⟩⟩
  rintro ⟨x,y⟩ ⟨v,b⟩ t j
  change n+m+l ≤ A.center x at t
  filter_upwards [h x v (by omega) j,e x v (by omega) j,g (A.center x) (by omega) j]
    with d f a c
  refine ⟨a,?_⟩
  change p.inside (A.center (A.move x j d)) (y+d (j+p.speed))
  rw [f,add_zero,c]
  exact ⟨y,b,rfl⟩

private def collect (a : Admissible F A) (p : Piece F.moves) (v : Paint F (extend A p)) :
    Paint F A where
  Hue := Set v.Hue
  fin := inferInstance
  color := fun x => {u | ∃ y, p.inside (A.center x) y ∧ v.color (x,y) = u}
  stable := by
    obtain ⟨n,h⟩ := a.base
    obtain ⟨l,g⟩ := p.copy
    obtain ⟨k,w⟩ := v.stable
    refine ⟨n+l+k,fun x b t j => ?_⟩
    let J := {y // p.inside (A.center x) y}
    have : Finite J := (p.finite (A.center x)).to_subtype
    have e : ∀ᶠ d in F.moves, ∀ y : J, v.color (A.move x j d,y.val+d (j+p.speed)) =
        v.color (x,y.val) :=
      eventually_all.mpr fun y => w (x,y.val) ⟨b,y.property⟩ (show k ≤ A.center x by omega) j
    filter_upwards [h x b (by omega) j,g (A.center x) (by omega) j,e] with d f c u
    rw [f,add_zero]
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (c y).mp hy
      exact ⟨i,hi,(u ⟨i,hi⟩).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,(c _).mpr ⟨y,hy,rfl⟩,u ⟨y,hy⟩⟩

private def mobile (s : I → Label X C) : Option I → Label (X × ℕ) C :=
  push (.inl Prod.snd) (fun i => (s i).map (fun f z => f z.1) id)

private def frozen (s : I → Label X C) : Option I → Label X (C × ℕ) :=
  push (.inr Prod.snd) (fun i => (s i).map id (fun f z => f z.1))

private theorem mobile_ok (hs : ∀ i, Legal F A (s i)) {r : F.R} {p : Piece F.moves}
    (b : ∀ x y, p.inside x y → F.near r x y) :
    ∀ i, Legal F (extend A p) (mobile s i) := by
  rintro (_|i)
  · change Mobile F (extend A p) Prod.snd
    exact ⟨⟨r,fun x a => b _ _ a.2⟩,p.speed,0,fun _ _ _ _ => Eventually.of_forall fun _ => rfl⟩
  · have l := hs i
    simp only [mobile,push]
    generalize s i = v at l ⊢
    cases v with
    | inr => trivial
    | inl f =>
      obtain ⟨⟨w,h⟩,g,n,e⟩ := show Mobile F A f from l
      exact show Mobile F (extend A p) (fun z => f z.1) from
        ⟨⟨w,fun x a => h _ a.1⟩,g,n,fun x a => e x.1 a.1⟩

private theorem frozen_ok (hs : ∀ i, Legal F A (s i)) :
    ∀ i, Legal F A (frozen s i) := by
  rintro (_|i)
  · trivial
  · have l := hs i
    simp only [frozen,push]
    generalize s i = v at l ⊢
    cases v <;> exact l

def addOne (s : I → Label X C) (x : X) (c : C) (n : ℕ) :=
  push n (fun i => read (s i) x c)

private theorem active (a : Admissible F A) (hs : ∀ i, Legal F A (s i))
    (h : Respect F B R) (ctx : C → D) {r : F.R} (p : Piece F.moves)
    (b : ∀ x y, p.inside x y → F.near r x y) :
    ∃ (w : F.R) (k : ℕ) (q : Paint F A), ∀ x y c, A.live x → A.live y →
      Apart F w k A x y s (B ∘ ctx) c → q.color x = q.color y →
      ∀ n, p.inside (A.center x) n → R (ctx c) (addOne s x c n) →
      ∃ m, R (ctx c) (addOne s y c m) := by
  obtain ⟨w,k,v,g⟩ := h _ (extend_ok a p) _ (mobile_ok hs b) ctx
  refine ⟨w,k,collect a p v,fun x y c l t ap eq n hn f => ?_⟩
  have mem : v.color (x,n) ∈ (show Set v.Hue from (collect a p v).color x) := ⟨n,hn,rfl⟩
  rw [eq] at mem
  obtain ⟨m,hm,e⟩ := mem
  have r : Apart F w k (extend A p) (x,n) (y,m) (mobile s) (B ∘ ctx) c := by
    intro z lo hi
    obtain ⟨l,t⟩ := ap z lo hi
    refine ⟨l,?_⟩
    rintro (_|i)
    · trivial
    · have h := t i
      simp only [mobile,push]
      generalize s i = u at h ⊢
      cases u <;> exact h
  have env (x : X) (n : ℕ) : (fun i => read (mobile s i) (x,n) c) = addOne s x c n := by
    funext i
    cases i with
    | none => rfl
    | some i => simp only [mobile,addOne,push]; cases s i <;> rfl
  have res := g (x,n) (y,m) c ⟨l,hn⟩ ⟨t,hm⟩ r e.symm
  rw [env,env] at res
  exact ⟨m,res.mp f⟩

theorem System.merge (F : System) {J : Type} [Finite J] (r : J → F.R) :
    ∃ b, ∀ i x y, F.near (r i) x y → F.near b x y := by
  classical
  let _ := Fintype.ofFinite J
  suffices v : ∀ s : Finset J, ∃ b, ∀ i ∈ s, ∀ x y, F.near (r i) x y → F.near b x y by
    simpa using v Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨F.unit,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨d,k⟩ := F.join (r i) b
    refine ⟨d,fun j l x y e => k _ _ ?_⟩
    rcases Finset.mem_insert.mp l with rfl|a
    · exact .inl e
    · exact .inr (h _ a x y e)

theorem Apart.weaken {r t : F.R} {d e : ℕ} {x y : X} {b : C → ℕ} {c : C}
    (h : Apart F r d A x y s b c) (k : e ≤ d) (a : ∀ i j, F.near t i j → F.near r i j) :
    Apart F t e A x y s b c := by
  intro z l u
  obtain ⟨g,f⟩ := h z l u
  refine ⟨(Nat.mul_le_mul_right _ k).trans g,fun i => ?_⟩
  have v := f i
  generalize s i = w at v ⊢
  cases w with
  | inl => trivial
  | inr => exact fun b => v (a _ _ b)

private theorem activeAll (a : Admissible F A) (hs : ∀ i, Legal F A (s i))
    (h : Respect F B R) (ctx : C → D) (r : F.R) :
    ∃ (w : F.R) (k : ℕ) (q : Paint F A), ∀ x y c, A.live x → A.live y →
      Apart F w k A x y s (B ∘ ctx) c → q.color x = q.color y →
      ∀ n, F.near r (A.center x) n → R (ctx c) (addOne s x c n) →
      ∃ m, R (ctx c) (addOne s y c m) := by
  obtain ⟨J,f,p,e⟩ := F.split r
  choose w k q t using fun i => active a hs h ctx (p i)
    (r := r) (fun x y u => (e x y).mpr ⟨i,u⟩)
  obtain ⟨b,g⟩ := F.merge w
  obtain ⟨l,u⟩ := (Set.finite_range k).bddAbove
  refine ⟨b,l,Paint.panel q,fun x y c vx vy a eq n hn => ?_⟩
  obtain ⟨i,hi⟩ := (e _ _).mp hn
  exact t i x y c vx vy (a.weaken (u (Set.mem_range_self i)) (g i)) (congrFun eq i) n hi

private theorem fixed (a : Admissible F A) (hs : ∀ i, Legal F A (s i))
    (h : Respect F B R) (ctx : C → D) (r : F.R) (K : ℕ) :
    ∃ (w : F.R) (k : ℕ) (q : Paint F A), ∀ x y c, A.live x → A.live y →
      Apart F w k A x y s (B ∘ ctx) c → q.color x = q.color y →
      ∀ n, (n ≤ K*(B (ctx c)+1) ∨ ∃ i f, s i = Sum.inr f ∧ F.near r (f c) n) →
        R (ctx c) (addOne s x c n) → R (ctx c) (addOne s y c n) := by
  let E := fun v : C × ℕ => ctx v.1
  obtain ⟨w,k,q,g⟩ := h A a _ (frozen_ok hs) E
  obtain ⟨t,re⟩ := F.flip r
  obtain ⟨m,com⟩ := F.chain w t
  obtain ⟨b,j⟩ := F.join w m
  obtain ⟨z,fl⟩ := F.flip w
  obtain ⟨M,lin⟩ := F.linear z
  refine ⟨b,k+M*(K+1)+1,q,fun x y c l v a e n hn f => ?_⟩
  have ap : Apart F w k A x y (frozen s) (B ∘ E) (c,n) := by
    intro i lo hi
    obtain ⟨big,o⟩ := a i lo hi
    have d := a.weaken (t := w) (show k ≤ k+M*(K+1)+1 by omega)
      (fun i j' e => j i j' (.inl e)) i lo hi
    refine ⟨d.1,?_⟩
    rintro (_|u)
    · change ¬F.near w i n
      intro rel
      rcases hn with small|⟨u,v,ev,near⟩
      · have a := lin _ _ (fl _ _ rel)
        change (k+M*(K+1)+1)*(B (ctx c)+1) ≤ i at big
        have b : n+1 ≤ (K+1)*(B (ctx c)+1) := by rw [Nat.add_mul,one_mul]; omega
        have := a.trans (Nat.mul_le_mul_left M b)
        rw [Nat.add_mul,Nat.add_mul,one_mul,Nat.mul_assoc] at big
        omega
      · have h := o u
        rw [ev] at h
        exact h (j _ _ (.inr (com i n (v c) rel (re _ _ near))))
    · have h := d.2 u
      simp only [frozen,push]
      generalize s u = d at h ⊢
      cases d <;> exact h
  have env (x : X) : (fun i => read (frozen s i) x (c,n)) = addOne s x c n := by
    funext i
    cases i with
    | none => rfl
    | some i => simp only [frozen,addOne,push]; cases s i <;> rfl
  have res := g x y (c,n) l v ap e
  rw [env,env] at res
  exact res.mp f

theorem Respect.ex [Finite I] (h : Respect F B R) :
    Respect F B (fun d v => ∃ n, R d (push n v)) := by
  intro X C A a s hs ctx
  obtain ⟨r,K,find⟩ := least h
  have close (i : I) : ∃ t, ∀ x, A.live x → ∀ f, s i = .inl f → F.near t (A.center x) (f x) := by
    have l := hs i
    generalize s i = b at l ⊢
    cases b with
    | inr => exact ⟨F.unit,by simp⟩
    | inl f =>
      obtain ⟨t,u⟩ := (show Mobile F A f from l).close
      exact ⟨t,by simpa using u⟩
  choose t u using close
  obtain ⟨m,g⟩ := F.merge t
  obtain ⟨z,com⟩ := F.chain m r
  obtain ⟨p,b,v,l⟩ := activeAll a hs h ctx z
  obtain ⟨q,d,w,f⟩ := fixed a hs h ctx r K
  obtain ⟨j,o⟩ := F.join p q
  let paint := v.pair w
  have transfer (x y : X) (c : C) (hx : A.live x) (hy : A.live y)
      (ap : Apart F j (b+d) A x y s (B ∘ ctx) c) (e : paint.color x = paint.color y)
      (a : ∃ n, R (ctx c) (addOne s x c n)) : ∃ n, R (ctx c) (addOne s y c n) := by
    have left := l x y c hx hy (ap.weaken (by omega) (fun _ _ h => o _ _ (.inl h))) (congrArg Prod.fst e)
    have right := f x y c hx hy (ap.weaken (by omega) (fun _ _ h => o _ _ (.inr h))) (congrArg Prod.snd e)
    obtain ⟨n,k,h|⟨i,a⟩⟩ := find _ _ a
    · exact ⟨n,right n (.inl h) k⟩
    cases eq : s i with
    | inr v => rw [eq] at a; exact ⟨n,right n (.inr ⟨i,v,eq,a⟩) k⟩
    | inl v =>
      rw [eq] at a
      exact left n (com _ _ _ (g i _ _ (u i x hx v eq)) a) k
  exact ⟨j,b+d,paint,fun x y c hx hy ap e => ⟨transfer x y c hx hy ap e,transfer y x c hy hx ap.rev e.symm⟩⟩

end Extensions.Windows
