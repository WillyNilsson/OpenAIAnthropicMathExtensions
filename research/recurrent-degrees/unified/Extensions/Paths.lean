import Extensions.Windows

/-! A concrete window system from simultaneous returns.
Only a coarse multiplicative interval is needed to build the system.
The finer approximation is used in the arithmetic of signs. -/
namespace Extensions.Paths
open Windows Filter
open scoped Classical

variable {L : Filter Move} {s t : ℤ}

/-- Eventually on a prescribed set of moves one can still place the
zeroth shift in any late dyadic interval. Other shifts grow at most
linearly in it and tend to infinity. -/
structure Returns (L : Filter Move) : Prop where
  hits : ∀ P : Move → Prop, (∀ᶠ h in L, P h) →
    ∃ n, ∀ x ≥ n, ∃ h, P h ∧ x ≤ h 0 ∧ h 0 ≤ 2*x
  goes : ∀ j n, ∀ᶠ h in L, n ≤ h j
  rate : ∀ j, ∃ k : ℕ, ∀ᶠ h in L, h j ≤ k*(h 0+1)

structure Path (L : Filter Move) (s : ℤ) where
  f : ℕ → ℕ
  mono : Monotone f
  cov : ∃ n, ∀ x ≥ n, ∀ j, ∀ᶠ h in L, f (x+h j) = f x + h (j+s)

def diag (L : Filter Move) : Path L 0 :=
  ⟨id,monotone_id,0,fun _ _ _ => Eventually.of_forall (by simp)⟩

theorem Path.big (a : Returns L) (u : Path L s) (x : ℕ) : ∃ y, x ≤ u.f y := by
  obtain ⟨n,e⟩ := u.cov
  obtain ⟨b,h⟩ := a.hits _ ((e n le_rfl 0).and (a.goes (0+s) x))
  obtain ⟨m,⟨d,r⟩,_⟩ := h b le_rfl
  exact ⟨n+m 0,by omega⟩

theorem Path.linear (a : Returns L) (u : Path L s) : ∃ k, ∀ x, u.f x ≤ k*(x+1) := by
  obtain ⟨n,e⟩ := u.cov
  obtain ⟨k,w⟩ := a.rate (0+s)
  obtain ⟨b,h⟩ := a.hits _ ((e n le_rfl 0).and w)
  refine ⟨u.f n+k*(2*b+2),fun x => ?_⟩
  obtain ⟨m,⟨d,r⟩,l,t⟩ := h (b+x) (by omega)
  apply (u.mono (by omega : x ≤ n+m 0)).trans
  rw [d,add_mul,mul_assoc]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
    (r.trans (Nat.mul_le_mul_left k (by nlinarith)))

def Path.thenPath (a : Returns L) (u : Path L s) (v : Path L t) : Path L (s+t) where
  f x := v.f (u.f x)
  mono := v.mono.comp u.mono
  cov := by
    obtain ⟨n,h⟩ := u.cov
    obtain ⟨b,k⟩ := v.cov
    obtain ⟨m,g⟩ := u.big a b
    refine ⟨n+m,fun x l j => ?_⟩
    filter_upwards [h x (by omega) j,k _ (g.trans (u.mono (by omega : m ≤ x))) (j+s)]
      with d e f
    rw [e,f,add_assoc]

noncomputable def Path.inv (a : Returns L) (u : Path L s) (x : ℕ) := Nat.find (u.big a x)

theorem Path.inv_le (a : Returns L) (u : Path L s) (x y : ℕ) :
    u.inv a x ≤ y ↔ x ≤ u.f y :=
  ⟨fun h => (Nat.find_spec (u.big a x)).trans (u.mono h),fun h => Nat.find_min' _ h⟩

theorem Path.inverse (a : Returns L) (u : Path L (-s)) :
    ∃ n, ∀ x ≥ n, ∀ j, ∀ᶠ h in L, u.inv a (x+h j) = u.inv a x + h (j+s) := by
  obtain ⟨n,g⟩ := u.cov
  refine ⟨u.f n+1,fun x e j => ?_⟩
  have large : n < u.inv a x := lt_of_not_ge fun z => by have := (u.inv_le a _ _).mp z; omega
  have r : x ≤ u.f (u.inv a x) := (u.inv_le a _ _).mp le_rfl
  have l : u.f (u.inv a x-1) < x := lt_of_not_ge fun z => by
    have := (u.inv_le a _ _).mpr z
    omega
  filter_upwards [g _ large.le (j+s),g (u.inv a x-1) (by omega) (j+s)] with m b c
  rw [add_neg_cancel_right] at b c
  have le := (u.inv_le a (x+m j) (u.inv a x+m (j+s))).mpr (by omega)
  have lt : u.inv a x-1+m (j+s) < u.inv a (x+m j) := by
    apply lt_of_not_ge
    rw [u.inv_le,c]
    omega
  omega

structure Cell (L : Filter Move) where
  speed : ℤ
  up : Path L speed
  back : Path L (-speed)

def Cell.inside (w : Cell L) (x y : ℕ) := y ≤ w.up.f x ∧ x ≤ w.back.f y

def Cell.piece (a : Returns L) (w : Cell L) : Piece L where
  inside := w.inside
  speed := w.speed
  finite x := (Set.finite_Iic (w.up.f x)).subset fun _ h => h.1
  copy := by
    obtain ⟨n,h⟩ := w.up.cov
    obtain ⟨b,g⟩ := w.back.inverse a
    refine ⟨n+b,fun x e j => ?_⟩
    filter_upwards [h x (by omega) j,g x (by omega) j] with m d f
    intro y
    simp only [inside,← w.back.inv_le a,d,f]
    constructor
    · intro r; exact ⟨y - m (j+w.speed),by omega⟩
    · rintro ⟨z,k,rfl⟩; omega

def Path.relabel (v : Path L s) (e : s = t) : Path L t :=
  ⟨v.f,v.mono,by subst t; exact v.cov⟩

def Cell.flip (w : Cell L) : Cell L :=
  ⟨-w.speed,w.back,w.up.relabel (neg_neg _).symm⟩

theorem Cell.rev (w : Cell L) (x y) (h : w.inside x y) : w.flip.inside y x := by
  cases w
  simp [inside,flip,Path.relabel] at *
  tauto

def Cell.chain (a : Returns L) (u v : Cell L) : Cell L :=
  ⟨u.speed+v.speed,u.up.thenPath a v.up,
    (v.back.thenPath a u.back).relabel (neg_add_rev _ _).symm⟩

theorem Cell.link (a : Returns L) (u v : Cell L) (x y z)
    (h : u.inside x y) (g : v.inside y z) : (u.chain a v).inside x z := by
  have k := g.1.trans (v.up.mono h.1)
  have t := h.2.trans (u.back.mono g.2)
  simp [inside,chain,Path.thenPath,Path.relabel,k,t]

variable {Y : Type} {c : ℕ → Y} {n : ℕ}

def Stable (L : Filter Move) (c : ℕ → Y) (n : ℕ) :=
  ∀ x ≥ n, ∀ j, ∀ᶠ h in L, c (x+h j) = c x

abbrev Late (c : ℕ → Y) (n : ℕ) := {y // ∃ x ≥ n, c x = y}

theorem later (a : Returns L) (g : Stable L c n) (y : Late c n) (x : ℕ) :
    ∃ z, x < z ∧ c z = y.val := by
  obtain ⟨b,e,f⟩ := y.property
  obtain ⟨t,h⟩ := a.hits _ (g b e 0)
  obtain ⟨m,r,l,_⟩ := h (t+x+1) (by omega)
  exact ⟨_,show x < b+m 0 by omega,r.trans f⟩

noncomputable def after (a : Returns L) (g : Stable L c n) (y : Late c n) : Path L 0 where
  f x := Nat.find (later a g y x)
  mono := by
    intro x z b
    obtain ⟨l,e⟩ := Nat.find_spec (later a g y z)
    exact Nat.find_min' _ ⟨b.trans_lt l,e⟩
  cov := by
    refine ⟨n,fun x l j => ?_⟩
    let r := Nat.find (later a g y x)
    have er : x < r ∧ c r = y.val := Nat.find_spec (later a g y x)
    let I := {i // x < i ∧ i ≤ r}
    have : Finite I := (Set.finite_Ioc x r).to_subtype
    have d : ∀ᶠ h in L, ∀ i : I, c (i.val+h j) = c i.val :=
      eventually_all.mpr fun i => g i.val (l.trans i.property.1.le) j
    filter_upwards [d] with h m
    rw [add_zero]
    apply Nat.le_antisymm
    · exact Nat.find_min' _ ⟨Nat.add_lt_add_right er.1 _,(m ⟨r,er.1,le_rfl⟩).trans er.2⟩
    · let b := Nat.find (later a g y (x+h j))
      have e : x+h j < b ∧ c b = y.val := Nat.find_spec (later a g y (x+h j))
      change r+h j ≤ b
      by_contra! p
      have u : c (b-h j+h j) = c (b-h j) := m ⟨b-h j,by omega⟩
      rw [Nat.sub_add_cancel (by omega)] at u
      exact Nat.find_min (later a g y x) (show b-h j < r by omega) ⟨by omega,u.symm.trans e.2⟩

def near (d : Finset (Cell L)) (x y : ℕ) := ∃ w ∈ d, w.inside x y

theorem repeatPoint (a : Returns L) [Finite Y] (g : Stable L c n) :
    ∃ (d : Finset (Cell L)) (t : ℕ), ∀ x ≥ t, ∃ y < x, c x = c y ∧
      ∀ z, y ≤ z → z ≤ x → near d x z := by
  let : Fintype (Late c n) := Fintype.ofFinite _
  let w : Late c n → Cell L := fun y => ⟨0,diag L,(after a g y).relabel neg_zero.symm⟩
  choose i h using fun y => later a g y 0
  obtain ⟨t,e⟩ := (Set.finite_range i).bddAbove
  refine ⟨Finset.univ.image w,t+n+1,fun x b => ?_⟩
  let v : Late c n := ⟨c x,x,by omega,rfl⟩
  let B := (Finset.range x).filter (fun k => c k = v.val)
  have f : B.Nonempty := ⟨i v,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((e (Set.mem_range_self v)).trans_lt (by omega)),(h v).2⟩⟩
  let y := B.max' f
  obtain ⟨l,k⟩ := Finset.mem_filter.mp (B.max'_mem f)
  refine ⟨y,Finset.mem_range.mp l,k.symm,fun z p r => ⟨w v,Finset.mem_image_of_mem _ (Finset.mem_univ _),r,?_⟩⟩
  change x ≤ Nat.find (later a g v z)
  by_contra! sm
  obtain ⟨lt,eq⟩ := Nat.find_spec (later a g v z)
  exact (p.trans_lt lt).not_ge (B.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr sm,eq⟩))

noncomputable def system (a : Returns L) : System where
  moves := L
  R := Finset (Cell L)
  near := near
  unit := {⟨0,diag L,(diag L).relabel neg_zero.symm⟩}
  refl _ := ⟨_,Finset.mem_singleton_self _,le_rfl,le_rfl⟩
  join u v := ⟨u ∪ v,by
    rintro x y (⟨w,h,k⟩|⟨w,h,k⟩)
    · exact ⟨w,Finset.mem_union.mpr (.inl h),k⟩
    · exact ⟨w,Finset.mem_union.mpr (.inr h),k⟩⟩
  flip u := ⟨u.image Cell.flip,by
    rintro x y ⟨w,h,k⟩
    exact ⟨w.flip,Finset.mem_image_of_mem _ h,w.rev _ _ k⟩⟩
  chain u v := ⟨(u ×ˢ v).image (fun p => p.1.chain a p.2),by
    rintro x y z ⟨w,h,k⟩ ⟨r,l,p⟩
    exact ⟨_,Finset.mem_image_of_mem _ (show (w,r) ∈ u ×ˢ v from Finset.mem_product.mpr ⟨h,l⟩),Cell.link a w r _ _ _ k p⟩⟩
  linear u := by
    choose i e using fun w : ↥u => w.val.up.linear a
    obtain ⟨k,g⟩ := (Set.finite_range i).bddAbove
    refine ⟨k,?_⟩
    rintro x y ⟨w,h,b⟩
    exact b.1.trans ((e ⟨w,h⟩ x).trans (Nat.mul_le_mul_right _ (g (Set.mem_range_self _))))
  split u := ⟨↥u,inferInstance,fun w => w.val.piece a,by
    intro x y
    exact ⟨fun ⟨w,h,k⟩ => ⟨⟨w,h⟩,k⟩,fun ⟨w,k⟩ => ⟨w.val,w.property,k⟩⟩⟩
  repeatPoint _ _ c g := by obtain ⟨n,h⟩ := g; exact repeatPoint (c := c) (n := n) a h

end Extensions.Paths
