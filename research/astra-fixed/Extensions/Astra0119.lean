import Extensions.Astra0118

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

inductive ThreeOrder where
  | xyz
  | xzy
  | yxz
  | yzx
  | zxy
  | zyx

def threeOrders : List ThreeOrder :=
  [.xyz,.xzy,.yxz,.yzx,.zxy,.zyx]

theorem three_order_mem (o : ThreeOrder) : o ∈ threeOrders := by
  cases o <;> simp [threeOrders]

def ThreeOrder.place (o : ThreeOrder) (x y z : ℕ) : ℕ × ℕ × ℕ :=
  match o with
  | .xyz => (x,y,z)
  | .xzy => (x,z,y)
  | .yxz => (y,x,z)
  | .yzx => (z,x,y)
  | .zxy => (y,z,x)
  | .zyx => (z,y,x)

def ThreeOrder.expand (o : ThreeOrder) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  o.place (p.1+p.2.1+p.2.2) (p.1+p.2.1) p.1

def ThreeOrder.pull (o : ThreeOrder) (f : ℤ → ℤ → ℤ → ThreeTest)
    (a b c : ℤ) : ThreeTest :=
  match o with
  | .xyz => f a b c
  | .xzy => f a c b
  | .yxz => f b a c
  | .yzx => f b c a
  | .zxy => f c a b
  | .zyx => f c b a

def ThreeOrder.relabel (o : ThreeOrder) : ThreeTest → ThreeTest
  | .sign a b c s => o.pull (fun i j k => .sign i j k s) a b c
  | .residue a b c r => o.pull (fun i j k => .residue i j k r) a b c

def ThreeTest.atPoint (B q : ℕ) (p : ℕ × ℕ × ℕ) : ThreeTest → Prop
  | .sign a b c s => s.matchesValue (Three.row B a b c p.1 p.2.1 p.2.2)
  | .residue a b c r => (q : ℤ) ∣ Three.row B a b c p.1 p.2.1 p.2.2 - r

def threeFeasibleAt (B q T : ℕ) (l : List ThreeTest) (p : ℕ × ℕ × ℕ) : Prop :=
  (T ≤ p.1 ∧ T ≤ p.2.1 ∧ T ≤ p.2.2) ∧
    ∀ t ∈ l, t.atPoint B q p

theorem three_relabel_holds (B q m d e : ℕ) (o : ThreeOrder) (t : ThreeTest) :
    (o.relabel t).holds B q m d e ↔ t.atPoint B q (o.expand (m,d,e)) := by
  cases o <;> cases t <;>
    simp only [ThreeOrder.relabel,ThreeOrder.pull,ThreeOrder.expand,
      ThreeOrder.place,ThreeTest.holds,ThreeTest.atPoint,Three.row,
      add_assoc,add_left_comm,add_comm]

theorem three_order_fits (B q T : ℕ) (l : List ThreeTest)
    (o : ThreeOrder) (m d e : ℕ) :
    threeFeasibleAt B q T l (o.expand (m,d,e)) ↔
      T ≤ m ∧ threeFits B q (l.map o.relabel) m d e := by
  let p := o.expand (m,d,e)
  have ht : (T ≤ p.1 ∧ T ≤ p.2.1 ∧ T ≤ p.2.2) ↔ T ≤ m := by
    cases o <;> simp only [p,ThreeOrder.expand,ThreeOrder.place] <;> omega
  rw [threeFeasibleAt,ht]
  apply and_congr_right'
  constructor
  · intro h t hmem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hmem
    exact (three_relabel_holds B q m d e o u).mpr (h u hu)
  · intro h t hmem
    exact (three_relabel_holds B q m d e o t).mp
      (h _ (List.mem_map.mpr ⟨t,hmem,rfl⟩))

theorem three_order_cover (p : ℕ × ℕ × ℕ) :
    ∃ o : ThreeOrder, ∃ m d e : ℕ, o.expand (m,d,e) = p := by
  rcases p with ⟨x,y,z⟩
  have h : (z ≤ y ∧ y ≤ x) ∨ (y ≤ z ∧ z ≤ x) ∨
      (z ≤ x ∧ x ≤ y) ∨ (x ≤ z ∧ z ≤ y) ∨
      (y ≤ x ∧ x ≤ z) ∨ (x ≤ y ∧ y ≤ z) := by omega
  rcases h with h | h | h | h | h | h
  · exact ⟨.xyz,z,y-z,x-y,by
      simp only [ThreeOrder.expand,ThreeOrder.place,
        Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2]⟩
  · exact ⟨.xzy,y,z-y,x-z,by
      simp only [ThreeOrder.expand,ThreeOrder.place,
        Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2]⟩
  · exact ⟨.yxz,z,x-z,y-x,by
      simp only [ThreeOrder.expand,ThreeOrder.place,
        Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2]⟩
  · exact ⟨.yzx,x,z-x,y-z,by
      simp only [ThreeOrder.expand,ThreeOrder.place,
        Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2]⟩
  · exact ⟨.zxy,y,x-y,z-x,by
      simp only [ThreeOrder.expand,ThreeOrder.place,
        Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2]⟩
  · exact ⟨.zyx,x,y-x,z-y,by
      simp only [ThreeOrder.expand,ThreeOrder.place,
        Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2]⟩

def threeOrderLoad (l : List ThreeTest) : ℕ :=
  threeOrders.foldr (fun o k => max (threeLoad (l.map o.relabel)).1 k) 0

theorem three_order_load_le (l : List ThreeTest) (o : ThreeOrder) :
    (threeLoad (l.map o.relabel)).1 ≤ threeOrderLoad l := by
  have aux (os : List ThreeOrder) (ho : o ∈ os) :
      (threeLoad (l.map o.relabel)).1 ≤
        os.foldr (fun a k => max (threeLoad (l.map a.relabel)).1 k) 0 := by
    induction os with
    | nil => simp at ho
    | cons a os ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp ho with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  exact aux threeOrders (three_order_mem o)

def threeUnsortedHits (B q K W : ℕ) (l : List ThreeTest) (T : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  threeOrders.flatMap fun o =>
    (threeActualHits B q K W (l.map o.relabel) T).map o.expand

theorem three_unsorted_hits {B q K W T : ℕ} (hB : 2 ≤ B) (hq : 0 < q)
    (l : List ThreeTest) (hK : threeOrderLoad l < 2^K) (hT : T < 2^W) :
    let E := K+q+q*q
    let F := K+K+E+W+q*q*(q*q)
    let N := (E+1)*(F+1)*(q+q*q) + (E+1)*(q*(q*q))
    let S := threeUnsortedHits B q K W l T
    S.length ≤ 6*N ∧
      (∀ p ∈ S, threeFeasibleAt B q T l p) ∧
      ((∃ p, threeFeasibleAt B q T l p) ↔ ∃ p, p ∈ S) := by
  intro E F N S
  let scan (o : ThreeOrder) := threeActualHits B q K W (l.map o.relabel) T
  have info (o : ThreeOrder) := three_actual_hits hB hq (l.map o.relabel)
    ((three_order_load_le l o).trans_lt hK) hT
  have bound (os : List ThreeOrder) :
      (os.flatMap fun o => (scan o).map o.expand).length ≤ os.length*N := by
    induction os with
    | nil => simp
    | cons o os ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
        Nat.succ_mul,Nat.add_comm (os.length*N) N]
      exact Nat.add_le_add (info o).1 ih
  have mem (p : ℕ × ℕ × ℕ) :
      p ∈ S ↔ ∃ o : ThreeOrder, ∃ r ∈ scan o, o.expand r = p := by
    simp only [S,threeUnsortedHits,List.mem_flatMap,List.mem_map,
      three_order_mem,true_and,scan]
  have sound (p : ℕ × ℕ × ℕ) (hp : p ∈ S) : threeFeasibleAt B q T l p := by
    obtain ⟨o,⟨m,d,e⟩,hr,rfl⟩ := (mem p).mp hp
    exact (three_order_fits B q T l o m d e).mpr ((info o).2.1 m d e hr)
  refine ⟨bound threeOrders,sound,?_,?_⟩
  · rintro ⟨p,hp⟩
    obtain ⟨o,m,d,e,rfl⟩ := three_order_cover p
    obtain ⟨n,f,g,h⟩ := (info o).2.2.mp
      ⟨m,d,e,(three_order_fits B q T l o m d e).mp hp⟩
    exact ⟨_,(mem _).mpr ⟨o,(n,f,g),h,rfl⟩⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,sound p hp⟩

end
end FixedQuery.Astra
