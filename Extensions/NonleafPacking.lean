import Extensions.TreeExchange
import Extensions.Packing

/-! Actual one-helper tree selections and their nonleaf restrictions.
All resource counts refer to the original finite Inventory. -/
namespace Extensions.NonleafPacking
open Finset Choice
noncomputable section

variable {E V J : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq J]

abbrev Pick := Inventory.Pick E J V

/-- The existing tree-packing witness, with its selected pairs exposed. -/
structure Selection (I : Inventory E V) (K H : Finset J)
    (Z : Finset (Pick (E:=E) (J:=J) (V:=V))) : Prop where
  legal : Z ⊆ I.choices K H
  injective : Set.InjOn Prod.fst (Z : Set (Pick (E:=E) (J:=J) (V:=V)))
  connected : ∀ j ∈ K, (I.view H j).Connected Z
  minimal : ∀ a ∈ Z, ¬(I.view H a.2.1).Connected (Z.erase a)

def slot (Z : Finset (Pick (E:=E) (J:=J) (V:=V))) (j : J) :=
  Z.filter fun a => a.2.1 = j

def spokes (I : Inventory E V) (Z : Finset (Pick (E:=E) (J:=J) (V:=V))) (j : J) :=
  Z.filter fun a => a.2.1 = j ∧ (a.2.2.1 = I.h ∨ a.2.2.2 = I.h)

def helperDegree (I : Inventory E V) (Z : Finset (Pick (E:=E) (J:=J) (V:=V))) (j : J) :=
  (spokes I Z j).card

def totalHelperDegree (I : Inventory E V) (H : Finset J)
    (Z : Finset (Pick (E:=E) (J:=J) (V:=V))) := ∑ j ∈ H, helperDegree I Z j

def helperLeaves (I : Inventory E V) (H : Finset J)
    (Z : Finset (Pick (E:=E) (J:=J) (V:=V))) :=
  H.filter fun j => helperDegree I Z j = 1

def helperResources (I : Inventory E V) := I.S.filter fun e => I.spoke e = true

def forcedResources (I : Inventory E V) (t : V) :=
  (helperResources I).filter fun e => I.support e = {t}

/-- Actual resource-injective minimal connected selections, with no helper leaves. -/
def ProperRealized (I : Inventory E V) (K : Finset J) (p : ℕ) : Prop :=
  ∃ H ⊆ K, ∃ Z, Selection I K H Z ∧
    (∀ j ∈ H, 2 ≤ helperDegree I Z j) ∧ H.card = p

variable {I : Inventory E V} {K H : Finset J}
  {Z : Finset (Pick (E:=E) (J:=J) (V:=V))} {p : ℕ}

omit [DecidableEq E] in
private lemma choice_resource {a : Pick (E:=E) (J:=J) (V:=V)}
    (ha : a ∈ I.choices K H) : a.1 ∈ I.S :=
  (mem_product.mp (mem_filter.mp ha).1).1

omit [DecidableEq E] in
private lemma choice_slot {a : Pick (E:=E) (J:=J) (V:=V)}
    (ha : a ∈ I.choices K H) : a.2.1 ∈ K :=
  (mem_product.mp (mem_product.mp (mem_filter.mp ha).1).2).1

omit [DecidableEq E] in
private lemma choice_active {a : Pick (E:=E) (J:=J) (V:=V)}
    (ha : a ∈ I.choices K H) : (I.view H a.2.1).active a :=
  ⟨rfl,(mem_filter.mp ha).2.2.2.2⟩

/-- The maximal-degree, minimal-leaf choice exists among actual legal
resource-injective tree packings. This finite optimization changes neither
the inventory nor the prescribed helper slots. -/
theorem optimized_selection (pack : I.Pack K H) :
    ∃ Z, Selection I K H Z ∧ ∀ Q, Selection I K H Q →
      totalHelperDegree I H Q ≤ totalHelperDegree I H Z ∧
      (totalHelperDegree I H Q = totalHelperDegree I H Z →
        (helperLeaves I H Z).card ≤ (helperLeaves I H Q).card) := by
  classical
  obtain ⟨R,legal,inj,conn,minimal⟩ := (I.prune K H).mp pack
  let W := (I.choices K H).powerset.filter fun Q => Selection I K H Q
  have wr : R ∈ W := mem_filter.mpr
    ⟨mem_powerset.mpr legal,⟨legal,inj,conn,minimal⟩⟩
  obtain ⟨A,wa,maximal⟩ := exists_max_image W (totalHelperDegree I H) ⟨R,wr⟩
  let U := W.filter fun Q => totalHelperDegree I H Q = totalHelperDegree I H A
  have ua : A ∈ U := mem_filter.mpr ⟨wa,rfl⟩
  obtain ⟨Z,uz,least⟩ := exists_min_image U (fun Q => (helperLeaves I H Q).card) ⟨A,ua⟩
  obtain ⟨wz,degree_eq⟩ := mem_filter.mp uz
  refine ⟨Z,(mem_filter.mp wz).2,?_⟩
  intro Q selection
  have wq : Q ∈ W := mem_filter.mpr ⟨mem_powerset.mpr selection.legal,selection⟩
  refine ⟨?_,?_⟩
  · rw [degree_eq]
    exact maximal Q wq
  intro same
  exact least Q (mem_filter.mpr ⟨wq,same.trans degree_eq⟩)

/-- Restricting the global selection to a slot gives an actual labelled tree. -/
theorem Selection.slot_tree (sel : Selection I K H Z) {j : J} (hj : j ∈ K) :
    TreeExchange.Tree (I.view H j) (slot Z j) := by
  have active {a : Pick (E:=E) (J:=J) (V:=V)} (ha : a ∈ slot Z j) :
      (I.view H j).active a := by
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    simpa only [eq] using choice_active (sel.legal ha)
  refine ⟨?_,fun a ha => active ha,?_,?_⟩
  · obtain ⟨v,hv⟩ := I.live
    refine ⟨v,?_⟩
    change v ∈ I.vertices H j
    unfold Inventory.vertices
    split
    · exact mem_insert_of_mem hv
    exact hv
  · intro x hx y hy f hf
    apply sel.connected j hj x hx y hy f
    intro a ha act
    exact hf a (mem_filter.mpr ⟨ha,act.1⟩) act
  intro a ha connected
  obtain ⟨ina,slot_eq⟩ := mem_filter.mp ha
  apply sel.minimal a ina
  rw [slot_eq]
  intro x hx y hy f hf
  apply connected x hx y hy f
  intro b hb act
  exact hf b (mem_erase.mpr ⟨(mem_erase.mp hb).1,
    (mem_filter.mp (mem_erase.mp hb).2).1⟩) act

/-- A prescribed helper cannot be isolated in a connected slot containing
the nonempty terminal set. -/
theorem Selection.helper_degree_pos (sel : Selection I K H Z) (sub : H ⊆ K)
    {j : J} (hj : j ∈ H) : 0 < helperDegree I Z j := by
  obtain ⟨t,ht⟩ := I.live
  have root_in : I.h ∈ (I.view H j).nodes := by
    simp [Inventory.view,Inventory.vertices,hj]
  have terminal : t ∈ (I.view H j).nodes := by
    simp [Inventory.view,Inventory.vertices,hj,ht]
  have other : t ∉ ({I.h} : Finset V) := by
    intro same
    exact I.free (mem_singleton.mp same ▸ ht)
  obtain ⟨a,ha,active,cross⟩ := (I.view H j).connected_cuts.mp
    (sel.connected j (sub hj)) {I.h} I.h root_in t terminal (mem_singleton_self _) other
  apply card_pos.mpr
  refine ⟨a,mem_filter.mpr ⟨ha,active.1,?_⟩⟩
  change ¬(a.2.2.1 ∈ ({I.h} : Finset V) ↔ a.2.2.2 ∈ ({I.h} : Finset V)) at cross
  by_cases left : a.2.2.1 = I.h
  · exact Or.inl left
  right
  by_contra no
  exact cross (by simp [left,no])

omit [DecidableEq E] in
private lemma helper_port {e : E} (he : e ∈ I.S) (hh : I.h ∈ I.ports e) :
    I.spoke e = true := by
  cases sp : I.spoke e
  · have hs : I.h ∈ I.support e := by simpa [Inventory.ports,sp] using hh
    exact False.elim (I.free (I.fits e he hs))
  rfl

private lemma spoke_resource (sel : Selection I K H Z) {j : J}
    {a : Pick (E:=E) (J:=J) (V:=V)} (ha : a ∈ spokes I Z j) :
    a.1 ∈ helperResources I := by
  obtain ⟨ina,_,left_or_right⟩ := mem_filter.mp ha
  have legal := sel.legal ina
  have ports := (mem_filter.mp legal).2.2
  refine mem_filter.mpr ⟨choice_resource legal,?_⟩
  apply helper_port (choice_resource legal)
  rcases left_or_right with left|right
  · exact left ▸ ports.1
  exact right ▸ ports.2.1

/-- Distinct helper incidences across all slots consume distinct original
helper-capable resources. The bound counts resources, not endpoint pairs. -/
theorem Selection.helper_degree_sum_le (sel : Selection I K H Z) :
    (∑ j ∈ H, helperDegree I Z j) ≤ (helperResources I).card := by
  classical
  let U := H.biUnion (spokes I Z)
  have dis : (H : Set J).PairwiseDisjoint (spokes I Z) := by
    intro j _ k _ different
    apply disjoint_left.mpr
    intro a ha hb
    have aj := (mem_filter.mp ha).2.1
    have ak := (mem_filter.mp hb).2.1
    exact different (aj.symm.trans ak)
  have sub : U ⊆ Z := by
    intro a ha
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hj).1
  have inj : Set.InjOn Prod.fst (U : Set (Pick (E:=E) (J:=J) (V:=V))) :=
    fun _ ha _ hb eq => sel.injective (sub ha) (sub hb) eq
  have image : U.image Prod.fst ⊆ helperResources I := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
    exact spoke_resource sel hj
  have bound := card_le_card image
  rw [card_image_of_injOn inj] at bound
  simpa only [U,card_biUnion dis,helperDegree] using bound

/-- Every nonleaf helper occurrence requires two different physical resources. -/
theorem two_spoke_bound (proper : ProperRealized I K p) :
    2 * p ≤ (helperResources I).card := by
  obtain ⟨H,_,Z,sel,degree,rfl⟩ := proper
  have bound := sum_le_sum (fun j hj => degree j hj)
  have counts : (∑ _j ∈ H, (2 : ℕ)) = 2 * H.card := by simp [Nat.mul_comm]
  rw [counts] at bound
  exact bound.trans sel.helper_degree_sum_le

/-- A nonleaf packing is in particular a packing with the prescribed count. -/
theorem ordinary_of_proper (proper : ProperRealized I K p) : I.Realized K p := by
  obtain ⟨H,sub,Z,sel,_,eq⟩ := proper
  exact ⟨H,sub,⟨Z,sel.legal,sel.injective,sel.connected⟩,eq⟩

omit [DecidableEq E] in
private lemma vertices_erase_ne {j k : J} (ne : k ≠ j) :
    I.vertices (H.erase j) k = I.vertices H k := by
  simp [Inventory.vertices,ne]

omit [DecidableEq E] in
private lemma view_erase_ne {j k : J} (ne : k ≠ j) :
    I.view (H.erase j) k = I.view H k := by
  simp only [Inventory.view,vertices_erase_ne (I:=I) (H:=H) ne]

/-- Pruning a unique helper spoke gives an actual packing with that helper
slot removed. Original resources and terminal ports are preserved. -/
theorem Selection.drop_leaf (sel : Selection I K H Z) (sub : H ⊆ K)
    {j : J} (hj : j ∈ H) (degree : helperDegree I Z j = 1) :
    I.Pack K (H.erase j) := by
  classical
  obtain ⟨a,leaf⟩ := card_eq_one.mp degree
  have spoke_a : a ∈ spokes I Z j := by rw [leaf]; exact mem_singleton_self _
  obtain ⟨ina,aslot,incident⟩ := mem_filter.mp spoke_a
  have legal_a := sel.legal ina
  have different := (mem_filter.mp legal_a).2.1
  have only {b : Pick (E:=E) (J:=J) (V:=V)} (hb : b ∈ Z.erase a)
      (bj : b.2.1 = j) : b.2.2.1 ≠ I.h ∧ b.2.2.2 ≠ I.h := by
    have impossible (ends : b.2.2.1 = I.h ∨ b.2.2.2 = I.h) : False := by
      have mem : b ∈ spokes I Z j := mem_filter.mpr
        ⟨mem_of_mem_erase hb,bj,ends⟩
      have same : b = a := by simpa only [leaf,mem_singleton] using mem
      exact (mem_erase.mp hb).1 same
    exact ⟨fun h => impossible (Or.inl h),fun h => impossible (Or.inr h)⟩
  have new_vertices {b : Pick (E:=E) (J:=J) (V:=V)} (hb : b ∈ Z.erase a) :
      b.2.2.1 ∈ I.vertices (H.erase j) b.2.1 ∧
      b.2.2.2 ∈ I.vertices (H.erase j) b.2.1 := by
    have old := (mem_filter.mp (sel.legal (mem_of_mem_erase hb))).2.2.2.2
    by_cases bj : b.2.1 = j
    · have away := only hb bj
      have vl : b.2.2.1 ∈ insert I.h I.T := by
        simpa [Inventory.vertices,bj,hj] using old.1
      have vr : b.2.2.2 ∈ insert I.h I.T := by
        simpa [Inventory.vertices,bj,hj] using old.2
      have tl := (mem_insert.mp vl).resolve_left away.1
      have tr := (mem_insert.mp vr).resolve_left away.2
      simpa [Inventory.vertices,bj] using And.intro tl tr
    simpa only [vertices_erase_ne (I:=I) (H:=H) bj] using old
  have legal : Z.erase a ⊆ I.choices K (H.erase j) := by
    intro b hb
    have old := mem_filter.mp (sel.legal (mem_of_mem_erase hb))
    exact mem_filter.mpr ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,new_vertices hb⟩
  have neighbor : ∃ t ∈ I.T,
      (a.2.2.1 = I.h ∧ a.2.2.2 = t) ∨ (a.2.2.1 = t ∧ a.2.2.2 = I.h) := by
    have old := (mem_filter.mp legal_a).2.2.2.2
    rcases incident with left|right
    · have away : a.2.2.2 ≠ I.h := fun h => different (left.trans h.symm)
      have wide : a.2.2.2 ∈ insert I.h I.T := by
        simpa [Inventory.vertices,aslot,hj] using old.2
      exact ⟨a.2.2.2,(mem_insert.mp wide).resolve_left away,Or.inl ⟨left,rfl⟩⟩
    have away : a.2.2.1 ≠ I.h := fun h => different (h.trans right.symm)
    have wide : a.2.2.1 ∈ insert I.h I.T := by
      simpa [Inventory.vertices,aslot,hj] using old.1
    exact ⟨a.2.2.1,(mem_insert.mp wide).resolve_left away,Or.inr ⟨rfl,right⟩⟩
  obtain ⟨t,terminal,ends⟩ := neighbor
  have tne : t ≠ I.h := fun eq => I.free (eq ▸ terminal)
  refine ⟨Z.erase a,legal,sel.injective.mono (erase_subset _ _),?_⟩
  intro k hk
  by_cases same_slot : k = j
  · subst k
    intro x hx y hy f hf
    have xt : x ∈ I.T := by simpa [Inventory.view,Inventory.vertices] using hx
    have yt : y ∈ I.T := by simpa [Inventory.view,Inventory.vertices] using hy
    have xn : x ≠ I.h := fun eq => I.free (eq ▸ xt)
    have yn : y ≠ I.h := fun eq => I.free (eq ▸ yt)
    have oldx : x ∈ (I.view H j).nodes := by
      simp [Inventory.view,Inventory.vertices,hj,xt]
    have oldy : y ∈ (I.view H j).nodes := by
      simp [Inventory.view,Inventory.vertices,hj,yt]
    let extend := fun v => if v = I.h then f t else f v
    have original := sel.connected j (sub hj) x oldx y oldy extend (by
      intro b hb active
      by_cases eq : b = a
      · subst b
        change extend a.2.2.1 = extend a.2.2.2
        rcases ends with ⟨left,right⟩|⟨left,right⟩ <;>
          simp only [extend,left,right,if_pos rfl,if_neg tne]
      have rem := mem_erase.mpr ⟨eq,hb⟩
      have away := only rem active.1
      have valid : (I.view (H.erase j) j).active b := by
        have nv := new_vertices rem
        simpa only [active.1] using
          (show (I.view (H.erase j) b.2.1).active b from ⟨rfl,nv⟩)
      have relation := hf b rem valid
      change extend b.2.2.1 = extend b.2.2.2
      simpa only [extend,Inventory.view,if_neg away.1,if_neg away.2] using relation)
    simpa only [extend,if_neg xn,if_neg yn] using original
  rw [view_erase_ne (I:=I) (H:=H) same_slot]
  intro x hx y hy f hf
  apply sel.connected k hk x hx y hy f
  intro b hb active
  have ne : b ≠ a := by
    intro eq
    have same := (congrArg (fun c : Pick (E:=E) (J:=J) (V:=V) => c.2.1) eq).symm
    exact same_slot (active.1.symm.trans (same.symm.trans aslot))
  exact hf b (mem_erase.mpr ⟨ne,hb⟩) active

/-- The least feasible helper count is attained with no helper leaves.
This establishes the unchanged lower endpoint independently of the still
open upper-endpoint/converse exchange composition. -/
theorem minimal_count_proper (realized : I.Realized K p)
    (least : ∀ q : ℕ, I.Realized K q → p ≤ q) : ProperRealized I K p := by
  obtain ⟨H,sub,pack,count⟩ := realized
  obtain ⟨Z,legal,inj,conn,minimal⟩ := (I.prune K H).mp pack
  have sel : Selection I K H Z := ⟨legal,inj,conn,minimal⟩
  refine ⟨H,sub,Z,sel,?_,count⟩
  intro j hj
  have positive := sel.helper_degree_pos sub hj
  by_contra small
  have leaf : helperDegree I Z j = 1 := by omega
  have lower := least (H.erase j).card
    ⟨H.erase j,(erase_subset j H).trans sub,sel.drop_leaf sub hj leaf,rfl⟩
  have size := card_erase_add_one hj
  omega

omit [DecidableEq E] in
private lemma forced_endpoints {t : V} {a : Pick (E:=E) (J:=J) (V:=V)}
    (ha : a ∈ I.choices K H) (forced : a.1 ∈ forcedResources I t) :
    (a.2.2.1 = I.h ∧ a.2.2.2 = t) ∨ (a.2.2.1 = t ∧ a.2.2.2 = I.h) := by
  obtain ⟨resource,support⟩ := mem_filter.mp forced
  have sp := (mem_filter.mp resource).2
  obtain ⟨_,different,left,right,_⟩ := mem_filter.mp ha
  have left' : a.2.2.1 = I.h ∨ a.2.2.1 = t := by
    simpa [Inventory.ports,sp,support] using left
  have right' : a.2.2.2 = I.h ∨ a.2.2.2 = t := by
    simpa [Inventory.ports,sp,support] using right
  rcases left' with lh|lt <;> rcases right' with rh|rt
  · exact False.elim (different (lh.trans rh.symm))
  · exact Or.inl ⟨lh,rt⟩
  · exact Or.inr ⟨lt,rh⟩
  exact False.elim (different (lt.trans rt.symm))

private lemma forced_spokes_unique (sel : Selection I K H Z) {j : J} (hj : j ∈ K)
    {t : V} {a b : Pick (E:=E) (J:=J) (V:=V)}
    (ha : a ∈ spokes I Z j) (hb : b ∈ spokes I Z j)
    (fa : a.1 ∈ forcedResources I t) (fb : b.1 ∈ forcedResources I t) : a = b := by
  by_contra different
  have ina : a ∈ slot Z j := mem_filter.mpr
    ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩
  have inb : b ∈ slot Z j := mem_filter.mpr
    ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.1⟩
  have tree := sel.slot_tree hj
  apply tree.ends_unlinked ina
  intro f hf
  have relation := hf b (mem_erase.mpr ⟨Ne.symm different,inb⟩) (tree.valid b inb)
  have ea := forced_endpoints (sel.legal (mem_filter.mp ha).1) fa
  have eb := forced_endpoints (sel.legal (mem_filter.mp hb).1) fb
  change f a.2.2.1 = f a.2.2.2
  change f b.2.2.1 = f b.2.2.2 at relation
  rcases ea with ⟨al,ar⟩|⟨al,ar⟩ <;> rcases eb with ⟨bl,br⟩|⟨bl,br⟩
  · simpa only [al,ar,bl,br] using relation
  · simpa only [al,ar,bl,br] using relation.symm
  · simpa only [al,ar,bl,br] using relation.symm
  · simpa only [al,ar,bl,br] using relation

private lemma nonforced_spoke (sel : Selection I K H Z) {j : J} (hj : j ∈ K)
    (degree : 2 ≤ helperDegree I Z j) (t : V) :
    ∃ a ∈ spokes I Z j, a.1 ∉ forcedResources I t := by
  have size : 1 < (spokes I Z j).card := by change 2 ≤ (spokes I Z j).card at degree; omega
  obtain ⟨a,ha,b,hb,different⟩ := one_lt_card.mp size
  by_cases fa : a.1 ∈ forcedResources I t
  · refine ⟨b,hb,?_⟩
    intro fb
    exact different (forced_spokes_unique sel hj ha hb fa fb)
  exact ⟨a,ha,fa⟩

/-- In every counted helper tree at most one spoke can use a resource whose
only terminal port is t. Thus each occurrence needs a distinct nonforced
helper resource. The argument uses actual endpoint pairs and tree minimality. -/
theorem forced_resource_bound (proper : ProperRealized I K p) (t : V) :
    p ≤ (helperResources I).card - (forcedResources I t).card := by
  classical
  obtain ⟨H,sub,Z,sel,degree,rfl⟩ := proper
  let U := (H.biUnion (spokes I Z)).filter fun a => a.1 ∉ forcedResources I t
  have selected : U ⊆ Z := by
    intro a ha
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp ha).1
    exact (mem_filter.mp hj).1
  have slots : H ⊆ U.image (fun a => a.2.1) := by
    intro j hj
    obtain ⟨a,ha,free⟩ := nonforced_spoke sel (sub hj) (degree j hj) t
    refine mem_image.mpr ⟨a,?_,(mem_filter.mp ha).2.1⟩
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,ha⟩,free⟩
  have resources : U.image Prod.fst ⊆ helperResources I \ forcedResources I t := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨pool,free⟩ := mem_filter.mp ha
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp pool
    exact mem_sdiff.mpr ⟨spoke_resource sel hj,free⟩
  have inj : Set.InjOn Prod.fst (U : Set (Pick (E:=E) (J:=J) (V:=V))) :=
    fun _ ha _ hb eq => sel.injective (selected ha) (selected hb) eq
  have lower : H.card ≤ U.card := (card_le_card slots).trans card_image_le
  have upper := card_le_card resources
  rw [card_image_of_injOn inj] at upper
  have forced_sub : forcedResources I t ⊆ helperResources I := filter_subset _ _
  rw [card_sdiff_of_subset forced_sub] at upper
  exact lower.trans upper

/-- The resource-count restrictions in the manuscript are necessary for the
actual nonleaf model. The converse is not supplied by this theorem. -/
theorem necessary (proper : ProperRealized I K p) :
    I.Realized K p ∧ 2 * p ≤ (helperResources I).card ∧
      ∀ t : V, p ≤ (helperResources I).card - (forcedResources I t).card :=
  ⟨ordinary_of_proper proper,two_spoke_bound proper,forced_resource_bound proper⟩

end
end Extensions.NonleafPacking
