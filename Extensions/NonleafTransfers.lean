import Extensions.NonleafPacking

/-! Actual slot and endpoint transfers for one-helper Inventory selections.
The physical resource identity is retained when its chosen pair changes. -/
namespace Extensions.NonleafTransfers
open Finset Choice NonleafPacking
noncomputable section

variable {E V J : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq J]
variable {I : Inventory E V} {K H : Finset J}
  {Z : Finset (Pick (E:=E) (J:=J) (V:=V))}
  {a b : Pick (E:=E) (J:=J) (V:=V)}

omit [DecidableEq E] in
private lemma pick_slot {a : Pick (E:=E) (J:=J) (V:=V)}
    (ha : a ∈ I.choices K H) : a.2.1 ∈ K :=
  (mem_product.mp (mem_product.mp (mem_filter.mp ha).1).2).1

private lemma assemble (legal : Z ⊆ I.choices K H)
    (inj : Set.InjOn Prod.fst (Z : Set (Pick (E:=E) (J:=J) (V:=V))))
    (trees : ∀ j ∈ K, TreeExchange.Tree (I.view H j) (slot Z j)) :
    Selection I K H Z := by
  refine ⟨legal,inj,?_,?_⟩
  · intro j hj x hx y hy f hf
    apply (trees j hj).connected x hx y hy f
    intro c hc act
    exact hf c (mem_filter.mp hc).1 act
  intro c hc connected
  have local_tree := trees c.2.1 (pick_slot (legal hc))
  apply local_tree.minimal c (mem_filter.mpr ⟨hc,rfl⟩)
  intro x hx y hy f hf
  apply connected x hx y hy f
  intro d hd act
  exact hf d (mem_erase.mpr ⟨(mem_erase.mp hd).1,
    mem_filter.mpr ⟨mem_of_mem_erase hd,act.1⟩⟩) act

private lemma replaced_slot_same (tag : b.2.1 = a.2.1) :
    slot (insert b (Z.erase a)) a.2.1 = insert b ((slot Z a.2.1).erase a) := by
  ext c
  simp only [slot,mem_filter,mem_insert,mem_erase]
  constructor
  · rintro ⟨rfl|⟨ne,hc⟩,cj⟩
    · exact Or.inl rfl
    exact Or.inr ⟨ne,hc,cj⟩
  rintro (rfl|⟨ne,hc,cj⟩)
  · exact ⟨Or.inl rfl,tag⟩
  exact ⟨Or.inr ⟨ne,hc⟩,cj⟩

private lemma replaced_slot_other (tag : b.2.1 = a.2.1) {j : J}
    (other : j ≠ a.2.1) : slot (insert b (Z.erase a)) j = slot Z j := by
  ext c
  simp only [slot,mem_filter,mem_insert,mem_erase]
  constructor
  · rintro ⟨rfl|⟨_,hc⟩,cj⟩
    · exact False.elim (other (cj.symm.trans tag))
    exact ⟨hc,cj⟩
  rintro ⟨hc,cj⟩
  refine ⟨Or.inr ⟨?_,hc⟩,cj⟩
  intro eq
  exact other (cj.symm.trans (congrArg (fun z : Pick (E:=E) (J:=J) (V:=V) => z.2.1) eq))

/-- Replacing the chosen endpoints of one resource is an actual global
selection when its slot remains a tree. Every other slot is unchanged and
the original resource injectivity is preserved. No fresh resource is used. -/
theorem replace_selection (sel : Selection I K H Z) (ha : a ∈ Z)
    (legal_b : b ∈ I.choices K H) (resource : b.1 = a.1)
    (tag : b.2.1 = a.2.1)
    (tree : TreeExchange.Tree (I.view H a.2.1)
      (insert b ((slot Z a.2.1).erase a))) :
    Selection I K H (insert b (Z.erase a)) := by
  apply assemble
  · intro c hc
    rcases mem_insert.mp hc with rfl|old
    · exact legal_b
    exact sel.legal (mem_of_mem_erase old)
  · intro c hc d hd same
    rcases mem_insert.mp hc with rfl|oldc
    · rcases mem_insert.mp hd with rfl|oldd
      · rfl
      have eq := sel.injective ha (mem_of_mem_erase oldd) (resource.symm.trans same)
      exact False.elim ((mem_erase.mp oldd).1 eq.symm)
    rcases mem_insert.mp hd with rfl|oldd
    · have eq := sel.injective (mem_of_mem_erase oldc) ha (same.trans resource)
      exact False.elim ((mem_erase.mp oldc).1 eq)
    exact sel.injective (mem_of_mem_erase oldc) (mem_of_mem_erase oldd) same
  intro j hj
  by_cases eq : j = a.2.1
  · subst j
    rw [replaced_slot_same tag]
    exact tree
  rw [replaced_slot_other tag eq]
  exact sel.slot_tree hj

private lemma replaced_resources (ha : a ∈ Z) (resource : b.1 = a.1) :
    (insert b (Z.erase a)).image Prod.fst = Z.image Prod.fst := by
  ext e
  constructor
  · intro he
    obtain ⟨c,hc,rfl⟩ := mem_image.mp he
    rcases mem_insert.mp hc with rfl|old
    · exact mem_image.mpr ⟨a,ha,resource.symm⟩
    exact mem_image.mpr ⟨c,mem_of_mem_erase old,rfl⟩
  intro he
  obtain ⟨c,hc,rfl⟩ := mem_image.mp he
  by_cases eq : c = a
  · subst c
    exact mem_image.mpr ⟨b,mem_insert_self _ _,resource⟩
  exact mem_image.mpr ⟨c,mem_insert_of_mem (mem_erase.mpr ⟨eq,hc⟩),rfl⟩

private lemma spoke_replacement (ha : a ∈ Z) (sel : Selection I K H Z)
    (resource : b.1 = a.1) (tag : b.2.1 = a.2.1)
    (away : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h)
    (incident : b.2.2.1 = I.h ∨ b.2.2.2 = I.h) :
    ∀ j, helperDegree I (insert b (Z.erase a)) j =
      helperDegree I Z j + if j = a.2.1 then 1 else 0 := by
  have different : b ≠ a := by
    intro eq
    rw [eq] at incident
    exact incident.elim away.1 away.2
  have fresh : b ∉ Z := by
    intro hb
    exact different (sel.injective hb ha resource)
  intro j
  by_cases same : j = a.2.1
  · subst j
    have sets : spokes I (insert b (Z.erase a)) a.2.1 =
        insert b (spokes I Z a.2.1) := by
      ext c
      simp only [spokes,mem_filter,mem_insert,mem_erase]
      constructor
      · rintro ⟨rfl|⟨_,hc⟩,cj,sp⟩
        · exact Or.inl rfl
        exact Or.inr ⟨hc,cj,sp⟩
      rintro (rfl|⟨hc,cj,sp⟩)
      · exact ⟨Or.inl rfl,tag,incident⟩
      refine ⟨Or.inr ⟨?_,hc⟩,cj,sp⟩
      intro eq
      rw [eq] at sp
      exact sp.elim away.1 away.2
    have out : b ∉ spokes I Z a.2.1 := fun hb => fresh (mem_filter.mp hb).1
    simp only [helperDegree,sets,card_insert_of_notMem out]
    simp
  have sets : spokes I (insert b (Z.erase a)) j = spokes I Z j := by
    ext c
    simp only [spokes,mem_filter,mem_insert,mem_erase]
    constructor
    · rintro ⟨rfl|⟨_,hc⟩,cj,sp⟩
      · exact False.elim (same (cj.symm.trans tag))
      exact ⟨hc,cj,sp⟩
    rintro ⟨hc,cj,sp⟩
    refine ⟨Or.inr ⟨?_,hc⟩,cj,sp⟩
    intro eq
    rw [eq] at sp
    exact sp.elim away.1 away.2
  simp only [helperDegree,sets,if_neg same,Nat.add_zero]

omit [DecidableEq E] in
private lemma redirected_legal (ha : a ∈ I.choices K H) (helper : a.2.1 ∈ H)
    (spoke : I.spoke a.1 = true) {v : V}
    (endpoint : v = a.2.2.1 ∨ v = a.2.2.2) (away : v ≠ I.h) :
    (a.1,a.2.1,I.h,v) ∈ I.choices K H := by
  have old := mem_filter.mp ha
  have resource := (mem_product.mp old.1).1
  have tag := (mem_product.mp (mem_product.mp old.1).2).1
  have vertex : v ∈ I.vertices H a.2.1 := by
    rcases endpoint with rfl|rfl
    · exact old.2.2.2.2.1
    exact old.2.2.2.2.2
  have vp : v ∈ I.ports a.1 := by
    rcases endpoint with rfl|rfl
    · exact old.2.2.1
    exact old.2.2.2.1
  have hh : I.h ∈ I.vertices H a.2.1 := by
    simp [Inventory.vertices,helper]
  have wide : v ∈ insert I.h I.T := by
    simpa [Inventory.vertices,helper] using vertex
  refine mem_filter.mpr ⟨mem_product.mpr ⟨resource,mem_product.mpr
    ⟨tag,mem_product.mpr ⟨mem_insert_self _ _,wide⟩⟩⟩,Ne.symm away,?_,vp,hh,vertex⟩
  simp [Inventory.ports,spoke]

/-- An actual selected helper-capable resource that currently joins two
terminals in a helper slot can be redirected toward the helper. The same
resource is kept, every slot remains a minimal tree, and helper degree rises
by exactly one. This proves the first optimization step of the nonleaf proof. -/
theorem redirect_selected (sel : Selection I K H Z) (ha : a ∈ Z)
    (helper : a.2.1 ∈ H) (spoke : I.spoke a.1 = true)
    (away : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h) :
    ∃ v, (v = a.2.2.1 ∨ v = a.2.2.2) ∧
      let Q := insert (a.1,a.2.1,I.h,v) (Z.erase a)
      Selection I K H Q ∧ Q.image Prod.fst = Z.image Prod.fst ∧
      (∀ j, helperDegree I Q j = helperDegree I Z j + if j = a.2.1 then 1 else 0) ∧
      totalHelperDegree I H Q = totalHelperDegree I H Z + 1 := by
  have legal_a := sel.legal ha
  have tree := sel.slot_tree (pick_slot legal_a)
  have local_a : a ∈ slot Z a.2.1 := mem_filter.mpr ⟨ha,rfl⟩
  obtain ⟨v,endpoint,apart⟩ : ∃ v, (v = a.2.2.1 ∨ v = a.2.2.2) ∧
      ¬(I.view H a.2.1).Linked ((slot Z a.2.1).erase a) I.h v := by
    rcases tree.root_separated local_a I.h with left|right
    · exact ⟨a.2.2.1,Or.inl rfl,left⟩
    exact ⟨a.2.2.2,Or.inr rfl,right⟩
  have away_v : v ≠ I.h := endpoint.elim (fun eq => eq ▸ away.1) (fun eq => eq ▸ away.2)
  let b : Pick (E:=E) (J:=J) (V:=V) := (a.1,a.2.1,I.h,v)
  have legal_b := redirected_legal legal_a helper spoke endpoint away_v
  have active : (I.view H a.2.1).active b :=
    ⟨rfl,(mem_filter.mp legal_b).2.2.2.2⟩
  have changed := tree.replace_edge local_a active apart
  have selection := replace_selection sel ha legal_b (b:=b) rfl rfl changed
  have degrees := spoke_replacement ha sel (b:=b) rfl rfl away (Or.inl rfl)
  refine ⟨v,endpoint,selection,replaced_resources ha (b:=b) rfl,degrees,?_⟩
  change (∑ j ∈ H, helperDegree I (insert b (Z.erase a)) j) =
    (∑ j ∈ H, helperDegree I Z j) + 1
  simp_rw [degrees]
  rw [sum_add_distrib]
  simp [helper]

/-- At an actual maximal-degree selection, every helper-capable resource
used in a helper slot already supplies a helper incidence. The optimization
is over original legal selections, with no extra exchange premise. -/
theorem maximal_helper_resources_are_spokes (sel : Selection I K H Z)
    (maximal : ∀ Q, Selection I K H Q → totalHelperDegree I H Q ≤ totalHelperDegree I H Z)
    (ha : a ∈ Z) (helper : a.2.1 ∈ H) (spoke : I.spoke a.1 = true) :
    a.2.2.1 = I.h ∨ a.2.2.2 = I.h := by
  by_contra no
  push Not at no
  obtain ⟨v,_,selection,_,_,increase⟩ := redirect_selected sel ha helper spoke no
  have impossible := maximal (insert (a.1,a.2.1,I.h,v) (Z.erase a)) selection
  omega

/-- Keep a physical resource and its chosen endpoints, changing only its slot. -/
def retag (j : J) (c : Pick (E:=E) (J:=J) (V:=V)) :
    Pick (E:=E) (J:=J) (V:=V) := (c.1,j,c.2.2.1,c.2.2.2)

/-- Exchange two selected resources' slot tags. Their physical identities and
chosen endpoints remain fixed. -/
def swapSlots (a b c : Pick (E:=E) (J:=J) (V:=V)) :=
  if c = a then retag b.2.1 c else if c = b then retag a.2.1 c else c

private lemma swap_resource (c : Pick (E:=E) (J:=J) (V:=V)) :
    (swapSlots a b c).1 = c.1 := by
  unfold swapSlots
  split
  · rfl
  split <;> rfl

private lemma swap_slot_first (hb : b ∈ Z) (different : a.2.1 ≠ b.2.1) :
    slot (Z.image (swapSlots a b)) a.2.1 =
      insert (retag a.2.1 b) ((slot Z a.2.1).erase a) := by
  have ne : b ≠ a := fun eq => different (congrArg (fun x : Pick (E:=E) (J:=J) (V:=V) => x.2.1) eq).symm
  ext c
  constructor
  · intro hc
    obtain ⟨inside,tag⟩ := mem_filter.mp hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp inside
    by_cases da : d = a
    · subst d
      have bad : b.2.1 = a.2.1 := by simpa [swapSlots,retag] using tag
      exact False.elim (different bad.symm)
    by_cases db : d = b
    · subst d
      simp [swapSlots,ne]
    have eq : swapSlots a b d = d := by simp [swapSlots,da,db]
    rw [eq] at tag ⊢
    exact mem_insert_of_mem (mem_erase.mpr ⟨da,mem_filter.mpr ⟨hd,tag⟩⟩)
  intro hc
  rcases mem_insert.mp hc with rfl|old
  · refine mem_filter.mpr ⟨mem_image.mpr ⟨b,hb,?_⟩,rfl⟩
    simp [swapSlots,ne]
  obtain ⟨ca,old⟩ := mem_erase.mp old
  obtain ⟨hc,tag⟩ := mem_filter.mp old
  have cb : c ≠ b := by
    intro eq
    exact different (tag.symm.trans (congrArg (fun x : Pick (E:=E) (J:=J) (V:=V) => x.2.1) eq))
  exact mem_filter.mpr ⟨mem_image.mpr ⟨c,hc,by simp [swapSlots,ca,cb]⟩,tag⟩

private lemma swap_symm (different : a ≠ b) : swapSlots a b = swapSlots b a := by
  funext c
  by_cases ca : c = a
  · subst c
    simp [swapSlots,different]
  by_cases cb : c = b
  · subst c
    simp [swapSlots,different.symm]
  simp [swapSlots,ca,cb]

private lemma swap_slot_second (ha : a ∈ Z) (different : a.2.1 ≠ b.2.1) :
    slot (Z.image (swapSlots a b)) b.2.1 =
      insert (retag b.2.1 a) ((slot Z b.2.1).erase b) := by
  have ne : a ≠ b := fun eq => different (congrArg (fun x : Pick (E:=E) (J:=J) (V:=V) => x.2.1) eq)
  rw [swap_symm ne]
  exact swap_slot_first ha different.symm

private lemma swap_slot_other {j : J} (ja : j ≠ a.2.1) (jb : j ≠ b.2.1) :
    slot (Z.image (swapSlots a b)) j = slot Z j := by
  ext c
  constructor
  · intro hc
    obtain ⟨inside,tag⟩ := mem_filter.mp hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp inside
    by_cases da : d = a
    · subst d
      have bad : b.2.1 = j := by simpa [swapSlots,retag] using tag
      exact False.elim (jb bad.symm)
    by_cases db : d = b
    · subst d
      have bad : a.2.1 = j := by simpa [swapSlots,retag,da] using tag
      exact False.elim (ja bad.symm)
    have eq : swapSlots a b d = d := by simp [swapSlots,da,db]
    rw [eq] at tag ⊢
    exact mem_filter.mpr ⟨hd,tag⟩
  intro hc
  obtain ⟨hc,tag⟩ := mem_filter.mp hc
  have ca : c ≠ a := fun eq => ja (tag.symm.trans
    (congrArg (fun x : Pick (E:=E) (J:=J) (V:=V) => x.2.1) eq))
  have cb : c ≠ b := fun eq => jb (tag.symm.trans
    (congrArg (fun x : Pick (E:=E) (J:=J) (V:=V) => x.2.1) eq))
  exact mem_filter.mpr ⟨mem_image.mpr ⟨c,hc,by simp [swapSlots,ca,cb]⟩,tag⟩

/-- Reassemble two exchanged local trees into the original global Inventory.
The local endpoints must actually be permitted in their destination slots.
Every originally selected physical resource is still used exactly once, and all other
slot restrictions are unchanged. This is a proved interface, not an exchange
assumption added to the intended nonleaf criterion. -/
theorem exchange_selection (sel : Selection I K H Z) (ha : a ∈ Z) (hb : b ∈ Z)
    (different : a.2.1 ≠ b.2.1)
    (legal_a : retag b.2.1 a ∈ I.choices K H)
    (legal_b : retag a.2.1 b ∈ I.choices K H)
    (tree_a : TreeExchange.Tree (I.view H a.2.1)
      (insert (retag a.2.1 b) ((slot Z a.2.1).erase a)))
    (tree_b : TreeExchange.Tree (I.view H b.2.1)
      (insert (retag b.2.1 a) ((slot Z b.2.1).erase b))) :
    Selection I K H (Z.image (swapSlots a b)) ∧
      (Z.image (swapSlots a b)).image Prod.fst = Z.image Prod.fst ∧
      ∀ j, j ≠ a.2.1 → j ≠ b.2.1 →
        slot (Z.image (swapSlots a b)) j = slot Z j := by
  refine ⟨?_,?_,fun _ ja jb => swap_slot_other ja jb⟩
  · apply assemble
    · intro c hc
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
      by_cases da : d = a
      · subst d
        simpa [swapSlots] using legal_a
      by_cases db : d = b
      · subst d
        simpa [swapSlots,da] using legal_b
      simpa [swapSlots,da,db] using sel.legal hd
    · intro c hc d hd same
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
      have eq := sel.injective hx hy ((swap_resource x).symm.trans (same.trans (swap_resource y)))
      exact congrArg (swapSlots a b) eq
    intro j hj
    by_cases ja : j = a.2.1
    · subst j
      rw [swap_slot_first hb different]
      exact tree_a
    by_cases jb : j = b.2.1
    · subst j
      rw [swap_slot_second ha different]
      exact tree_b
    rw [swap_slot_other ja jb]
    exact sel.slot_tree hj
  rw [image_image]
  exact image_congr (fun c _ => swap_resource c)

private lemma swap_terminal_degrees
    (away_a : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h)
    (away_b : b.2.2.1 ≠ I.h ∧ b.2.2.2 ≠ I.h) :
    ∀ j, helperDegree I (Z.image (swapSlots a b)) j = helperDegree I Z j := by
  intro j
  unfold helperDegree
  congr 1
  ext c
  constructor
  · intro hc
    obtain ⟨inside,tag,sp⟩ := mem_filter.mp hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp inside
    by_cases da : d = a
    · subst d
      have bad : a.2.2.1 = I.h ∨ a.2.2.2 = I.h := by simpa [swapSlots,retag] using sp
      exact False.elim (bad.elim away_a.1 away_a.2)
    by_cases db : d = b
    · subst d
      have bad : b.2.2.1 = I.h ∨ b.2.2.2 = I.h := by simpa [swapSlots,retag,da] using sp
      exact False.elim (bad.elim away_b.1 away_b.2)
    have eq : swapSlots a b d = d := by simp [swapSlots,da,db]
    rw [eq] at tag sp ⊢
    exact mem_filter.mpr ⟨hd,tag,sp⟩
  intro hc
  obtain ⟨hc,tag,sp⟩ := mem_filter.mp hc
  have ca : c ≠ a := by
    intro eq
    rw [eq] at sp
    exact sp.elim away_a.1 away_a.2
  have cb : c ≠ b := by
    intro eq
    rw [eq] at sp
    exact sp.elim away_b.1 away_b.2
  exact mem_filter.mpr ⟨mem_image.mpr ⟨c,hc,by simp [swapSlots,ca,cb]⟩,tag,sp⟩

omit [DecidableEq E] [DecidableEq V] [DecidableEq J] in
private lemma retag_roundtrip {c : Pick (E:=E) (J:=J) (V:=V)} {j k : J}
    (tag : c.2.1 = k) : retag k (retag j c) = c :=
  Prod.ext rfl (Prod.ext tag.symm rfl)

omit [DecidableEq E] [DecidableEq V] [DecidableEq J] in
private lemma retag_injective {X : Finset (Pick (E:=E) (J:=J) (V:=V))} {j k : J}
    (tags : ∀ c ∈ X, c.2.1 = k) :
    Set.InjOn (retag j) (X : Set (Pick (E:=E) (J:=J) (V:=V))) := by
  intro c hc d hd eq
  have same := congrArg (retag k) eq
  simpa only [retag_roundtrip (tags c hc),retag_roundtrip (tags d hd)] using same

private lemma map_tree {G G' : Graph (Pick (E:=E) (J:=J) (V:=V)) V}
    {X : Finset (Pick (E:=E) (J:=J) (V:=V))}
    (tree : TreeExchange.Tree G X) (f : Pick (E:=E) (J:=J) (V:=V) → Pick (E:=E) (J:=J) (V:=V))
    (nodes : G'.nodes = G.nodes)
    (active : ∀ c ∈ X, G'.active (f c))
    (left : ∀ c, G'.left (f c) = G.left c)
    (right : ∀ c, G'.right (f c) = G.right c) :
    TreeExchange.Tree G' (X.image f) := by
  refine ⟨nodes.symm ▸ tree.live,?_,?_,?_⟩
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    exact active d hd
  · intro x hx y hy color constant
    apply tree.connected x (nodes ▸ hx) y (nodes ▸ hy) color
    intro c hc _
    have same := constant (f c) (mem_image.mpr ⟨c,hc,rfl⟩) (active c hc)
    simpa only [left c,right c] using same
  intro c hc connected
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
  apply tree.minimal d hd
  intro x hx y hy color constant
  apply connected x (nodes.symm ▸ hx) y (nodes.symm ▸ hy) color
  intro c hc _
  obtain ⟨ne,inside⟩ := mem_erase.mp hc
  obtain ⟨e,he,rfl⟩ := mem_image.mp inside
  have ed : e ≠ d := fun eq => ne (congrArg f eq)
  have same := constant e (mem_erase.mpr ⟨ed,he⟩) (tree.valid e he)
  simpa only [left e,right e] using same

private lemma tree_of_size {G : Graph (Pick (E:=E) (J:=J) (V:=V)) V}
    {X : Finset (Pick (E:=E) (J:=J) (V:=V))}
    (live : G.nodes.Nonempty) (valid : ∀ c ∈ X, G.active c)
    (connected : G.Connected X) (size : X.card + 1 = G.nodes.card) :
    TreeExchange.Tree G X := by
  refine ⟨live,valid,connected,?_⟩
  intro c hc possible
  have lower := G.connected_card_lower (X.erase c) possible
  have erased := card_erase_add_one hc
  omega

/- The right-oriented versions below are the same coloring/cardinality
arguments as the checked leaf interfaces, with the two endpoints interchanged. -/
private lemma attach_leaf_right {G : Graph (Pick (E:=E) (J:=J) (V:=V)) V}
    {X : Finset (Pick (E:=E) (J:=J) (V:=V))} {root : V}
    (tree : TreeExchange.Tree (TreeExchange.deleteVertex G root) X)
    (active : G.active a) (right : G.right a = root) (left : G.left a ≠ root) :
    TreeExchange.Tree G (insert a X) := by
  have root_in : root ∈ G.nodes := right ▸ (G.valid a active).2
  have terminal : G.left a ∈ (TreeExchange.deleteVertex G root).nodes :=
    mem_erase.mpr ⟨left,(G.valid a active).1⟩
  have fresh : a ∉ X := fun ha => (tree.valid a ha).2.2 right
  have connected : G.Connected (insert a X) := by
    intro x hx y hy color constant
    have link : ∀ v ∈ G.nodes, color v = color (G.left a) := by
      intro v hv
      by_cases eq : v = root
      · have edge := constant a (mem_insert_self _ _) active
        simpa only [eq,right] using edge.symm
      apply tree.connected v (mem_erase.mpr ⟨eq,hv⟩) (G.left a) terminal color
      intro c hc act
      exact constant c (mem_insert_of_mem hc) act.1
    exact (link x hx).trans (link y hy).symm
  refine tree_of_size ⟨root,root_in⟩ ?_ connected ?_
  · intro c hc
    rcases mem_insert.mp hc with rfl|old
    · exact active
    exact (tree.valid c old).1
  rw [card_insert_of_notMem fresh]
  have old := tree.card
  have erased := card_erase_add_one root_in
  change X.card + 1 = (G.nodes.erase root).card at old
  omega

private lemma prune_leaf_right {G : Graph (Pick (E:=E) (J:=J) (V:=V)) V}
    {X : Finset (Pick (E:=E) (J:=J) (V:=V))} (tree : TreeExchange.Tree G X)
    (ha : a ∈ X) (root : V) (right : G.right a = root) (left : G.left a ≠ root)
    (only : ∀ c ∈ X.erase a, G.left c ≠ root ∧ G.right c ≠ root) :
    TreeExchange.Tree (TreeExchange.deleteVertex G root) (X.erase a) := by
  have root_in : root ∈ G.nodes := right ▸ (G.valid a (tree.valid a ha)).2
  have terminal : G.left a ∈ G.nodes.erase root :=
    mem_erase.mpr ⟨left,(G.valid a (tree.valid a ha)).1⟩
  have connected : (TreeExchange.deleteVertex G root).Connected (X.erase a) := by
    intro x hx y hy color constant
    let extend := fun v => if v = root then color (G.left a) else color v
    have same := tree.connected x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) extend (by
      intro c hc act
      by_cases eq : c = a
      · subst c
        simp only [extend,right,if_pos rfl,if_neg left]
      have remains := mem_erase.mpr ⟨eq,hc⟩
      have away := only c remains
      have linked := constant c remains ⟨act,away⟩
      simpa only [extend,TreeExchange.deleteVertex,if_neg away.1,if_neg away.2] using linked)
    simpa only [extend,if_neg (mem_erase.mp hx).1,if_neg (mem_erase.mp hy).1] using same
  refine tree_of_size ⟨G.left a,terminal⟩ ?_ connected ?_
  · intro c hc
    exact ⟨tree.valid c (mem_of_mem_erase hc),only c hc⟩
  change (X.erase a).card + 1 = (G.nodes.erase root).card
  have old := tree.card
  have erased_edge := card_erase_add_one ha
  have erased_node := card_erase_add_one root_in
  omega

omit [DecidableEq E] in
private lemma vertices_wide {j : J} {v : V} (hv : v ∈ I.vertices H j) :
    v ∈ insert I.h I.T := by
  unfold Inventory.vertices at hv
  split at hv
  · exact hv
  exact mem_insert_of_mem hv

omit [DecidableEq E] in
private lemma terminal_ends (ha : a ∈ I.choices K H)
    (away : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h) :
    a.2.2.1 ∈ I.T ∧ a.2.2.2 ∈ I.T := by
  have ends := (mem_filter.mp ha).2.2.2.2
  exact ⟨(mem_insert.mp (vertices_wide ends.1)).resolve_left away.1,
    (mem_insert.mp (vertices_wide ends.2)).resolve_left away.2⟩

omit [DecidableEq E] in
private lemma retag_legal (ha : a ∈ I.choices K H) {j : J} (hj : j ∈ K)
    (ends : a.2.2.1 ∈ I.vertices H j ∧ a.2.2.2 ∈ I.vertices H j) :
    retag j a ∈ I.choices K H := by
  have old := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp old.1).1,
    mem_product.mpr ⟨hj,mem_product.mpr ⟨vertices_wide ends.1,vertices_wide ends.2⟩⟩⟩,
    old.2.1,old.2.2.1,old.2.2.2.1,ends⟩

private lemma retag_exchanged_set {X : Finset (Pick (E:=E) (J:=J) (V:=V))} {j k : J}
    (tags : ∀ c ∈ X, c.2.1 = k) (hb : b ∈ X) :
    (insert a ((X.image (retag j)).erase (retag j b))).image (retag k) =
      insert (retag k a) (X.erase b) := by
  have inj := retag_injective (j:=j) tags
  ext c
  constructor
  · intro hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    rcases mem_insert.mp hd with rfl|old
    · exact mem_insert_self _ _
    obtain ⟨different,inside⟩ := mem_erase.mp old
    obtain ⟨e,he,rfl⟩ := mem_image.mp inside
    rw [retag_roundtrip (tags e he)]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => different (congrArg (retag j) eq),he⟩)
  intro hc
  rcases mem_insert.mp hc with rfl|old
  · exact mem_image.mpr ⟨a,mem_insert_self _ _,rfl⟩
  obtain ⟨ne,hc⟩ := mem_erase.mp old
  refine mem_image.mpr ⟨retag j c,mem_insert_of_mem (mem_erase.mpr
    ⟨fun eq => ne (inj hc hb eq),mem_image.mpr ⟨c,hc,rfl⟩⟩),retag_roundtrip (tags c hc)⟩

private lemma exchange_with_avoiding_slot (sel : Selection I K H Z) {j : J}
    (helper : j ∈ H) (leaf : helperDegree I Z j = 1)
    (hb : b ∈ Z) (avoid : b.2.1 ∉ H) :
    ∃ a ∈ Z, a.2.1 = j ∧ (a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h) ∧
      Selection I K H (Z.image (swapSlots a b)) ∧
      (Z.image (swapSlots a b)).image Prod.fst = Z.image Prod.fst ∧
      ∀ k, helperDegree I (Z.image (swapSlots a b)) k = helperDegree I Z k := by
  obtain ⟨a0,unique⟩ := card_eq_one.mp leaf
  have root_spoke : a0 ∈ spokes I Z j := by rw [unique]; exact mem_singleton_self _
  obtain ⟨ha0,tag0,incident⟩ := mem_filter.mp root_spoke
  have legal0 := sel.legal ha0
  have hj : j ∈ K := tag0 ▸ pick_slot legal0
  have different : j ≠ b.2.1 := fun eq => avoid (eq ▸ helper)
  have treeA := sel.slot_tree hj
  have treeB := sel.slot_tree (pick_slot (sel.legal hb))
  have b_in : b ∈ slot Z b.2.1 := mem_filter.mpr ⟨hb,rfl⟩
  have ends_b : b.2.2.1 ∈ I.T ∧ b.2.2.2 ∈ I.T := by
    simpa [Inventory.view,Inventory.vertices,avoid] using (treeB.valid b b_in).2
  have away_b : b.2.2.1 ≠ I.h ∧ b.2.2.2 ≠ I.h :=
    ⟨fun eq => I.free (eq ▸ ends_b.1),fun eq => I.free (eq ▸ ends_b.2)⟩
  let G := I.view H j
  let D := TreeExchange.deleteVertex G I.h
  let X := (slot Z b.2.1).image (retag j)
  have nodes : D.nodes = (I.view H b.2.1).nodes := by
    simp [D,G,TreeExchange.deleteVertex,Inventory.view,Inventory.vertices,helper,avoid,I.free]
  have mapped : TreeExchange.Tree D X := by
    apply map_tree treeB (retag j) nodes
    · intro c hc
      have ends : c.2.2.1 ∈ I.T ∧ c.2.2.2 ∈ I.T := by
        simpa [Inventory.view,Inventory.vertices,avoid] using (treeB.valid c hc).2
      refine ⟨⟨rfl,?_,?_⟩,?_,?_⟩
      · change c.2.2.1 ∈ I.vertices H j
        simp [Inventory.vertices,helper,ends.1]
      · change c.2.2.2 ∈ I.vertices H j
        simp [Inventory.vertices,helper,ends.2]
      · exact fun eq => I.free (eq ▸ ends.1)
      exact fun eq => I.free (eq ▸ ends.2)
    · intro c; rfl
    intro c; rfl
  have a0_in : a0 ∈ slot Z j := mem_filter.mpr ⟨ha0,tag0⟩
  have act0 : G.active a0 := treeA.valid a0 a0_in
  have unequal0 := (mem_filter.mp legal0).2.1
  have auxiliary : TreeExchange.Tree G (insert a0 X) := by
    rcases incident with left|right
    · exact TreeExchange.attach_leaf mapped act0 left
        (fun right => unequal0 (left.trans right.symm))
    exact attach_leaf_right mapped act0 right
      (fun left => unequal0 (left.trans right.symm))
  have notX : a0 ∉ X := by
    intro hx
    exact incident.elim (mapped.valid a0 hx).2.1 (mapped.valid a0 hx).2.2
  have bX : retag j b ∈ X := mem_image.mpr ⟨b,b_in,rfl⟩
  have fresh : retag j b ∉ slot Z j := by
    intro bad
    have eq := sel.injective (mem_filter.mp bad).1 hb rfl
    exact different (congrArg (fun c : Pick (E:=E) (J:=J) (V:=V) => c.2.1) eq)
  obtain ⟨a,ha,out,changedA,changedAux⟩ := TreeExchange.simultaneous_exchange treeA auxiliary
    (mem_insert_of_mem bX) fresh
  have haZ := (mem_filter.mp ha).1
  have taga := (mem_filter.mp ha).2
  have a_ne : a ≠ a0 := fun eq => out (eq ▸ mem_insert_self a0 X)
  have away_a : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h := by
    have no (sp : a.2.2.1 = I.h ∨ a.2.2.2 = I.h) : False := by
      have hit : a ∈ spokes I Z j := mem_filter.mpr ⟨haZ,taga,sp⟩
      have eq : a = a0 := by simpa only [unique,mem_singleton] using hit
      exact a_ne eq
    exact ⟨fun eq => no (Or.inl eq),fun eq => no (Or.inr eq)⟩
  have b0 : retag j b ≠ a0 := by
    intro eq
    have sp : b.2.2.1 = I.h ∨ b.2.2.2 = I.h := by
      simpa only [← eq,retag] using incident
    exact sp.elim away_b.1 away_b.2
  have keep0 : a0 ∈ insert a ((insert a0 X).erase (retag j b)) :=
    mem_insert_of_mem (mem_erase.mpr ⟨b0.symm,mem_insert_self _ _⟩)
  have only : ∀ c ∈ (insert a ((insert a0 X).erase (retag j b))).erase a0,
      G.left c ≠ I.h ∧ G.right c ≠ I.h := by
    intro c hc
    obtain ⟨not0,inside⟩ := mem_erase.mp hc
    rcases mem_insert.mp inside with rfl|old
    · exact away_a
    have inX := (mem_insert.mp (mem_of_mem_erase old)).resolve_left not0
    exact (mapped.valid c inX).2
  have pruned : TreeExchange.Tree D
      ((insert a ((insert a0 X).erase (retag j b))).erase a0) := by
    rcases incident with left|right
    · exact changedAux.prune_leaf keep0 I.h left
        (fun right => unequal0 (left.trans right.symm)) only
    exact prune_leaf_right changedAux keep0 I.h right
      (fun left => unequal0 (left.trans right.symm)) only
  have prune_set : (insert a ((insert a0 X).erase (retag j b))).erase a0 =
      insert a (X.erase (retag j b)) := by
    ext c
    by_cases eq : c = a0
    · subst c
      simp [a_ne.symm,notX]
    simp only [mem_erase,mem_insert,eq,false_or]
    tauto
  rw [prune_set] at pruned
  have returned : TreeExchange.Tree (I.view H b.2.1)
      ((insert a (X.erase (retag j b))).image (retag b.2.1)) := by
    apply map_tree pruned (retag b.2.1) nodes.symm
    · intro c hc
      have act := pruned.valid c hc
      have ends : c.2.2.1 ∈ I.T ∧ c.2.2.2 ∈ I.T :=
        ⟨(mem_insert.mp (vertices_wide act.1.2.1)).resolve_left act.2.1,
          (mem_insert.mp (vertices_wide act.1.2.2)).resolve_left act.2.2⟩
      refine ⟨rfl,?_⟩
      simpa [Inventory.vertices,avoid,retag] using ends
    · intro c; rfl
    intro c; rfl
  have sets := retag_exchanged_set (a:=a) (j:=j)
    (fun c hc => (mem_filter.mp hc).2) b_in
  change (insert a (X.erase (retag j b))).image (retag b.2.1) = _ at sets
  rw [sets] at returned
  have ends_a := terminal_ends (sel.legal haZ) away_a
  have legal_a : retag b.2.1 a ∈ I.choices K H :=
    retag_legal (sel.legal haZ) (pick_slot (sel.legal hb)) (by
      simpa [Inventory.vertices,avoid] using ends_a)
  have legal_b : retag a.2.1 b ∈ I.choices K H :=
    retag_legal (sel.legal hb) (pick_slot (sel.legal haZ)) (by
      simp [Inventory.vertices,taga,helper,ends_b.1,ends_b.2])
  have exchanged := exchange_selection sel haZ hb (by simpa only [taga] using different)
    legal_a legal_b (by simpa only [taga] using changedA) returned
  exact ⟨a,haZ,taga,away_a,exchanged.1,exchanged.2.1,swap_terminal_degrees away_a away_b⟩

/-- A helper-capable resource used in a helper-free slot can be moved into
a leaf-helper slot and redirected toward the helper. The construction uses
that leaf's existing spoke as a temporary common edge for simultaneous tree
exchange; it introduces no new resource. Global helper degree rises by one. -/
theorem redirect_from_avoiding_slot (sel : Selection I K H Z) {j : J}
    (helper : j ∈ H) (leaf : helperDegree I Z j = 1)
    (hb : b ∈ Z) (avoid : b.2.1 ∉ H) (spoke : I.spoke b.1 = true) :
    ∃ Q, Selection I K H Q ∧ Q.image Prod.fst = Z.image Prod.fst ∧
      totalHelperDegree I H Q = totalHelperDegree I H Z + 1 := by
  obtain ⟨a,ha,tag,_,selection,resources,degrees⟩ := exchange_with_avoiding_slot sel helper leaf hb avoid
  have different : b ≠ a := by
    intro eq
    exact avoid (by simpa only [eq,tag] using helper)
  have new_in : retag a.2.1 b ∈ Z.image (swapSlots a b) :=
    mem_image.mpr ⟨b,hb,by simp [swapSlots,different]⟩
  have old_ends := (mem_filter.mp (sel.legal hb)).2.2.2.2
  have ends : b.2.2.1 ∈ I.T ∧ b.2.2.2 ∈ I.T := by
    simpa [Inventory.vertices,avoid] using old_ends
  have away : (retag a.2.1 b).2.2.1 ≠ I.h ∧ (retag a.2.1 b).2.2.2 ≠ I.h :=
    ⟨fun eq => I.free (eq ▸ ends.1),fun eq => I.free (eq ▸ ends.2)⟩
  obtain ⟨v,_,newSelection,newResources,_,increase⟩ := redirect_selected selection new_in
    (by simpa only [retag,tag] using helper) spoke away
  refine ⟨_,newSelection,newResources.trans resources,?_⟩
  have total : totalHelperDegree I H (Z.image (swapSlots a b)) = totalHelperDegree I H Z :=
    sum_congr rfl (fun k _ => degrees k)
  exact increase.trans (congrArg (fun n => n + 1) total)

/-- If a maximal-degree packing still has a helper leaf, every selected
helper-capable resource lies in a helper slot and is already a spoke. This
includes the helper-free transfer case with no fresh-resource assumption. -/
theorem maximal_used_helper_resources_are_spokes (sel : Selection I K H Z)
    (maximal : ∀ Q, Selection I K H Q → totalHelperDegree I H Q ≤ totalHelperDegree I H Z)
    {j : J} (helper : j ∈ H) (leaf : helperDegree I Z j = 1)
    (ha : a ∈ Z) (spoke : I.spoke a.1 = true) :
    a.2.1 ∈ H ∧ (a.2.2.1 = I.h ∨ a.2.2.2 = I.h) := by
  by_cases use : a.2.1 ∈ H
  · exact ⟨use,maximal_helper_resources_are_spokes sel maximal ha use spoke⟩
  obtain ⟨Q,selection,_,increase⟩ := redirect_from_avoiding_slot sel helper leaf ha use spoke
  have impossible := maximal Q selection
  omega

end
end Extensions.NonleafTransfers
