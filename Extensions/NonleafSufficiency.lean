import Extensions.NonleafTransfers

/-! Actual nonleaf packing sufficiency, continuing the checked Inventory
resource-transfer interfaces without changing their source. -/
namespace Extensions.NonleafSufficiency
open Finset Choice NonleafPacking NonleafTransfers
noncomputable section

section Components
variable {A V : Type*} [DecidableEq A] [DecidableEq V]
  {G : Graph A V} {T X Y : Finset A} {a b : A} {root target u v : V}

omit [DecidableEq A] [DecidableEq V] in
private lemma link_mono (sub : X ⊆ Y) (h : G.Linked X u v) : G.Linked Y u v :=
  fun f hf => h f (fun c hc act => hf c (sub hc) act)

omit [DecidableEq A] [DecidableEq V] in
private lemma link_symm (h : G.Linked X u v) : G.Linked X v u :=
  fun f hf => (h f hf).symm

omit [DecidableEq A] [DecidableEq V] in
private lemma link_trans {w : V} (h : G.Linked X u v) (k : G.Linked X v w) :
    G.Linked X u w := fun f hf => (h f hf).trans (k f hf)

omit [DecidableEq A] [DecidableEq V] in
private lemma link_edge (ha : a ∈ X) (active : G.active a) :
    G.Linked X (G.left a) (G.right a) := fun _ hf => hf a ha active

omit [DecidableEq A] [DecidableEq V] in
private lemma spoke_link (ha : a ∈ X) (active : G.active a)
    (ends : (G.left a = root ∧ G.right a = u) ∨
      (G.right a = root ∧ G.left a = u)) : G.Linked X root u := by
  rcases ends with ⟨left,right⟩|⟨right,left⟩
  · simpa only [left,right] using link_edge ha active
  simpa only [left,right] using link_symm (link_edge ha active)

omit [DecidableEq V] in
private lemma spoke_unlinked (tree : TreeExchange.Tree G T) (ha : a ∈ T)
    (ends : (G.left a = root ∧ G.right a = u) ∨
      (G.right a = root ∧ G.left a = u)) : ¬G.Linked (T.erase a) root u := by
  intro link
  apply tree.ends_unlinked ha
  rcases ends with ⟨left,right⟩|⟨right,left⟩
  · simpa only [left,right] using link
  simpa only [left,right] using link_symm link

omit [DecidableEq V] in
private lemma neighbor (tree : TreeExchange.Tree G T) (ha : a ∈ T)
    (spoke : G.left a = root ∨ G.right a = root) :
    ∃ u, u ∈ G.nodes ∧ u ≠ root ∧
      ((G.left a = root ∧ G.right a = u) ∨
        (G.right a = root ∧ G.left a = u)) := by
  have different : G.left a ≠ G.right a := by
    intro same
    apply tree.ends_unlinked ha
    intro f _
    rw [same]
  rcases spoke with left|right
  · exact ⟨G.right a,(G.valid a (tree.valid a ha)).2,
      fun eq => different (left.trans eq.symm),Or.inl ⟨left,rfl⟩⟩
  exact ⟨G.left a,(G.valid a (tree.valid a ha)).1,
    fun eq => different (eq.trans right.symm),Or.inr ⟨right,rfl⟩⟩

omit [DecidableEq A] [DecidableEq V] in
private lemma link_of_block_eq {x y : V} (hy : y ∈ G.nodes)
    (eq : G.block X x = G.block X y) : G.Linked X x y :=
  (G.mem_block.mp (eq.symm ▸ G.own (X:=X) hy)).2

/- Deleting two different root spokes leaves exactly three components.
If both deletions disconnected the same target from the root, the root,
the two opposite endpoints and the target would occupy four components. -/
private lemma root_spokes_not_both_critical (tree : TreeExchange.Tree G T)
    (ha : a ∈ T) (hb : b ∈ T) (different : a ≠ b)
    (sa : G.left a = root ∨ G.right a = root)
    (sb : G.left b = root ∨ G.right b = root) (target_in : target ∈ G.nodes) :
    G.Linked (T.erase a) root target ∨ G.Linked (T.erase b) root target := by
  by_contra no
  push Not at no
  obtain ⟨u,hu,_,ends_a⟩ := neighbor tree ha sa
  obtain ⟨v,hv,_,ends_b⟩ := neighbor tree hb sb
  have root_in : root ∈ G.nodes := by
    rcases sa with left|right
    · exact left ▸ (G.valid a (tree.valid a ha)).1
    exact right ▸ (G.valid a (tree.valid a ha)).2
  let F := (T.erase a).erase b
  have fa : F ⊆ T.erase a := erase_subset _ _
  have fb : F ⊆ T.erase b := by
    intro c hc
    obtain ⟨cb,old⟩ := mem_erase.mp hc
    exact mem_erase.mpr ⟨cb,mem_of_mem_erase old⟩
  have count : G.count F = 3 := by
    have forest := tree.count_add_card (fa.trans (erase_subset a T))
    have size := tree.card
    have first := card_erase_add_one ha
    have second := card_erase_add_one (mem_erase.mpr ⟨different.symm,hb⟩ : b ∈ T.erase a)
    change F.card + 1 = (T.erase a).card at second
    omega
  have root_u : G.Linked (T.erase b) root u :=
    spoke_link (mem_erase.mpr ⟨different,ha⟩) (tree.valid a ha) ends_a
  have root_v : G.Linked (T.erase a) root v :=
    spoke_link (mem_erase.mpr ⟨different.symm,hb⟩) (tree.valid b hb) ends_b
  have ru : G.block F root ≠ G.block F u := by
    intro eq
    exact spoke_unlinked tree ha ends_a (link_mono fa (link_of_block_eq hu eq))
  have rv : G.block F root ≠ G.block F v := by
    intro eq
    exact spoke_unlinked tree hb ends_b (link_mono fb (link_of_block_eq hv eq))
  have rt : G.block F root ≠ G.block F target := by
    intro eq
    exact no.1 (link_mono fa (link_of_block_eq target_in eq))
  have uv : G.block F u ≠ G.block F v := by
    intro eq
    exact spoke_unlinked tree ha ends_a
      (link_trans root_v (link_symm (link_mono fa (link_of_block_eq hv eq))))
  have ut : G.block F u ≠ G.block F target := by
    intro eq
    exact no.2 (link_trans root_u (link_mono fb (link_of_block_eq target_in eq)))
  have vt : G.block F v ≠ G.block F target := by
    intro eq
    exact no.1 (link_trans root_v (link_mono fa (link_of_block_eq target_in eq)))
  let C : Finset (Finset V) := {G.block F root,G.block F u,G.block F v,G.block F target}
  have four : C.card = 4 := by simp [C,ru,rv,rt,uv,ut,vt]
  have sub : C ⊆ G.classes F := by
    intro B hB
    simp only [C,mem_insert,mem_singleton] at hB
    rcases hB with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨root,root_in,rfl⟩
    · exact mem_image.mpr ⟨u,hu,rfl⟩
    · exact mem_image.mpr ⟨v,hv,rfl⟩
    exact mem_image.mpr ⟨target,target_in,rfl⟩
  have bound := card_le_card sub
  change C.card ≤ G.count F at bound
  omega

end Components

section Inventory
variable {E V J : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq J]
variable {I : Inventory E V} {K H : Finset J}
  {Z : Finset (Pick (E:=E) (J:=J) (V:=V))}
  {a b : Pick (E:=E) (J:=J) (V:=V)}

/- These private graph/slot transport helpers are reused verbatim from the
frozen NonleafTransfers source. They are audited again with this module. -/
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


private lemma good_spoke (sel : Selection I K H Z) {k : J} (helper : k ∈ H)
    (degree : 2 ≤ helperDegree I Z k) {t : V} (terminal : t ∈ I.T) :
    ∃ b ∈ spokes I Z k, (I.view H k).Linked ((slot Z k).erase b) I.h t := by
  obtain ⟨a,ha,b,hb,different⟩ := one_lt_card.mp
    (show 1 < (spokes I Z k).card by change 1 < helperDegree I Z k; omega)
  obtain ⟨haZ,taga,sa⟩ := mem_filter.mp ha
  obtain ⟨hbZ,tagb,sb⟩ := mem_filter.mp hb
  have tree := sel.slot_tree (taga ▸ pick_slot (sel.legal haZ))
  have target_in : t ∈ (I.view H k).nodes := by
    simp [Inventory.view,Inventory.vertices,helper,terminal]
  have either := root_spokes_not_both_critical tree
    (mem_filter.mpr ⟨haZ,taga⟩) (mem_filter.mpr ⟨hbZ,tagb⟩) different sa sb target_in
  exact either.elim (fun h => ⟨a,ha,h⟩) (fun h => ⟨b,hb,h⟩)

private lemma helper_exchange (sel : Selection I K H Z) {j k : J}
    (helper : j ∈ H) (other_helper : k ∈ H) (leaf : helperDegree I Z j = 1)
    (degree : 2 ≤ helperDegree I Z k) :
    ∃ a ∈ Z, ∃ b ∈ Z, a.2.1 = j ∧ b.2.1 = k ∧
      (a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h) ∧
      (b.2.2.1 = I.h ∨ b.2.2.2 = I.h) ∧
      Selection I K H (Z.image (swapSlots a b)) ∧
      (Z.image (swapSlots a b)).image Prod.fst = Z.image Prod.fst := by
  obtain ⟨a0,unique⟩ := card_eq_one.mp leaf
  have a0spoke : a0 ∈ spokes I Z j := by rw [unique]; exact mem_singleton_self _
  obtain ⟨ha0,tag0,incident0⟩ := mem_filter.mp a0spoke
  have hj := tag0 ▸ pick_slot (sel.legal ha0)
  have treeA := sel.slot_tree hj
  have local0 : a0 ∈ slot Z j := mem_filter.mpr ⟨ha0,tag0⟩
  obtain ⟨t,ht,away_t,ends0⟩ := neighbor treeA local0 incident0
  have terminal : t ∈ I.T :=
    (mem_insert.mp (vertices_wide ht)).resolve_left away_t
  obtain ⟨b,hb,link⟩ := good_spoke sel other_helper degree terminal
  obtain ⟨hbZ,tagb,incident_b⟩ := mem_filter.mp hb
  have hk := tagb ▸ pick_slot (sel.legal hbZ)
  have treeB := sel.slot_tree hk
  have local_b : b ∈ slot Z k := mem_filter.mpr ⟨hbZ,tagb⟩
  have different : j ≠ k := by
    intro eq
    have one : helperDegree I Z j = 1 := by
      change (spokes I Z j).card = 1
      rw [unique]
      simp
    rw [← eq] at degree
    omega
  let G := I.view H j
  let X := (slot Z k).image (retag j)
  have nodes : G.nodes = (I.view H k).nodes := by
    simp [G,Inventory.view,Inventory.vertices,helper,other_helper]
  have active {c : Pick (E:=E) (J:=J) (V:=V)}
      (act : (I.view H k).active c) : G.active (retag j c) := by
    refine ⟨rfl,?_⟩
    simpa [G,Inventory.view,Inventory.vertices,helper,other_helper,retag] using act.2
  have mapped : TreeExchange.Tree G X := by
    apply map_tree treeB (retag j) nodes (fun c hc => active (treeB.valid c hc))
    · intro c; rfl
    intro c; rfl
  have tags : ∀ c ∈ slot Z k, c.2.1 = k := fun _ hc => (mem_filter.mp hc).2
  have mapped_link : G.Linked (X.erase (retag j b)) I.h t := by
    intro color constant
    apply link color
    intro c hc act
    have inside := mem_of_mem_erase hc
    have ne : retag j c ≠ retag j b := fun eq =>
      (mem_erase.mp hc).1 (retag_injective tags inside local_b eq)
    exact constant (retag j c) (mem_erase.mpr
      ⟨ne,mem_image.mpr ⟨c,inside,rfl⟩⟩) (active act)
  have fresh : retag j b ∉ slot Z j := by
    intro bad
    have eq := sel.injective (mem_filter.mp bad).1 hbZ rfl
    have tags_eq : j = b.2.1 := congrArg (fun c : Pick (E:=E) (J:=J) (V:=V) => c.2.1) eq
    exact different (tags_eq.trans tagb)
  obtain ⟨a,ha,out,changedA,changedB⟩ := TreeExchange.simultaneous_exchange treeA mapped
    (mem_image.mpr ⟨b,local_b,rfl⟩) fresh
  obtain ⟨haZ,taga⟩ := mem_filter.mp ha
  have a_ne : a ≠ a0 := by
    intro eq
    have ends_a : (G.left a = I.h ∧ G.right a = t) ∨
        (G.right a = I.h ∧ G.left a = t) := by simpa only [eq] using ends0
    apply spoke_unlinked changedB (mem_insert_self _ _) ends_a
    apply link_mono (Y:=(insert a (X.erase (retag j b))).erase a) ?_ mapped_link
    intro c hc
    refine mem_erase.mpr ⟨?_,mem_insert_of_mem hc⟩
    intro same
    exact out (same ▸ mem_of_mem_erase hc)
  have away_a : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h := by
    have no (sp : a.2.2.1 = I.h ∨ a.2.2.2 = I.h) : False := by
      have hit : a ∈ spokes I Z j := mem_filter.mpr ⟨haZ,taga,sp⟩
      exact a_ne (by simpa only [unique,mem_singleton] using hit)
    exact ⟨fun eq => no (Or.inl eq),fun eq => no (Or.inr eq)⟩
  have returned : TreeExchange.Tree (I.view H k)
      ((insert a (X.erase (retag j b))).image (retag k)) := by
    apply map_tree changedB (retag k) nodes.symm
    · intro c hc
      refine ⟨rfl,?_⟩
      simpa [G,Inventory.view,Inventory.vertices,helper,other_helper,retag]
        using (changedB.valid c hc).2
    · intro c; rfl
    intro c; rfl
  have sets := retag_exchanged_set (a:=a) (j:=j) tags local_b
  change (insert a (X.erase (retag j b))).image (retag k) = _ at sets
  rw [sets] at returned
  have legal_a : retag b.2.1 a ∈ I.choices K H :=
    retag_legal (sel.legal haZ) (pick_slot (sel.legal hbZ)) (by
      simpa [Inventory.vertices,taga,tagb,helper,other_helper]
        using (mem_filter.mp (sel.legal haZ)).2.2.2.2)
  have legal_b : retag a.2.1 b ∈ I.choices K H :=
    retag_legal (sel.legal hbZ) (pick_slot (sel.legal haZ)) (by
      simpa [Inventory.vertices,taga,tagb,helper,other_helper]
        using (mem_filter.mp (sel.legal hbZ)).2.2.2.2)
  have exchanged := exchange_selection sel haZ hbZ (by simpa only [taga,tagb] using different)
    legal_a legal_b (by simpa only [taga] using changedA)
    (by simpa only [tagb] using returned)
  exact ⟨a,haZ,b,hbZ,taga,tagb,away_a,incident_b,exchanged.1,exchanged.2.1⟩

private lemma swapped_spokes (hb : b ∈ Z) (different : a.2.1 ≠ b.2.1)
    (away : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h)
    (incident : b.2.2.1 = I.h ∨ b.2.2.2 = I.h) :
    ∀ m, spokes I (Z.image (swapSlots a b)) m =
      if m = a.2.1 then insert (retag a.2.1 b) (spokes I Z m)
      else (spokes I Z m).erase b := by
  have ba : b ≠ a := fun eq => different
    (congrArg (fun c : Pick (E:=E) (J:=J) (V:=V) => c.2.1) eq).symm
  intro m
  by_cases ma : m = a.2.1
  · subst m
    rw [if_pos rfl]
    ext c
    constructor
    · intro hc
      obtain ⟨inside,tag,sp⟩ := mem_filter.mp hc
      obtain ⟨d,hd,rfl⟩ := mem_image.mp inside
      by_cases da : d = a
      · subst d
        have bad : a.2.2.1 = I.h ∨ a.2.2.2 = I.h := by simpa [swapSlots,retag] using sp
        exact False.elim (bad.elim away.1 away.2)
      by_cases db : d = b
      · subst d
        simp [swapSlots,ba]
      have fixed : swapSlots a b d = d := by simp [swapSlots,da,db]
      rw [fixed] at tag sp ⊢
      exact mem_insert_of_mem (mem_filter.mpr ⟨hd,tag,sp⟩)
    intro hc
    rcases mem_insert.mp hc with rfl|old
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨b,hb,by simp [swapSlots,ba]⟩,rfl,incident⟩
    obtain ⟨hc,tag,sp⟩ := mem_filter.mp old
    have ca : c ≠ a := by
      intro eq
      rw [eq] at sp
      exact sp.elim away.1 away.2
    have cb : c ≠ b := fun eq => different
      (tag.symm.trans (congrArg (fun c : Pick (E:=E) (J:=J) (V:=V) => c.2.1) eq))
    exact mem_filter.mpr ⟨mem_image.mpr ⟨c,hc,by simp [swapSlots,ca,cb]⟩,tag,sp⟩
  rw [if_neg ma]
  ext c
  constructor
  · intro hc
    obtain ⟨inside,tag,sp⟩ := mem_filter.mp hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp inside
    by_cases da : d = a
    · subst d
      have bad : a.2.2.1 = I.h ∨ a.2.2.2 = I.h := by simpa [swapSlots,retag] using sp
      exact False.elim (bad.elim away.1 away.2)
    by_cases db : d = b
    · subst d
      have bad : a.2.1 = m := by simpa [swapSlots,retag,ba] using tag
      exact False.elim (ma bad.symm)
    have fixed : swapSlots a b d = d := by simp [swapSlots,da,db]
    rw [fixed] at tag sp ⊢
    exact mem_erase.mpr ⟨db,mem_filter.mpr ⟨hd,tag,sp⟩⟩
  intro hc
  obtain ⟨cb,old⟩ := mem_erase.mp hc
  obtain ⟨hc,tag,sp⟩ := mem_filter.mp old
  have ca : c ≠ a := by
    intro eq
    rw [eq] at sp
    exact sp.elim away.1 away.2
  exact mem_filter.mpr ⟨mem_image.mpr ⟨c,hc,by simp [swapSlots,ca,cb]⟩,tag,sp⟩

private lemma spoke_degree_transfer (sel : Selection I K H Z) (hb : b ∈ Z)
    (different : a.2.1 ≠ b.2.1) (away : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h)
    (incident : b.2.2.1 = I.h ∨ b.2.2.2 = I.h) :
    helperDegree I (Z.image (swapSlots a b)) a.2.1 = helperDegree I Z a.2.1 + 1 ∧
      helperDegree I (Z.image (swapSlots a b)) b.2.1 + 1 = helperDegree I Z b.2.1 ∧
      ∀ m, m ≠ a.2.1 → m ≠ b.2.1 →
        helperDegree I (Z.image (swapSlots a b)) m = helperDegree I Z m := by
  have sets := swapped_spokes hb different away incident
  have fresh : retag a.2.1 b ∉ spokes I Z a.2.1 := by
    intro hc
    have eq := sel.injective (mem_filter.mp hc).1 hb rfl
    have tags_eq := congrArg (fun c : Pick (E:=E) (J:=J) (V:=V) => c.2.1) eq
    exact different tags_eq
  refine ⟨?_,?_,?_⟩
  · change (spokes I (Z.image (swapSlots a b)) a.2.1).card = _
    rw [sets,if_pos rfl,card_insert_of_notMem fresh]
    rfl
  · change (spokes I (Z.image (swapSlots a b)) b.2.1).card + 1 = _
    rw [sets,if_neg different.symm]
    exact card_erase_add_one (mem_filter.mpr ⟨hb,rfl,incident⟩)
  intro m ma mb
  have out : b ∉ spokes I Z m := fun hc => mb (mem_filter.mp hc).2.1.symm
  change (spokes I (Z.image (swapSlots a b)) m).card = _
  rw [sets,if_neg ma,erase_eq_of_notMem out]
  rfl

/-- A leaf helper and another helper slot of degree at least three allow an
actual legal resource-preserving exchange. Total helper degree is unchanged,
and the number of helper leaves decreases by exactly one. -/
theorem eliminate_leaf_with_high_degree (sel : Selection I K H Z) {j k : J}
    (helper : j ∈ H) (other_helper : k ∈ H) (leaf : helperDegree I Z j = 1)
    (high : 3 ≤ helperDegree I Z k) :
    ∃ Q, Selection I K H Q ∧ Q.image Prod.fst = Z.image Prod.fst ∧
      totalHelperDegree I H Q = totalHelperDegree I H Z ∧
      (helperLeaves I H Q).card + 1 = (helperLeaves I H Z).card := by
  obtain ⟨a,ha,b,hb,taga,tagb,away,incident,selection,resources⟩ :=
    helper_exchange sel helper other_helper leaf (show 2 ≤ helperDegree I Z k by omega)
  have different : a.2.1 ≠ b.2.1 := by
    intro eq
    have jk : j = k := taga.symm.trans (eq.trans tagb)
    rw [← jk] at high
    omega
  let Q := Z.image (swapSlots a b)
  obtain ⟨gain,loss,others⟩ := spoke_degree_transfer sel hb different away incident
  change helperDegree I Q a.2.1 = helperDegree I Z a.2.1 + 1 at gain
  change helperDegree I Q b.2.1 + 1 = helperDegree I Z b.2.1 at loss
  have hj : a.2.1 ∈ H := taga.symm ▸ helper
  have hk : b.2.1 ∈ H := tagb.symm ▸ other_helper
  have hk' : b.2.1 ∈ H.erase a.2.1 := mem_erase.mpr ⟨different.symm,hk⟩
  have one : helperDegree I Z a.2.1 = 1 := by simpa only [taga] using leaf
  have three : 3 ≤ helperDegree I Z b.2.1 := by simpa only [tagb] using high
  have remaining : (∑ m ∈ (H.erase a.2.1).erase b.2.1, helperDegree I Q m) =
      ∑ m ∈ (H.erase a.2.1).erase b.2.1, helperDegree I Z m := by
    apply sum_congr rfl
    intro m hm
    exact others m (mem_erase.mp (mem_erase.mp hm).2).1 (mem_erase.mp hm).1
  have total : totalHelperDegree I H Q = totalHelperDegree I H Z := by
    have qa := sum_erase_add H (helperDegree I Q) hj
    have za := sum_erase_add H (helperDegree I Z) hj
    have qb := sum_erase_add (H.erase a.2.1) (helperDegree I Q) hk'
    have zb := sum_erase_add (H.erase a.2.1) (helperDegree I Z) hk'
    change (∑ m ∈ H, helperDegree I Q m) = ∑ m ∈ H, helperDegree I Z m
    omega
  have leafsets : helperLeaves I H Q = (helperLeaves I H Z).erase a.2.1 := by
    ext m
    simp only [helperLeaves,mem_filter,mem_erase]
    by_cases ma : m = a.2.1
    · subst m
      constructor
      · rintro ⟨_,bad⟩
        change helperDegree I Q a.2.1 = 1 at bad
        omega
      rintro ⟨bad,_⟩
      exact False.elim (bad rfl)
    by_cases mb : m = b.2.1
    · subst m
      constructor
      · rintro ⟨_,bad⟩
        change helperDegree I Q b.2.1 = 1 at bad
        omega
      rintro ⟨_,_,bad⟩
      omega
    have same := others m ma mb
    constructor
    · rintro ⟨hm,hm1⟩
      exact ⟨ma,hm,same.symm.trans hm1⟩
    rintro ⟨_,hm,hm1⟩
    exact ⟨hm,same.trans hm1⟩
  refine ⟨Q,selection,resources,total,?_⟩
  rw [leafsets]
  exact card_erase_add_one (mem_filter.mpr ⟨hj,one⟩)

private lemma leaf_degrees_le_two (sel : Selection I K H Z)
    (least : ∀ Q, Selection I K H Q → totalHelperDegree I H Q = totalHelperDegree I H Z →
      (helperLeaves I H Z).card ≤ (helperLeaves I H Q).card)
    {j : J} (helper : j ∈ H) (leaf : helperDegree I Z j = 1) :
    ∀ k ∈ H, helperDegree I Z k ≤ 2 := by
  intro k hk
  by_contra bad
  have high : 3 ≤ helperDegree I Z k := by omega
  obtain ⟨Q,selection,_,total,smaller⟩ := eliminate_leaf_with_high_degree sel helper hk leaf high
  have impossible := least Q selection total
  omega

private lemma leaf_total_bound (sel : Selection I K H Z)
    (least : ∀ Q, Selection I K H Q → totalHelperDegree I H Q = totalHelperDegree I H Z →
      (helperLeaves I H Z).card ≤ (helperLeaves I H Q).card)
    {j : J} (helper : j ∈ H) (leaf : helperDegree I Z j = 1) :
    totalHelperDegree I H Z < 2 * H.card := by
  have upper := leaf_degrees_le_two sel least helper leaf
  have rest := sum_le_sum (s:=H.erase j)
    (fun k hk => upper k (mem_of_mem_erase hk))
  have count : (∑ _k ∈ H.erase j, (2 : ℕ)) = 2 * (H.erase j).card := by
    simp [Nat.mul_comm]
  rw [count] at rest
  have split := sum_erase_add H (helperDegree I Z) helper
  have size := card_erase_add_one helper
  change (∑ k ∈ H, helperDegree I Z k) < 2 * H.card
  omega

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

private lemma replace_degree_gain (fresh : b ∉ Z)
    (tag : b.2.1 = a.2.1)
    (away : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h)
    (incident : b.2.2.1 = I.h ∨ b.2.2.2 = I.h) :
    ∀ j, helperDegree I (insert b (Z.erase a)) j =
      helperDegree I Z j + if j = a.2.1 then 1 else 0 := by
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

private lemma replace_fresh_selection (sel : Selection I K H Z)
    (legal_b : b ∈ I.choices K H) (unused : b.1 ∉ Z.image Prod.fst)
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
      exact False.elim (unused (mem_image.mpr ⟨d,mem_of_mem_erase oldd,same.symm⟩))
    rcases mem_insert.mp hd with rfl|oldd
    · exact False.elim (unused (mem_image.mpr ⟨c,mem_of_mem_erase oldc,same⟩))
    exact sel.injective (mem_of_mem_erase oldc) (mem_of_mem_erase oldd) same
  intro j hj
  by_cases eq : j = a.2.1
  · subst j
    rw [replaced_slot_same tag]
    exact tree
  rw [replaced_slot_other tag eq]
  exact sel.slot_tree hj

private lemma replace_spoke_degrees (ha : a ∈ Z) (fresh : b ∉ Z)
    (tag : b.2.1 = a.2.1)
    (old_incident : a.2.2.1 = I.h ∨ a.2.2.2 = I.h)
    (new_incident : b.2.2.1 = I.h ∨ b.2.2.2 = I.h) :
    ∀ j, helperDegree I (insert b (Z.erase a)) j = helperDegree I Z j := by
  intro j
  by_cases same : j = a.2.1
  · subst j
    have sets : spokes I (insert b (Z.erase a)) a.2.1 =
        insert b ((spokes I Z a.2.1).erase a) := by
      ext c
      simp only [spokes,mem_filter,mem_insert,mem_erase]
      constructor
      · rintro ⟨rfl|⟨ne,hc⟩,cj,sp⟩
        · exact Or.inl rfl
        exact Or.inr ⟨ne,hc,cj,sp⟩
      rintro (rfl|⟨ne,hc,cj,sp⟩)
      · exact ⟨Or.inl rfl,tag,new_incident⟩
      exact ⟨Or.inr ⟨ne,hc⟩,cj,sp⟩
    have out : b ∉ (spokes I Z a.2.1).erase a :=
      fun hb => fresh (mem_filter.mp (mem_of_mem_erase hb)).1
    change (spokes I (insert b (Z.erase a)) a.2.1).card = _
    rw [sets,card_insert_of_notMem out]
    exact card_erase_add_one (mem_filter.mpr ⟨ha,rfl,old_incident⟩)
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
    exact same (cj.symm.trans
      (congrArg (fun c : Pick (E:=E) (J:=J) (V:=V) => c.2.1) eq))
  exact congrArg card sets

/-- An actual selected helper-terminal spoke in the specified slot. -/
def spokeTo (I : Inventory E V)
    (Z : Finset (Pick (E:=E) (J:=J) (V:=V))) (j : J) (t : V) : Prop :=
  ∃ a ∈ spokes I Z j,
    (a.2.2.1 = I.h ∧ a.2.2.2 = t) ∨ (a.2.2.2 = I.h ∧ a.2.2.1 = t)

omit [DecidableEq E] in
private lemma star_separates {j : J} {t : V} (terminal : t ∈ I.T)
    (absent : ¬spokeTo I Z j t) :
    ¬(I.view H j).Linked (spokes I Z j) I.h t := by
  have ht : I.h ≠ t := fun eq => I.free (eq.symm ▸ terminal)
  intro linked
  let color := fun x => if x = t then ({t} : Finset V) else ∅
  have constant : (I.view H j).Constant (spokes I Z j) color := by
    intro c hc _
    have incident := (mem_filter.mp hc).2.2
    have left : c.2.2.1 ≠ t := by
      intro eq
      rcases incident with hleft|hright
      · exact ht (hleft.symm.trans eq)
      exact absent ⟨c,hc,Or.inr ⟨hright,eq⟩⟩
    have right : c.2.2.2 ≠ t := by
      intro eq
      rcases incident with hleft|hright
      · exact absent ⟨c,hc,Or.inl ⟨hleft,eq⟩⟩
      exact ht (hright.symm.trans eq)
    simp only [Inventory.view,color,if_neg left,if_neg right]
  have bad := linked color constant
  simp [color,ht] at bad

omit [DecidableEq E] in
private lemma make_spoke {e : E} {j : J} {t : V}
    (resource : e ∈ helperResources I) (slot_in : j ∈ K) (helper : j ∈ H)
    (port : t ∈ I.support e) : (e,j,I.h,t) ∈ I.choices K H := by
  obtain ⟨he,sp⟩ := mem_filter.mp resource
  have terminal := I.fits e he port
  have different : I.h ≠ t := fun eq => I.free (eq.symm ▸ terminal)
  have root_vertex : I.h ∈ I.vertices H j := by simp [Inventory.vertices,helper]
  have terminal_vertex : t ∈ I.vertices H j := by simp [Inventory.vertices,helper,terminal]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_product.mpr
    ⟨slot_in,mem_product.mpr ⟨mem_insert_self _ _,mem_insert_of_mem terminal⟩⟩⟩,
    different,?_,?_,root_vertex,terminal_vertex⟩
  · simp [Inventory.ports,sp]
  simp [Inventory.ports,sp,port]

/-- A genuinely unused helper-capable resource can increase helper degree
whenever one of its terminal ports is not already a spoke neighbor. The
returned object is an actual legal minimal-tree selection. -/
theorem insert_unused_spoke (sel : Selection I K H Z) (sub : H ⊆ K)
    {j : J} (helper : j ∈ H) {e : E} (resource : e ∈ helperResources I)
    (unused : e ∉ Z.image Prod.fst) {t : V} (port : t ∈ I.support e)
    (absent : ¬spokeTo I Z j t) :
    ∃ Q, Selection I K H Q ∧ totalHelperDegree I H Q = totalHelperDegree I H Z + 1 := by
  let b : Pick (E:=E) (J:=J) (V:=V) := (e,j,I.h,t)
  have legal_b := make_spoke resource (sub helper) helper port
  have active : (I.view H j).active b := ⟨rfl,(mem_filter.mp legal_b).2.2.2.2⟩
  have tree := sel.slot_tree (sub helper)
  have apart := star_separates (H:=H) (I.fits e (mem_filter.mp resource).1 port) absent
  obtain ⟨a,ha,out,changed⟩ := tree.exchange_avoiding active (spokes I Z j) apart
  obtain ⟨haZ,taga⟩ := mem_filter.mp ha
  have away : a.2.2.1 ≠ I.h ∧ a.2.2.2 ≠ I.h := by
    exact ⟨fun eq => out (mem_filter.mpr ⟨haZ,taga,Or.inl eq⟩),
      fun eq => out (mem_filter.mpr ⟨haZ,taga,Or.inr eq⟩)⟩
  have selection := replace_fresh_selection sel legal_b (a:=a) (b:=b) unused taga.symm
    (by simpa only [taga] using changed)
  have fresh : b ∉ Z := fun hb => unused (mem_image.mpr ⟨b,hb,rfl⟩)
  have degrees := replace_degree_gain (a:=a) fresh taga.symm away (Or.inl rfl)
  refine ⟨insert b (Z.erase a),selection,?_⟩
  change (∑ k ∈ H, helperDegree I (insert b (Z.erase a)) k) =
    (∑ k ∈ H, helperDegree I Z k) + 1
  simp_rw [degrees]
  rw [sum_add_distrib]
  simp [taga,helper]

private lemma maximal_unused_adjacent (sel : Selection I K H Z) (sub : H ⊆ K)
    (maximal : ∀ Q, Selection I K H Q → totalHelperDegree I H Q ≤ totalHelperDegree I H Z)
    {j : J} (helper : j ∈ H) {e : E} (resource : e ∈ helperResources I)
    (unused : e ∉ Z.image Prod.fst) {t : V} (port : t ∈ I.support e) :
    spokeTo I Z j t := by
  by_contra absent
  obtain ⟨Q,selection,increase⟩ := insert_unused_spoke sel sub helper resource unused port absent
  have impossible := maximal Q selection
  omega

omit [DecidableEq E] [DecidableEq V] [DecidableEq J] in
private lemma target_unique {x y root t u : V} (different : x ≠ y)
    (first : (x = root ∧ y = t) ∨ (y = root ∧ x = t))
    (second : (x = root ∧ y = u) ∨ (y = root ∧ x = u)) : t = u := by
  rcases first with ⟨xl,yt⟩|⟨yr,xt⟩
  · rcases second with ⟨_,yu⟩|⟨yr,_⟩
    · exact yt.symm.trans yu
    exact False.elim (different (xl.trans yr.symm))
  rcases second with ⟨xl,_⟩|⟨_,xu⟩
  · exact False.elim (different (xl.trans yr.symm))
  exact xt.symm.trans xu

private lemma leaf_neighbor (sel : Selection I K H Z) {j : J}
    (leaf : helperDegree I Z j = 1) :
    ∃ t ∈ I.T, spokeTo I Z j t ∧ ∀ u, spokeTo I Z j u → u = t := by
  obtain ⟨a0,unique⟩ := card_eq_one.mp leaf
  have hit : a0 ∈ spokes I Z j := by rw [unique]; exact mem_singleton_self _
  obtain ⟨ha,tag,incident⟩ := mem_filter.mp hit
  have legal := sel.legal ha
  have tree := sel.slot_tree (tag ▸ pick_slot legal)
  obtain ⟨t,ht,away,ends⟩ := neighbor tree (mem_filter.mpr ⟨ha,tag⟩) incident
  have terminal : t ∈ I.T := (mem_insert.mp (vertices_wide ht)).resolve_left away
  refine ⟨t,terminal,⟨a0,hit,ends⟩,?_⟩
  intro u hu
  obtain ⟨c,hc,ends_u⟩ := hu
  have same : c = a0 := by simpa only [unique,mem_singleton] using hc
  subst c
  exact (target_unique (mem_filter.mp legal).2.1 ends ends_u).symm

omit [DecidableEq E] [DecidableEq V] in
private lemma support_singleton {e : E} (he : e ∈ I.S) {t : V}
    (all : ∀ u ∈ I.support e, u = t) : I.support e = {t} := by
  obtain ⟨u,hu⟩ := I.nonempty e he
  have ht : t ∈ I.support e := all u hu ▸ hu
  ext v
  constructor
  · intro hv
    exact mem_singleton.mpr (all v hv)
  intro hv
  obtain rfl := mem_singleton.mp hv
  exact ht

private lemma maximal_unused_forced (sel : Selection I K H Z) (sub : H ⊆ K)
    (maximal : ∀ Q, Selection I K H Q → totalHelperDegree I H Q ≤ totalHelperDegree I H Z)
    {j : J} (helper : j ∈ H) {t : V}
    (unique : ∀ u, spokeTo I Z j u → u = t)
    {e : E} (resource : e ∈ helperResources I) (unused : e ∉ Z.image Prod.fst) :
    e ∈ forcedResources I t := by
  refine mem_filter.mpr ⟨resource,support_singleton (mem_filter.mp resource).1 ?_⟩
  intro u hu
  exact unique u (maximal_unused_adjacent sel sub maximal helper resource unused hu)

private lemma replacement_neighbors (ha : a ∈ Z) (tag : b.2.1 = a.2.1)
    (left : b.2.2.1 = a.2.2.1) (right : b.2.2.2 = a.2.2.2) :
    ∀ j t, spokeTo I (insert b (Z.erase a)) j t ↔ spokeTo I Z j t := by
  intro j t
  constructor
  · rintro ⟨c,hc,ends⟩
    obtain ⟨inside,cj,incident⟩ := mem_filter.mp hc
    rcases mem_insert.mp inside with rfl|old
    · refine ⟨a,mem_filter.mpr ⟨ha,tag.symm.trans cj,?_⟩,?_⟩
      · simpa only [left,right] using incident
      simpa only [left,right] using ends
    exact ⟨c,mem_filter.mpr ⟨mem_of_mem_erase old,cj,incident⟩,ends⟩
  rintro ⟨c,hc,ends⟩
  obtain ⟨hc,cj,incident⟩ := mem_filter.mp hc
  by_cases same : c = a
  · subst c
    refine ⟨b,mem_filter.mpr ⟨mem_insert_self _ _,tag.trans cj,?_⟩,?_⟩
    · simpa only [left,right] using incident
    simpa only [left,right] using ends
  exact ⟨c,mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨same,hc⟩),cj,incident⟩,ends⟩

omit [DecidableEq E] in
private lemma helper_port {e : E} (he : e ∈ I.S) (hh : I.h ∈ I.ports e) :
    I.spoke e = true := by
  cases sp : I.spoke e
  · have hs : I.h ∈ I.support e := by simpa [Inventory.ports,sp] using hh
    exact False.elim (I.free (I.fits e he hs))
  rfl

private lemma spoke_resource (sel : Selection I K H Z) {j : J}
    (ha : a ∈ spokes I Z j) : a.1 ∈ helperResources I := by
  obtain ⟨inside,_,incident⟩ := mem_filter.mp ha
  have legal := mem_filter.mp (sel.legal inside)
  have resource := (mem_product.mp legal.1).1
  refine mem_filter.mpr ⟨resource,helper_port resource ?_⟩
  rcases incident with left|right
  · exact left ▸ legal.2.2.1
  exact right ▸ legal.2.2.2.1

private lemma replace_by_forced (sel : Selection I K H Z) {k : J} {t : V}
    (ha : a ∈ spokes I Z k)
    (ends : (a.2.2.1 = I.h ∧ a.2.2.2 = t) ∨ (a.2.2.2 = I.h ∧ a.2.2.1 = t))
    {e : E} (forced : e ∈ forcedResources I t) (unused : e ∉ Z.image Prod.fst) :
    ∃ Q, Selection I K H Q ∧
      (∀ j, helperDegree I Q j = helperDegree I Z j) ∧
      (∀ j u, spokeTo I Q j u ↔ spokeTo I Z j u) ∧
      a.1 ∉ Q.image Prod.fst := by
  obtain ⟨haZ,_,incident⟩ := mem_filter.mp ha
  have legal_a := sel.legal haZ
  have old := mem_filter.mp legal_a
  obtain ⟨resource,support_eq⟩ := mem_filter.mp forced
  obtain ⟨he,sp⟩ := mem_filter.mp resource
  let b : Pick (E:=E) (J:=J) (V:=V) := (e,a.2.1,a.2.2.1,a.2.2.2)
  have ports : a.2.2.1 ∈ I.ports e ∧ a.2.2.2 ∈ I.ports e := by
    rcases ends with ⟨left,right⟩|⟨right,left⟩
    · simp [Inventory.ports,sp,support_eq,left,right]
    simp [Inventory.ports,sp,support_eq,left,right]
  have legal_b : b ∈ I.choices K H := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨he,(mem_product.mp old.1).2⟩,
      old.2.1,ports.1,ports.2,old.2.2.2.2⟩
  have tree := sel.slot_tree (pick_slot legal_a)
  have local_a : a ∈ slot Z a.2.1 := mem_filter.mpr ⟨haZ,rfl⟩
  have active : (I.view H a.2.1).active b := ⟨rfl,old.2.2.2.2⟩
  have changed := tree.replace_edge local_a active (tree.ends_unlinked local_a)
  have selection := replace_fresh_selection sel legal_b unused (a:=a) (b:=b) rfl changed
  have fresh : b ∉ Z := fun hb => unused (mem_image.mpr ⟨b,hb,rfl⟩)
  refine ⟨insert b (Z.erase a),selection,replace_spoke_degrees haZ fresh rfl incident incident,
    replacement_neighbors haZ (b:=b) rfl rfl rfl,?_⟩
  intro remains
  obtain ⟨c,hc,eq⟩ := mem_image.mp remains
  rcases mem_insert.mp hc with rfl|oldc
  · exact unused (mem_image.mpr ⟨a,haZ,eq.symm⟩)
  exact (mem_erase.mp oldc).1 (sel.injective (mem_of_mem_erase oldc) haZ eq)

private lemma maximal_spoke_forced (sel : Selection I K H Z) (sub : H ⊆ K)
    (maximal : ∀ Q, Selection I K H Q → totalHelperDegree I H Q ≤ totalHelperDegree I H Z)
    {j : J} (helper : j ∈ H) {t : V}
    (unique : ∀ u, spokeTo I Z j u → u = t)
    {e : E} (forced : e ∈ forcedResources I t) (unused : e ∉ Z.image Prod.fst)
    {k : J} (ha : a ∈ spokes I Z k)
    (ends : (a.2.2.1 = I.h ∧ a.2.2.2 = t) ∨ (a.2.2.2 = I.h ∧ a.2.2.1 = t)) :
    a.1 ∈ forcedResources I t := by
  obtain ⟨Q,selection,degrees,neighbors,freed⟩ := replace_by_forced sel ha ends forced unused
  have total : totalHelperDegree I H Q = totalHelperDegree I H Z :=
    sum_congr rfl (fun k _ => degrees k)
  have maximal_Q : ∀ R, Selection I K H R → totalHelperDegree I H R ≤ totalHelperDegree I H Q := by
    intro R hr
    rw [total]
    exact maximal R hr
  have original_resource := spoke_resource sel ha
  refine mem_filter.mpr ⟨original_resource,support_singleton
    (mem_filter.mp original_resource).1 ?_⟩
  intro u hu
  have adjacent := maximal_unused_adjacent selection sub maximal_Q helper original_resource freed hu
  exact unique u ((neighbors j u).mp adjacent)

private lemma spoke_pool_card :
    (H.biUnion (spokes I Z)).card = totalHelperDegree I H Z := by
  classical
  have dis : (H : Set J).PairwiseDisjoint (spokes I Z) := by
    intro j _ k _ different
    apply disjoint_left.mpr
    intro c hc hd
    exact different ((mem_filter.mp hc).2.1.symm.trans (mem_filter.mp hd).2.1)
  simpa only [totalHelperDegree,helperDegree] using card_biUnion dis

private lemma selected_helper_in_pool (sel : Selection I K H Z)
    (maximal : ∀ Q, Selection I K H Q → totalHelperDegree I H Q ≤ totalHelperDegree I H Z)
    {j : J} (helper : j ∈ H) (leaf : helperDegree I Z j = 1)
    (ha : a ∈ Z) (resource : a.1 ∈ helperResources I) :
    a ∈ H.biUnion (spokes I Z) := by
  have info := maximal_used_helper_resources_are_spokes sel maximal helper leaf ha
    (mem_filter.mp resource).2
  exact mem_biUnion.mpr ⟨a.2.1,info.1,mem_filter.mpr ⟨ha,rfl,info.2⟩⟩

private lemma unused_helper_exists (sel : Selection I K H Z)
    (maximal : ∀ Q, Selection I K H Q → totalHelperDegree I H Q ≤ totalHelperDegree I H Z)
    (least : ∀ Q, Selection I K H Q → totalHelperDegree I H Q = totalHelperDegree I H Z →
      (helperLeaves I H Z).card ≤ (helperLeaves I H Q).card)
    {j : J} (helper : j ∈ H) (leaf : helperDegree I Z j = 1)
    (two : 2 * H.card ≤ (helperResources I).card) :
    ∃ e ∈ helperResources I, e ∉ Z.image Prod.fst := by
  by_contra no
  push Not at no
  have cover : helperResources I ⊆ (H.biUnion (spokes I Z)).image Prod.fst := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (no e he)
    exact mem_image.mpr ⟨a,selected_helper_in_pool sel maximal helper leaf ha he,rfl⟩
  have bound := (card_le_card cover).trans card_image_le
  rw [spoke_pool_card] at bound
  have small := leaf_total_bound sel least helper leaf
  omega

private lemma optimized_nonleaf (sel : Selection I K H Z) (sub : H ⊆ K)
    (maximal : ∀ Q, Selection I K H Q → totalHelperDegree I H Q ≤ totalHelperDegree I H Z)
    (least : ∀ Q, Selection I K H Q → totalHelperDegree I H Q = totalHelperDegree I H Z →
      (helperLeaves I H Z).card ≤ (helperLeaves I H Q).card)
    (two : 2 * H.card ≤ (helperResources I).card)
    (forced_bound : ∀ t ∈ I.T,
      H.card ≤ (helperResources I).card - (forcedResources I t).card) :
    ∀ j ∈ H, 2 ≤ helperDegree I Z j := by
  intro j helper
  by_contra bad
  have positive := sel.helper_degree_pos sub helper
  have leaf : helperDegree I Z j = 1 := by omega
  obtain ⟨t,terminal,_,unique⟩ := leaf_neighbor sel leaf
  obtain ⟨e,resource,unused⟩ := unused_helper_exists sel maximal least helper leaf two
  have forced_e := maximal_unused_forced sel sub maximal helper unique resource unused
  have port_t : t ∈ I.support e := by
    rw [(mem_filter.mp forced_e).2]
    exact mem_singleton_self _
  let S := H.biUnion (spokes I Z)
  let F := S.filter fun a => a.1 ∈ forcedResources I t
  have all_slots : H ⊆ F.image (fun a => a.2.1) := by
    intro k hk
    obtain ⟨a,ha,ends⟩ := maximal_unused_adjacent sel sub maximal hk resource unused port_t
    have forced_a := maximal_spoke_forced sel sub maximal helper unique forced_e unused ha ends
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,hk,ha⟩,forced_a⟩,?_⟩
    exact (mem_filter.mp ha).2.1
  have forced_count : H.card ≤ F.card := (card_le_card all_slots).trans card_image_le
  have other_resources : helperResources I \ forcedResources I t ⊆
      (S \ F).image Prod.fst := by
    intro f hf
    obtain ⟨hf,not_forced⟩ := mem_sdiff.mp hf
    have used : f ∈ Z.image Prod.fst := by
      by_contra unused_f
      exact not_forced (maximal_unused_forced sel sub maximal helper unique hf unused_f)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp used
    have pooled : a ∈ S := selected_helper_in_pool sel maximal helper leaf ha hf
    refine mem_image.mpr ⟨a,mem_sdiff.mpr ⟨pooled,?_⟩,rfl⟩
    intro inside
    exact not_forced (mem_filter.mp inside).2
  have count_other := (card_le_card other_resources).trans card_image_le
  have proper_subset : forcedResources I t ⊆ helperResources I := filter_subset _ _
  rw [card_sdiff_of_subset proper_subset] at count_other
  have lower := forced_bound t terminal
  have split := card_sdiff_add_card_eq_card (filter_subset (fun a => a.1 ∈ forcedResources I t) S)
  change (S \ F).card + F.card = S.card at split
  have total : S.card = totalHelperDegree I H Z := spoke_pool_card
  have small := leaf_total_bound sel least helper leaf
  omega

/-- Ordinary feasibility and the two stated helper-resource bounds suffice
for an actual resource-injective packing with no helper leaves. The proof
constructs all exchanges, unused-resource insertions and forced-spoke
replacements within the original finite Inventory. -/
theorem sufficient {p : ℕ} (ordinary : I.Realized K p)
    (two : 2 * p ≤ (helperResources I).card)
    (forced_bound : ∀ t ∈ I.T,
      p ≤ (helperResources I).card - (forcedResources I t).card) :
    ProperRealized I K p := by
  obtain ⟨H,sub,pack,size⟩ := ordinary
  obtain ⟨Z,selection,optimal⟩ := optimized_selection pack
  have maximal := fun Q h => (optimal Q h).1
  have least := fun Q h eq => (optimal Q h).2 eq
  have nonleaf := optimized_nonleaf selection sub maximal least
    (by simpa only [size] using two)
    (fun t ht => by simpa only [size] using forced_bound t ht)
  exact ⟨H,sub,Z,selection,nonleaf,size⟩

/-- Exact nonleaf criterion on the original actual Inventory model.
The optional vertex occurs in precisely p slots, with degree at least two
in each. Zero demand and singleton terminal sets are included. -/
theorem proper_iff {p : ℕ} :
    ProperRealized I K p ↔ I.Realized K p ∧
      2 * p ≤ (helperResources I).card ∧
      ∀ t ∈ I.T, p ≤ (helperResources I).card - (forcedResources I t).card := by
  constructor
  · intro proper
    obtain ⟨ordinary,two,forced⟩ := necessary proper
    exact ⟨ordinary,two,fun t _ => forced t⟩
  rintro ⟨ordinary,two,forced⟩
  exact sufficient ordinary two forced

/-- The complete nonleaf count interval, with the same lower endpoint as
ordinary packing. The returned terminal t maximizes the forced-resource
count, so its explicit upper endpoint is min(U, floor(Y / 2), Y - max forced).
All counts describe actual resource-injective tree selections. -/
theorem nonleaf_interval (ordinary : I.Ordinary K.card) :
    ∃ P, Partition.Best (I.score K.card) P I.T ∧
      ∃ t ∈ I.T, (∀ u ∈ I.T,
        (forcedResources I u).card ≤ (forcedResources I t).card) ∧
      ∃ L, L ≤ min (I.maxUse K.card P)
          (min ((helperResources I).card / 2)
            ((helperResources I).card - (forcedResources I t).card)) ∧
        (∀ p : ℕ, I.Realized K p ↔ L ≤ p ∧ p ≤ I.maxUse K.card P) ∧
        (∀ p : ℕ, ProperRealized I K p ↔ L ≤ p ∧
          p ≤ min (I.maxUse K.card P)
            (min ((helperResources I).card / 2)
              ((helperResources I).card - (forcedResources I t).card))) := by
  obtain ⟨P,best,L,bound,range⟩ := I.packing_interval K ordinary
  obtain ⟨t,terminal,largest⟩ := exists_max_image I.T
    (fun t => (forcedResources I t).card) I.live
  have atL : I.Realized K L := (range L).mpr ⟨le_rfl,bound⟩
  have minimal : ∀ p, I.Realized K p → L ≤ p := fun p hp => ((range p).mp hp).1
  have properL := minimal_count_proper atL minimal
  have conditionsL := (proper_iff.mp properL)
  have upperL : L ≤ min (I.maxUse K.card P)
      (min ((helperResources I).card / 2)
        ((helperResources I).card - (forcedResources I t).card)) := by
    apply le_min bound
    exact le_min (by omega) (conditionsL.2.2 t terminal)
  refine ⟨P,best,t,terminal,largest,L,upperL,range,?_⟩
  intro p
  rw [proper_iff,range]
  constructor
  · rintro ⟨⟨lower,upper⟩,two,forced⟩
    exact ⟨lower,le_min upper (le_min (by omega) (forced t terminal))⟩
  rintro ⟨lower,upper⟩
  obtain ⟨top,rest⟩ := le_min_iff.mp upper
  obtain ⟨half,single⟩ := le_min_iff.mp rest
  refine ⟨⟨lower,top⟩,by omega,?_⟩
  intro u hu
  exact single.trans (Nat.sub_le_sub_left (largest u hu) _)

end Inventory

end
end Extensions.NonleafSufficiency
