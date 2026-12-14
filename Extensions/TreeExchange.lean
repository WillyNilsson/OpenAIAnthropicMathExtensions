import Extensions.TreeOrientation

/-! Simultaneous exchanges of actual finite labelled spanning trees.
The component semantics are those of Extensions.Choice.Graph. -/
namespace Extensions.TreeExchange
open Finset Choice
noncomputable section

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- A nonempty prescribed vertex set and an actual minimal spanning selection. -/
structure Tree (G : Graph E V) (T : Finset E) : Prop where
  live : G.nodes.Nonempty
  valid : ∀ e ∈ T, G.active e
  connected : G.Connected T
  minimal : ∀ e ∈ T, ¬ G.Connected (T.erase e)

variable {G : Graph E V} {T A B X Y : Finset E} {e a : E}

omit [DecidableEq E] [DecidableEq V] in
private lemma linked_mono (sub : X ⊆ Y) {u v : V} (h : G.Linked X u v) :
    G.Linked Y u v :=
  fun f hf => h f (fun a ha act => hf a (sub ha) act)

omit [DecidableEq E] in
private lemma count_positive (live : G.nodes.Nonempty) (X : Finset E) :
    0 < G.count X := by
  obtain ⟨v,hv⟩ := live
  exact card_pos.mpr ⟨G.block X v,mem_image.mpr ⟨v,hv,rfl⟩⟩

theorem Tree.count_eq_one (h : Tree G T) : G.count T = 1 := by
  have upper := G.connected_iff.mp h.connected
  have lower := count_positive h.live T
  omega

theorem Tree.card (h : Tree G T) : T.card + 1 = G.nodes.card := by
  obtain ⟨root,hr⟩ := h.live
  exact G.card_of_minimal T root hr h.valid h.connected h.minimal

/-- Every subset of a tree is a forest, expressed by its exact component count. -/
theorem Tree.count_add_card (h : Tree G T) (sub : X ⊆ T) :
    G.count X + X.card = G.nodes.card := by
  have lower := G.nodes_le_count_add_card X
  have other := G.nodes_le_count_add_card (T \ X)
  have super := G.count_super X (T \ X)
  have union : X ∪ (T \ X) = T := by
    ext a
    simp only [mem_union,mem_sdiff]
    have inside : a ∈ X → a ∈ T := fun ha => sub ha
    tauto
  have inter : X ∩ (T \ X) = ∅ := by
    ext a
    simp only [mem_inter,mem_sdiff]
    simp_all
  rw [union,inter,h.count_eq_one,G.count_empty] at super
  have split := card_sdiff_add_card_eq_card sub
  have size := h.card
  omega

private lemma count_modular (h : Tree G T) (hx : X ⊆ T) (hy : Y ⊆ T) :
    G.count X + G.count Y = G.count (X ∪ Y) + G.count (X ∩ Y) := by
  have cx := h.count_add_card hx
  have cy := h.count_add_card hy
  have cu := h.count_add_card (union_subset hx hy)
  have ci := h.count_add_card ((inter_subset_left : X ∩ Y ⊆ X).trans hx)
  have cards := card_union_add_card_inter X Y
  omega

private lemma count_insert_of_linked
    (link : G.Linked X (G.left e) (G.right e)) :
    G.count (insert e X) = G.count X := by
  apply le_antisymm (G.count_anti (subset_insert _ _))
  apply G.colors_le (f:=G.block X)
  intro a ha act
  rcases mem_insert.mp ha with rfl|old
  · exact G.eq_block link
  exact G.constant_block X a old act

/- The finite-component comparison below makes public the implication needed
by the exchange proof. Its component-label argument follows the private
Graph.strict_if proof in the existing Components module. -/
private lemma linked_of_count_insert (active : G.active e)
    (sameCount : G.count (insert e X) = G.count X) :
    G.Linked X (G.left e) (G.right e) := by
  have same := G.constant_block (insert e X) e (mem_insert_self _ _) active
  have old : G.Constant X (G.block (insert e X)) :=
    fun a ha => G.constant_block (insert e X) a (mem_insert_of_mem ha)
  have ends := G.valid e active
  let value := fun B : Finset V =>
    if hb : B.Nonempty then G.block (insert e X) hb.choose else ∅
  have ev : ∀ v ∈ G.nodes, value (G.block X v) = G.block (insert e X) v := by
    intro v hv
    have live : (G.block X v).Nonempty := ⟨v,G.own hv⟩
    unfold value
    rw [dif_pos live]
    exact ((G.mem_block.mp live.choose_spec).2 _ old).symm
  have im : (G.classes X).image value = G.classes (insert e X) := by
    unfold Graph.classes
    rw [image_image]
    exact image_congr (fun v hv => ev v hv)
  have size : ((G.classes X).image value).card = (G.classes X).card := by
    rw [im]
    exact sameCount
  have inj := card_image_iff.mp size
  have blocks := inj (mem_image.mpr ⟨_,ends.1,rfl⟩)
    (mem_image.mpr ⟨_,ends.2,rfl⟩)
    ((ev _ ends.1).trans (same.trans (ev _ ends.2).symm))
  exact (G.mem_block.mp (blocks.symm ▸ (G.own (X:=X) ends.2) :
    G.right e ∈ G.block X (G.left e))).2

/-- In a tree, endpoint connectivity is preserved by intersecting edge sets.
This derives the unique-path property from component counts. -/
theorem Tree.linked_inter (h : Tree G T) (hx : X ⊆ T) (hy : Y ⊆ T)
    (active : G.active e) (lx : G.Linked X (G.left e) (G.right e))
    (ly : G.Linked Y (G.left e) (G.right e)) :
    G.Linked (X ∩ Y) (G.left e) (G.right e) := by
  apply linked_of_count_insert active
  have super := G.count_super (insert e X) (insert e Y)
  have un : insert e X ∪ insert e Y = insert e (X ∪ Y) := by
    ext a
    simp only [mem_union,mem_insert]
    tauto
  have inter : insert e X ∩ insert e Y = insert e (X ∩ Y) := by
    ext a
    simp only [mem_inter,mem_insert]
    tauto
  rw [un,inter,count_insert_of_linked lx,count_insert_of_linked ly,
    count_insert_of_linked (linked_mono (subset_union_left : X ⊆ X ∪ Y) lx)] at super
  have modular := count_modular h hx hy
  have anti := G.count_anti (subset_insert e (X ∩ Y))
  omega

private lemma linked_erase_set (h : Tree G T) (active : G.active e)
    (S : Finset E) (good : ∀ a ∈ S, G.Linked (T.erase a) (G.left e) (G.right e)) :
    G.Linked (T \ S) (G.left e) (G.right e) := by
  revert good
  induction S using Finset.induction_on with
  | empty =>
    intro good
    simpa using h.connected _ (G.valid e active).1 _ (G.valid e active).2
  | @insert a S fresh ih =>
    intro good
    have keep := ih (fun b hb => good b (mem_insert_of_mem hb))
    have one := good a (mem_insert_self _ _)
    have link := h.linked_inter (sdiff_subset : T \ S ⊆ T)
      (erase_subset a T) active keep one
    have sets : (T \ S) ∩ T.erase a = T \ insert a S := by
      ext b
      simp only [mem_inter,mem_sdiff,mem_erase,mem_insert]
      tauto
    rwa [sets] at link

omit [DecidableEq E] in
private lemma linked_crossing {u v : V} (link : G.Linked X u v)
    (S : Finset V) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ X, G.active a ∧ ¬(G.left a ∈ S ↔ G.right a ∈ S) := by
  by_contra bad
  let color := fun z => if z ∈ S then ({u} : Finset V) else ∅
  have hc : G.Constant X color := by
    intro a ha act
    have agree : G.left a ∈ S ↔ G.right a ∈ S := by
      by_contra different
      exact bad ⟨a,ha,act,different⟩
    simp only [color,agree]
  have impossible := link color hc
  simp [color,hu,hv] at impossible

omit [DecidableEq V] in
theorem Tree.ends_unlinked (h : Tree G T) (he : e ∈ T) :
    ¬ G.Linked (T.erase e) (G.left e) (G.right e) := by
  intro link
  apply h.minimal e he
  intro x hx y hy f hf
  apply h.connected x hx y hy f
  intro a ha act
  by_cases same : a = e
  · subst a
    exact link f hf
  exact hf a (mem_erase.mpr ⟨same,ha⟩) act

private lemma Tree.count_erase (h : Tree G T) (he : e ∈ T) :
    G.count (T.erase e) = 2 := by
  have upper := G.count_insert (T.erase e) e
  rw [insert_erase he,h.count_eq_one] at upper
  have lower : ¬G.count (T.erase e) ≤ 1 :=
    fun le => h.minimal e he (G.connected_iff.mpr le)
  omega

private lemma connected_insert_of_two (active : G.active e)
    (two : G.count X = 2) (apart : ¬G.Linked X (G.left e) (G.right e)) :
    G.Connected (insert e X) := by
  apply G.connected_iff.mpr
  have upper := G.count_anti (subset_insert e X)
  have ne : G.count (insert e X) ≠ G.count X :=
    fun eq => apart (linked_of_count_insert active eq)
  omega

private lemma tree_of_connected_card (live : G.nodes.Nonempty)
    (valid : ∀ a ∈ X, G.active a) (connected : G.Connected X)
    (size : X.card + 1 = G.nodes.card) : Tree G X := by
  refine ⟨live,valid,connected,?_⟩
  intro a ha possible
  have lower := G.connected_card_lower (X.erase a) possible
  have erase := card_erase_add_one ha
  omega

/-- A genuine simultaneous graphic exchange. Both new selections are trees;
the edge chosen in A is absent from B, and the prescribed edge of B is absent
from A. Thus no edge is duplicated by the exchange. -/
theorem simultaneous_exchange (hA : Tree G A) (hB : Tree G B)
    (he : e ∈ B) (fresh : e ∉ A) :
    ∃ a ∈ A, a ∉ B ∧ Tree G (insert e (A.erase a)) ∧
      Tree G (insert a (B.erase e)) := by
  classical
  let P := A.filter fun a => ¬G.Linked (A.erase a) (G.left e) (G.right e)
  let S := A.filter fun a => G.Linked (A.erase a) (G.left e) (G.right e)
  have pe : P = A \ S := by
    ext a
    simp only [P,S,mem_filter,mem_sdiff]
    tauto
  have act := hB.valid e he
  have path : G.Linked P (G.left e) (G.right e) := by
    rw [pe]
    exact linked_erase_set hA act S (fun a ha => (mem_filter.mp ha).2)
  let U := G.block (B.erase e) (G.left e)
  have left : G.left e ∈ U := G.own (G.valid e act).1
  have right : G.right e ∉ U :=
    fun h => hB.ends_unlinked he (G.mem_block.mp h).2
  obtain ⟨a,ha,aa,cross⟩ := linked_crossing path U left right
  obtain ⟨ina,critical⟩ := mem_filter.mp ha
  have afresh : a ∉ B := by
    intro inb
    have ne : a ≠ e := fun eq => fresh (eq ▸ ina)
    have linked : G.Linked (B.erase e) (G.left a) (G.right a) :=
      fun f hf => hf a (mem_erase.mpr ⟨ne,inb⟩) aa
    apply cross
    change G.left a ∈ G.block (B.erase e) (G.left e) ↔
      G.right a ∈ G.block (B.erase e) (G.left e)
    simp only [G.mem_block,(G.valid a aa).1,(G.valid a aa).2,true_and]
    exact ⟨fun h f hf => (h f hf).trans (linked f hf),
      fun h f hf => (h f hf).trans (linked f hf).symm⟩
  have separated : ¬G.Linked (B.erase e) (G.left a) (G.right a) := by
    intro linked
    apply cross
    change G.left a ∈ G.block (B.erase e) (G.left e) ↔
      G.right a ∈ G.block (B.erase e) (G.left e)
    simp only [G.mem_block,(G.valid a aa).1,(G.valid a aa).2,true_and]
    exact ⟨fun h f hf => (h f hf).trans (linked f hf),
      fun h f hf => (h f hf).trans (linked f hf).symm⟩
  have connA := connected_insert_of_two act (hA.count_erase ina) critical
  have connB := connected_insert_of_two aa (hB.count_erase he) separated
  refine ⟨a,ina,afresh,?_,?_⟩
  · refine tree_of_connected_card hA.live ?_ connA ?_
    · intro b hb
      rcases mem_insert.mp hb with rfl|old
      · exact act
      exact hA.valid b (mem_of_mem_erase old)
    have absent : e ∉ A.erase a := fun h => fresh (mem_of_mem_erase h)
    rw [card_insert_of_notMem absent]
    have erase := card_erase_add_one ina
    have size := hA.card
    omega
  · refine tree_of_connected_card hB.live ?_ connB ?_
    · intro b hb
      rcases mem_insert.mp hb with rfl|old
      · exact aa
      exact hB.valid b (mem_of_mem_erase old)
    have absent : a ∉ B.erase e := fun h => afresh (mem_of_mem_erase h)
    rw [card_insert_of_notMem absent]
    have erase := card_erase_add_one he
    have size := hB.card
    omega

/-- The two-tree exchange preserves the complete set of used labels. -/
theorem exchange_union (ha : a ∈ A) (he : e ∈ B) :
    insert e (A.erase a) ∪ insert a (B.erase e) = A ∪ B := by
  ext b
  simp only [mem_union,mem_insert,mem_erase]
  constructor
  · rintro ((rfl|⟨_,hb⟩)|(rfl|⟨_,hb⟩))
    · exact Or.inr he
    · exact Or.inl hb
    · exact Or.inl ha
    · exact Or.inr hb
  intro hb
  by_cases ba : b = a
  · exact Or.inr (Or.inl ba)
  by_cases be : b = e
  · exact Or.inl (Or.inl be)
  exact hb.elim (fun h => Or.inl (Or.inr ⟨ba,h⟩))
    (fun h => Or.inr (Or.inr ⟨be,h⟩))

/-- Initially disjoint tree selections remain disjoint. Together with the
union identity this preserves resources with their per-tree multiplicity. -/
theorem exchange_disjoint (dis : Disjoint A B) (ha : a ∈ A) (he : e ∈ B) :
    Disjoint (insert e (A.erase a)) (insert a (B.erase e)) := by
  apply disjoint_left.mpr
  intro b hb hc
  rcases mem_insert.mp hb with rfl|oldA
  · rcases mem_insert.mp hc with same|oldB
    · exact disjoint_left.mp dis (same.symm ▸ ha) he
    exact (mem_erase.mp oldB).1 rfl
  rcases mem_insert.mp hc with rfl|oldB
  · exact (mem_erase.mp oldA).1 rfl
  exact disjoint_left.mp dis (mem_of_mem_erase oldA) (mem_of_mem_erase oldB)

/-- Any global injective resource assignment survives this exchange. -/
theorem exchange_resources {R : Type*} (resource : E → R)
    (ha : a ∈ A) (he : e ∈ B) (inj : Set.InjOn resource ((A ∪ B : Finset E) : Set E)) :
    Set.InjOn resource ((insert e (A.erase a) ∪ insert a (B.erase e) : Finset E) : Set E) := by
  rw [exchange_union ha he]
  exact inj

/-- Reconnect the two components of a deleted tree edge with an actual active
replacement. The separation condition also proves that the replacement label
was not already selected. -/
theorem Tree.replace_edge (h : Tree G T) (ha : a ∈ T) (active : G.active e)
    (apart : ¬G.Linked (T.erase a) (G.left e) (G.right e)) :
    Tree G (insert e (T.erase a)) := by
  have conn := connected_insert_of_two active (h.count_erase ha) apart
  refine tree_of_connected_card h.live ?_ conn ?_
  · intro b hb
    rcases mem_insert.mp hb with rfl|old
    · exact active
    exact h.valid b (mem_of_mem_erase old)
  have fresh : e ∉ T.erase a := by
    intro old
    exact apart (fun f hf => hf e old active)
  rw [card_insert_of_notMem fresh]
  have size := h.card
  have erase := card_erase_add_one ha
  omega

omit [DecidableEq V] in
/-- For any root, deleting a selected edge separates that root from at least
one of the edge's endpoints. This is the endpoint choice used when a resource
offering the helper is redirected toward the helper. -/
theorem Tree.root_separated (h : Tree G T) (ha : a ∈ T) (root : V) :
    ¬G.Linked (T.erase a) root (G.left a) ∨
      ¬G.Linked (T.erase a) root (G.right a) := by
  by_contra neither
  push Not at neither
  apply h.ends_unlinked ha
  intro f hf
  exact (neither.1 f hf).symm.trans (neither.2 f hf)

/-- Add an actual edge while retaining a specified protected subset. If the
protected edges alone do not link the new endpoints, a critical edge outside
that subset can be removed. This supplies the spoke-increasing move without
choosing an arbitrary edge on a cycle. -/
theorem Tree.exchange_avoiding (h : Tree G T) (active : G.active e)
    (F : Finset E) (apart : ¬G.Linked F (G.left e) (G.right e)) :
    ∃ a ∈ T, a ∉ F ∧ Tree G (insert e (T.erase a)) := by
  classical
  let P := T.filter fun a => ¬G.Linked (T.erase a) (G.left e) (G.right e)
  let S := T.filter fun a => G.Linked (T.erase a) (G.left e) (G.right e)
  have pe : P = T \ S := by
    ext a
    simp only [P,S,mem_filter,mem_sdiff]
    tauto
  have path : G.Linked P (G.left e) (G.right e) := by
    rw [pe]
    exact linked_erase_set h active S (fun a ha => (mem_filter.mp ha).2)
  have escape : ∃ a ∈ P, a ∉ F := by
    by_contra none
    push Not at none
    exact apart (linked_mono none path)
  obtain ⟨a,ha,out⟩ := escape
  obtain ⟨ina,critical⟩ := mem_filter.mp ha
  exact ⟨a,ina,out,h.replace_edge ina active critical⟩

/-- Delete one prescribed vertex, retaining the original labelled endpoints. -/
def deleteVertex (G : Graph E V) (root : V) : Graph E V where
  nodes := G.nodes.erase root
  left := G.left
  right := G.right
  active e := G.active e ∧ G.left e ≠ root ∧ G.right e ≠ root
  valid e he := ⟨mem_erase.mpr ⟨he.2.1,(G.valid e he.1).1⟩,
    mem_erase.mpr ⟨he.2.2,(G.valid e he.1).2⟩⟩

/-- Prune an actual leaf and its unique incident edge. This changes the
prescribed vertex set; it does not merely discard a label from the edge set. -/
theorem Tree.prune_leaf (h : Tree G T) (ha : a ∈ T) (root : V)
    (left : G.left a = root) (right : G.right a ≠ root)
    (only : ∀ b ∈ T.erase a, G.left b ≠ root ∧ G.right b ≠ root) :
    Tree (deleteVertex G root) (T.erase a) := by
  have root_in : root ∈ G.nodes := left ▸ (G.valid a (h.valid a ha)).1
  have terminal : G.right a ∈ G.nodes.erase root :=
    mem_erase.mpr ⟨right,(G.valid a (h.valid a ha)).2⟩
  have conn : (deleteVertex G root).Connected (T.erase a) := by
    intro x hx y hy f hf
    let extend := fun v => if v = root then f (G.right a) else f v
    have same := h.connected x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) extend (by
      intro b hb act
      by_cases eq : b = a
      · subst b
        simp only [extend,left,if_pos rfl,if_neg right]
      have rem := mem_erase.mpr ⟨eq,hb⟩
      have away := only b rem
      have linked := hf b rem ⟨act,away⟩
      simpa only [extend,deleteVertex,if_neg away.1,if_neg away.2] using linked)
    simpa only [extend,if_neg (mem_erase.mp hx).1,if_neg (mem_erase.mp hy).1] using same
  refine tree_of_connected_card ⟨G.right a,terminal⟩ ?_ conn ?_
  · intro b hb
    exact ⟨h.valid b (mem_of_mem_erase hb),only b hb⟩
  change (T.erase a).card + 1 = (G.nodes.erase root).card
  have edge_card := card_erase_add_one ha
  have node_card := card_erase_add_one root_in
  have size := h.card
  omega

/-- Attach a leaf using a specified actual edge. This permits a helper-free
tree to be compared with a helper tree using a common temporary leaf edge. -/
theorem attach_leaf {root : V} (h : Tree (deleteVertex G root) T) (active : G.active a)
    (left : G.left a = root) (right : G.right a ≠ root) :
    Tree G (insert a T) := by
  have root_in : root ∈ G.nodes := left ▸ (G.valid a active).1
  have terminal : G.right a ∈ (deleteVertex G root).nodes :=
    mem_erase.mpr ⟨right,(G.valid a active).2⟩
  have fresh : a ∉ T := by
    intro ha
    exact (h.valid a ha).2.1 left
  have conn : G.Connected (insert a T) := by
    intro x hx y hy f hf
    have link : ∀ v ∈ G.nodes, f v = f (G.right a) := by
      intro v hv
      by_cases eq : v = root
      · have edge := hf a (mem_insert_self _ _) active
        simpa only [eq,left] using edge
      apply h.connected v (mem_erase.mpr ⟨eq,hv⟩) (G.right a) terminal f
      intro b hb act
      exact hf b (mem_insert_of_mem hb) act.1
    exact (link x hx).trans (link y hy).symm
  refine tree_of_connected_card ⟨root,root_in⟩ ?_ conn ?_
  · intro b hb
    rcases mem_insert.mp hb with rfl|old
    · exact active
    exact (h.valid b old).1
  rw [card_insert_of_notMem fresh]
  have size := h.card
  have node_card := card_erase_add_one root_in
  change T.card + 1 = (G.nodes.erase root).card at size
  omega

end
end Extensions.TreeExchange
