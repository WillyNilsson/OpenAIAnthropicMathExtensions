import Extensions.Astra0103

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Local

variable {I V : Type} {B : Blocks I}

def EchoPatch.Tint (E : EchoPatch B) (c : Color B) : Prop :=
  ∀ k, E.lo+c.height ≤ k → k+c.height < E.hi →
    c.bit E.src k = c.bit E.dst (E.shift+k)

def EchoPatch.Words (E : EchoPatch B) {V : Type} : Test B V → Prop
  | .top | .le _ _ => True
  | .bit c _ => E.Tint c
  | .neg p => EchoPatch.Words E p
  | .conj p q => EchoPatch.Words E p ∧ EchoPatch.Words E q
  | .ex p => EchoPatch.Words E p

variable (E : EchoPatch B)

theorem EchoPatch.leAdd (a b : V) (r : ℕ) :
    E.Words (Word.leAdd a b r) := by
  induction r generalizing V with
  | zero => trivial
  | succ r ih => exact ⟨trivial,ih none (some b)⟩

theorem EchoPatch.exactAdd (a b : V) (r : ℕ) :
    E.Words (Word.exactAdd a b r) := by
  cases r with
  | zero => exact ⟨trivial,trivial⟩
  | succ r => exact ⟨E.leAdd _ _ _,E.leAdd _ _ _⟩

theorem EchoPatch.close (r : ℕ) (s : List V) :
    E.Words (Word.close r s) := by
  induction s with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨E.leAdd _ _ _,E.leAdd _ _ _⟩,ih⟩

theorem EchoPatch.guard {r : ℕ} (o : Offset r) (a : V) :
    E.Words (o.guard a) := by
  unfold Offset.guard
  split <;> exact E.exactAdd _ _ _

def EchoPatch.SafeLits (L : List (Lit B V)) : Prop :=
  ∀ a ∈ L, E.Moves a.atom.height a.atom

def EchoPatch.SafeClause (c : Clause B V) : Prop :=
  E.Words c.word ∧ E.SafeLits c.lits

def EchoPatch.SafeDNF (d : DNF B V) : Prop :=
  ∀ c ∈ d, E.SafeClause c

def EchoPatch.SafeBranch (d : Branch B V) : Prop :=
  E.Words d.word ∧ E.SafeLits d.outside ∧ E.SafeLits d.inside

theorem EchoPatch.inner_moves {L : Inner B V} (h : E.SafeLits L) :
    E.MovesLits L.height L := by
  intro a ha
  exact E.moves_mono (bound_ge (fun z => z.atom.height) L a ha) (h a ha)

theorem EchoPatch.safe_cons {a : Lit B V} {L : List (Lit B V)}
    (ha : E.Moves a.atom.height a.atom) (h : E.SafeLits L) :
    E.SafeLits (a :: L) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact h b hb

theorem EchoPatch.safe_conj {d e : DNF B V}
    (hd : E.SafeDNF d) (he : E.SafeDNF e) : E.SafeDNF (DNF.conj d e) := by
  intro c hc
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨wu,au⟩ := hd u hu
  obtain ⟨wv,av⟩ := he v hv
  refine ⟨⟨wu,wv⟩,?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (au a) (av a)

theorem EchoPatch.safe_reject {c : Clause B V} (h : E.SafeClause c) :
    E.SafeDNF (DNF.reject c) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact ⟨h.1,by simp [SafeLits]⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    refine ⟨trivial,?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact h.2 a ha

theorem EchoPatch.safe_neg {d : DNF B V} (hd : E.SafeDNF d) :
    E.SafeDNF (DNF.neg d) := by
  induction d with
  | nil => simp [DNF.neg,SafeDNF,SafeClause,Words,SafeLits]
  | cons c t ih =>
    rw [DNF.neg]
    exact E.safe_conj (E.safe_reject (hd c (by simp)))
      (ih fun a ha => hd a (List.mem_cons_of_mem _ ha))

theorem EchoPatch.safe_extend {d : Branch B V} (hd : E.SafeBranch d)
    (r : ℕ) {a : Lit B (Option V)} (ha : E.Moves a.atom.height a.atom) :
    ∀ e ∈ d.extend r a, E.SafeBranch e := by
  intro e he
  unfold Branch.extend at he
  dsimp only at he
  split at he
  next =>
    split at he
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨hd.1,hd.2.1,E.safe_cons ha hd.2.2⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hd.1,hd.2.1,E.safe_cons ha hd.2.2⟩
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨⟨E.close _ _,hd.1⟩,hd.2⟩
  next h =>
    obtain rfl := List.mem_singleton.mp he
    exact ⟨hd.1,E.safe_cons (E.lower h ha) hd.2.1,hd.2.2⟩

theorem EchoPatch.safe_split {w : Test B (Option V)} (hw : E.Words w)
    (r : ℕ) {L : Inner B V} (h : E.SafeLits L) :
    ∀ d ∈ Branch.splitAll w r L, E.SafeBranch d := by
  induction L with
  | nil => simp [Branch.splitAll,SafeBranch,SafeLits,hw]
  | cons a t ih =>
    intro d hd
    obtain ⟨e,he,hd⟩ := List.mem_flatMap.mp hd
    have hg := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) e he
    exact E.safe_extend hg r (h a (by simp)) d hd

theorem EchoPatch.safe_branch_project {d : Branch B V}
    (hd : E.SafeBranch d) (r : ℕ) : E.SafeDNF (d.project r) := by
  have moves := E.inner_moves hd.2.2
  unfold Branch.project
  split
  next h =>
    intro c he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨hd.1,E.color moves r h⟩,hd.2.1⟩
  next a _ h =>
    intro c he
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp he
    exact ⟨⟨hd.1,E.guard o a⟩,
      E.safe_cons (E.project moves r a (by simp [h]) o) hd.2.1⟩

theorem EchoPatch.safe_project {d : DNF B (Option V)} (hd : E.SafeDNF d) :
    E.SafeDNF (DNF.project d) := by
  intro c hc
  obtain ⟨e,he,hc'⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,a⟩ := hd e he
  unfold Clause.project at hc'
  obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp hc'
  exact E.safe_branch_project (E.safe_split w _ a f hf) _ c he'

def EchoPatch.Preserves (F : EchoPatch B) {V : Type} : Formula B V → Prop
  | .atom a => F.Moves a.height a
  | .word w => F.Words w
  | .neg p => EchoPatch.Preserves F p
  | .conj p q => EchoPatch.Preserves F p ∧ EchoPatch.Preserves F q
  | .ex p => EchoPatch.Preserves F p

theorem EchoPatch.normalize {p : Formula B V} (hp : E.Preserves p) :
    E.SafeDNF p.normalize := by
  induction p with
  | word w =>
    simp [Preserves] at hp
    simp [Formula.normalize,SafeDNF,SafeClause,SafeLits,hp]
  | atom a =>
    simp [Preserves] at hp
    simp [Formula.normalize,SafeDNF,SafeClause,SafeLits,Words,hp]
  | neg _ ih => exact E.safe_neg (ih hp)
  | conj _ _ ih jh => exact E.safe_conj (ih hp.1) (jh hp.2)
  | ex _ ih => exact E.safe_project (ih hp)

theorem EchoPatch.sentence {d : DNF B Empty} (hd : E.SafeDNF d) :
    E.Words (DNF.sentence d) := by
  induction d with
  | nil => trivial
  | cons c t ih =>
    exact ⟨(hd c (by simp)).1,ih (fun b hb => hd b (List.mem_cons_of_mem _ hb))⟩

theorem EchoPatch.number {p : Test B V} (hp : E.Words p) :
    ∀ a, E.Tint ((Code.number p).colors a) := by
  induction p with
  | top => exact fun a => Fin.elim0 a
  | le _ _ => exact fun a => Fin.elim0 a
  | bit _ _ => exact fun _ => hp
  | neg _ ih => exact ih hp
  | ex _ ih => exact ih hp
  | conj p q ih jh =>
    rw [Code.number,Code.combine]
    apply Fin.addCases
    · intro a
      simp only [Fin.addCases_left]
      exact ih hp.1 a
    · intro a
      simp only [Fin.addCases_right]
      exact jh hp.2 a

theorem EchoPatch.compile_word {p : Formula B Empty} (hp : E.Preserves p)
    (k : ℕ) (lo : E.lo+(compile p).height ≤ k)
    (hi : k+(compile p).height < E.hi) :
    (compile p).word E.src k = (compile p).word E.dst (E.shift+k) := by
  have colors : ∀ a, E.Tint ((compile p).colors a) :=
    E.number (E.sentence (E.normalize hp))
  funext a
  have le : ((compile p).colors a).height ≤ (compile p).height :=
    bound_ge (fun z => ((compile p).colors z).height) _ a (List.mem_finRange a)
  exact colors a k (by omega) (by omega)

end
end FixedQuery.Astra
