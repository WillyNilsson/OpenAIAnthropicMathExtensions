import Extensions.Astra0070

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {A Q : Type}

def sparseRead (δ : A → Q → Q) (q : Q) (l : List A) : Q :=
  l.foldl (fun s a => δ a s) q

theorem sparseRead_append (δ : A → Q → Q) (q : Q) (u v : List A) :
    sparseRead δ q (u ++ v) = sparseRead δ (sparseRead δ q u) v := by
  simp only [sparseRead,List.foldl_append]

def SparseWord (D : A → Prop) (l : List A) : Prop :=
  ∀ a ∈ l, D a

theorem SparseWord.append {D : A → Prop} {u v : List A}
    (hu : SparseWord D u) (hv : SparseWord D v) :
    SparseWord D (u ++ v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

def SparseBlocked (δ : A → Q → Q) (D : A → Prop)
    (hit : Q → Prop) (q : Q) : Prop :=
  ¬ ∃ l, SparseWord D l ∧ hit (sparseRead δ q l)

theorem SparseBlocked.after {δ : A → Q → Q} {D : A → Prop}
    {hit : Q → Prop} {q : Q} {l : List A}
    (h : SparseBlocked δ D hit q) (hl : SparseWord D l) :
    SparseBlocked δ D hit (sparseRead δ q l) := by
  rintro ⟨v,hv,he⟩
  exact h ⟨l ++ v,hl.append hv,by rw [sparseRead_append]; exact he⟩

def SparseResolved (δ : A → Q → Q) (D : A → Prop)
    (hit : Q → Prop) (q : Q) (l : List A) : Prop :=
  (∃ u v, l = u ++ v ∧ hit (sparseRead δ q u)) ∨
    SparseBlocked δ D hit (sparseRead δ q l)

theorem SparseResolved.extend {δ : A → Q → Q} {D : A → Prop}
    {hit : Q → Prop} {q : Q} {l v : List A}
    (h : SparseResolved δ D hit q l) (hv : SparseWord D v) :
    SparseResolved δ D hit q (l ++ v) := by
  rcases h with ⟨u,w,rfl,hu⟩ | hb
  · exact Or.inl ⟨u,w ++ v,List.append_assoc _ _ _,hu⟩
  · right
    rw [sparseRead_append]
    exact hb.after hv

theorem sparseForce [Fintype Q] (δ : A → Q → Q) (D : A → Prop)
    (hit : Q → Prop) :
    ∃ l, SparseWord D l ∧ ∀ q, SparseResolved δ D hit q l := by
  have aux (s : List Q) :
      ∃ l, SparseWord D l ∧ ∀ q ∈ s, SparseResolved δ D hit q l := by
    induction s with
    | nil => exact ⟨[],by simp [SparseWord],by simp⟩
    | cons q s ih =>
      obtain ⟨l,hl,ok⟩ := ih
      by_cases hb : SparseBlocked δ D hit (sparseRead δ q l)
      · refine ⟨l,hl,fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inr hb
        · exact ok r hr
      · obtain ⟨v,hv,he⟩ := not_not.mp hb
        refine ⟨l ++ v,hl.append hv,fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · left
          exact ⟨l ++ v,[],(List.append_nil _).symm,
            by rw [sparseRead_append]; exact he⟩
        · exact (ok r hr).extend hv
  obtain ⟨l,hl,ok⟩ := aux Finset.univ.toList
  exact ⟨l,hl,fun q => ok q (by simp)⟩

def SparseOccurs (w : ℕ → A) (t : ℕ) (l : List A) : Prop :=
  ∀ i (hi : i < l.length), w (t+i) = l[i]

def SparseRich (w : ℕ → A) (D : A → Prop) : Prop :=
  ∀ l, SparseWord D l → ∀ n, ∃ t ≥ n, SparseOccurs w t l

theorem sparseRead_occurs (δ : A → Q → Q) (q : Q)
    {w : ℕ → A} {t : ℕ} {l : List A} (h : SparseOccurs w t l) :
    sparseRead δ (Runs.state δ q w t) l =
      Runs.state δ q w (t + l.length) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    have first : w t = a := h 0 (by simp)
    have later : SparseOccurs w (t+1) l := by
      intro i hi
      have e := h (i+1) (by simpa using hi)
      rw [show t+1+i = t+(i+1) by omega]
      simpa only [List.getElem_cons_succ] using e
    have len : t + (a :: l).length = t+1+l.length := by
      rw [List.length_cons]
      omega
    rw [len]
    change sparseRead δ (δ a (Runs.state δ q w t)) l = _
    rw [← first,← Runs.state_next δ q w t]
    exact ih later

theorem sparseNegative [Fintype Q] (δ : A → Q → Q) (q : Q)
    (hit : Q → Prop) (w : ℕ → A) (D : A → Prop) (E : ℕ → A → Prop)
    (rich : SparseRich w D)
    (safe : ∀ t i, t ≤ i → E t (w i))
    (stable : ∃ k, ∀ t ≥ k, ∀ a, E t a → D a) (N : ℕ) :
    (∀ i, ¬ hit (Runs.state δ q w i)) ↔
      ∃ t ≥ N, (∀ i < t, ¬ hit (Runs.state δ q w i)) ∧
        ∃ S : Q → Prop, S (Runs.state δ q w t) ∧
          (∀ r, S r → ¬ hit r) ∧
          ∀ r, S r → ∀ a, E t a → S (δ a r) := by
  constructor
  · intro never
    obtain ⟨k,hk⟩ := stable
    obtain ⟨l,hl,force⟩ := sparseForce δ D hit
    obtain ⟨t,ht,ho⟩ := rich l hl (max N k)
    rcases force (Runs.state δ q w t) with ⟨u,v,rfl,hu⟩ | hb
    · have occ : SparseOccurs w t u := by
        intro i hi
        have e := ho i (by rw [List.length_append]; omega)
        rw [List.getElem_append_left hi] at e
        exact e
      rw [sparseRead_occurs δ q occ] at hu
      exact (never _ hu).elim
    · rw [sparseRead_occurs δ q ho] at hb
      refine ⟨t+l.length,by omega,fun i _ => never i,
        SparseBlocked δ D hit,hb,?_,?_⟩
      · intro r hr he
        exact hr ⟨[],by simp [SparseWord],he⟩
      · intro r hr a ha
        have ha' := hk (t+l.length) (by omega) a ha
        exact hr.after (l := [a]) (by simpa [SparseWord] using ha')
  · rintro ⟨t,_,prior,S,hs,avoid,closed⟩ i
    by_cases hi : i < t
    · exact prior i hi
    · apply avoid
      have hle := Nat.le_of_not_gt hi
      clear hi
      induction i, hle using Nat.le_induction with
      | base => exact hs
      | succ j hj ih =>
        rw [Runs.state_next]
        exact closed _ ih _ (safe t j hj)

end
end FixedQuery.Astra
