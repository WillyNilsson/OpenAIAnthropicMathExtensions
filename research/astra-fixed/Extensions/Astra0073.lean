import Extensions.Astra0072

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {A Q X : Type}

structure SparseTour (v : ℕ → Q) (w : ℕ → A) (D : A → Prop)
    (s t : ℕ) : Prop where
  lt : s < t
  back : v t = v s
  cover : ∀ i, s ≤ i → i < t → ∀ a, D a →
    ∃ j, s ≤ j ∧ j < t ∧ v j = v i ∧ w j = a

theorem sparseTours [Fintype Q] (δ : A → Q → Q) (q : Q)
    (w : ℕ → A) (D : A → Prop) (fin : Set.Finite {a | D a})
    (rich : SparseRich w D) (tail : ∃ k, ∀ i ≥ k, D (w i)) :
    ∃ N, ∀ s ≥ N, ∃ t, SparseTour (Runs.state δ q w) w D s t := by
  let : Fintype {a // D a} := fin.fintype
  let v := Runs.state δ q w
  obtain ⟨N,hN⟩ := sparseEventual v
  refine ⟨N,fun s hs => ?_⟩
  have edge (p : Q × {a // D a}) :
      ∃ j, s ≤ j ∧ (Runs.recurrent v p.1 → v j = p.1 ∧ w j = p.2.val) := by
    by_cases hr : Runs.recurrent v p.1
    · obtain ⟨j,hj,he⟩ := ((sparseEdge δ q w D rich tail p.1 p.2.val).mpr
        ⟨hr,p.2.property⟩) s
      exact ⟨j,hj,fun _ => Prod.mk.inj he⟩
    · exact ⟨s,le_rfl,fun h => (hr h).elim⟩
  choose k hk using edge
  obtain ⟨t,ht,he⟩ := hN s hs (max s (Finset.univ.sup k) + 1)
  refine ⟨t,⟨by omega,he,?_⟩⟩
  intro i hi _ a ha
  let p : Q × {a // D a} := (v i,⟨a,ha⟩)
  have hb : k p ≤ Finset.univ.sup k :=
    Finset.le_sup (f := k) (Finset.mem_univ p)
  exact ⟨k p,(hk p).1,by omega,(hk p).2 (hN i (hs.trans hi))⟩

variable {δ : A → Q → Q} {q : Q} {w : ℕ → A} {D : A → Prop} {s t : ℕ}

theorem SparseTour.traps (h : SparseTour (Runs.state δ q w) w D s t)
    (tail : ∀ i ≥ s, D (w i)) (i : ℕ) (hi : s ≤ i) :
    ∃ j, s ≤ j ∧ j < t ∧ Runs.state δ q w j = Runs.state δ q w i := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨s,le_rfl,h.lt,rfl⟩
  | succ i hi ih =>
    obtain ⟨j,hj,hjt,he⟩ := ih
    obtain ⟨u,hu,hut,eq,hw⟩ := h.cover j hj hjt _ (tail i hi)
    have next : Runs.state δ q w (u+1) = Runs.state δ q w (i+1) := by
      rw [Runs.state_next,Runs.state_next,eq,he,hw]
    by_cases last : u+1 = t
    · rw [last,h.back] at next
      exact ⟨s,le_rfl,h.lt,next⟩
    · exact ⟨u+1,by omega,by omega,next⟩

theorem SparseTour.replay (h : SparseTour (Runs.state δ q w) w D s t)
    (tail : ∀ i ≥ s, D (w i)) (i : ℕ) (hi : s ≤ i) :
    ∃ j, s ≤ j ∧ j < t ∧ Runs.state δ q w j = Runs.state δ q w i ∧
      w j = w i := by
  obtain ⟨u,hu,hut,he⟩ := h.traps tail i hi
  obtain ⟨j,hj,hjt,eq,hw⟩ := h.cover u hu hut _ (tail i hi)
  exact ⟨j,hj,hjt,eq.trans he,hw⟩

theorem SparseTour.recurrent [Fintype Q]
    (h : SparseTour (Runs.state δ q w) w D s t)
    (rich : SparseRich w D) (tail : ∀ i ≥ s, D (w i)) :
    ∀ i ≥ s, Runs.recurrent (Runs.state δ q w) (Runs.state δ q w i) := by
  have advance (i : ℕ) (hi : s ≤ i)
      (hr : Runs.recurrent (Runs.state δ q w) (Runs.state δ q w i)) :
      ∀ j ≥ i, Runs.recurrent (Runs.state δ q w) (Runs.state δ q w j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hr
    | succ j hj ih =>
      intro n
      obtain ⟨u,hu,he⟩ := ((sparseEdge δ q w D rich ⟨s,tail⟩
        (Runs.state δ q w j) (w j)).mpr ⟨ih,tail j (hi.trans hj)⟩) n
      obtain ⟨eq,hw⟩ := Prod.mk.inj he
      refine ⟨u+1,by omega,?_⟩
      rw [Runs.state_next,Runs.state_next,eq,hw]
  obtain ⟨m,hm⟩ := sparseEventual (Runs.state δ q w)
  obtain ⟨u,hu,hut,he⟩ := h.traps tail (max s m) (le_max_left _ _)
  have hr := hm (max s m) (le_max_right _ _)
  rw [← he] at hr
  have ht := advance u hu hr t hut.le
  rw [h.back] at ht
  exact advance s le_rfl ht

theorem SparseTour.observation [Fintype Q]
    (h : SparseTour (Runs.state δ q w) w D s t)
    (rich : SparseRich w D) (tail : ∀ i ≥ s, D (w i))
    (seen : A → Q → Prop) :
    (∀ n, ∃ i ≥ n, seen (w i) (Runs.state δ q w i)) ↔
      ∃ i, s ≤ i ∧ i < t ∧ seen (w i) (Runs.state δ q w i) := by
  constructor
  · intro often
    obtain ⟨i,hi,hseen⟩ := often s
    obtain ⟨j,hj,hjt,he,hw⟩ := h.replay tail i hi
    exact ⟨j,hj,hjt,by rw [he,hw]; exact hseen⟩
  · rintro ⟨i,hi,_,hseen⟩
    exact (sparseObservation δ q w D rich ⟨s,tail⟩ seen).mpr
      ⟨_,h.recurrent rich tail i hi,_,tail i hi,hseen⟩

theorem SparseTour.interior [Fintype Q]
    (h : SparseTour (Runs.state δ q w) w D s t)
    (rich : SparseRich w D) (tail : ∀ i ≥ s, D (w i))
    (cut : ℕ → ℕ) (grow : ∀ i, i ≤ cut i)
    (v : ℕ → X) (seen : A → Q → X → Prop)
    (spec : ∀ i x, seen (w i) (Runs.state δ q w i) x ↔
      ∃ j, cut i ≤ j ∧ j < cut (i+1) ∧ v j = x) :
    Runs.recurrent v = fun x =>
      ∃ i, s ≤ i ∧ i < t ∧ seen (w i) (Runs.state δ q w i) x := by
  funext x
  apply propext
  exact (sparseInterior δ q w D rich ⟨s,tail⟩ cut grow v seen spec x).trans
    ((sparseObservation δ q w D rich ⟨s,tail⟩ (fun a r => seen a r x)).symm.trans
      (h.observation rich tail (fun a r => seen a r x)))

theorem sparseTour_negative [Fintype Q] (δ : A → Q → Q) (q : Q)
    (w : ℕ → A) (D : A → Prop) (E : ℕ → A → Prop)
    (fin : Set.Finite {a | D a}) (rich : SparseRich w D)
    (safe : ∀ s i, s ≤ i → E s (w i))
    (stable : ∃ k, ∀ s ≥ k, ∀ a, E s a → D a)
    (hit : A → Q → Prop) (N : ℕ) :
    (∀ i, ¬ hit (w i) (Runs.state δ q w i)) ↔
      ∃ s ≥ N, ∃ t, SparseTour (Runs.state δ q w) w (E s) s t ∧
        ∀ i < t, ¬ hit (w i) (Runs.state δ q w i) := by
  constructor
  · intro never
    obtain ⟨k,hk⟩ := stable
    have tail : ∀ i ≥ k, D (w i) :=
      fun i hi => hk k le_rfl _ (safe k i hi)
    obtain ⟨m,hm⟩ := sparseTours δ q w D fin rich ⟨k,tail⟩
    let u := max N (max k m)
    obtain ⟨t,ht⟩ := hm u (by unfold u; omega)
    refine ⟨u,by unfold u; omega,t,⟨ht.lt,ht.back,?_⟩,fun i _ => never i⟩
    intro i hi hit' a ha
    exact ht.cover i hi hit' a (hk u (by unfold u; omega) a ha)
  · rintro ⟨u,_,v,h,prior⟩ i
    by_cases hi : i < u
    · exact prior i (hi.trans h.lt)
    obtain ⟨j,_,hj,he,hw⟩ := h.replay (safe u) i (Nat.le_of_not_gt hi)
    intro hh
    exact prior j hj (by rw [he,hw]; exact hh)

end
end FixedQuery.Astra
