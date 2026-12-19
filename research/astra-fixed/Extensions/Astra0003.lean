import Extensions.Astra0002

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {Q R : Type} [DecidableEq Q] [DecidableEq R]

theorem ageFold_map (f : Q → R) (K L : List Q) (A : List R) :
    ((K.foldl agePush L).map f).foldl agePush A =
      (K.map f).foldl agePush ((L.map f).foldl agePush A) := by
  induction K generalizing L with
  | nil => rfl
  | cons x K ih =>
    have hp : ((agePush L x).map f).foldl agePush A =
        agePush ((L.map f).foldl agePush A) (f x) := by
      by_cases hx : x ∈ L
      · have hm : f x ∈ (L.map f).foldl agePush A :=
          ((ageFold_spec A (L.map f)).2.2.1 _).mpr
            (.inr (List.mem_map.mpr ⟨x,hx,rfl⟩))
        simp only [agePush, if_pos hx, if_pos hm]
      · rw [show agePush L x = L ++ [x] by simp [agePush,hx],
          List.map_append, List.foldl_append]
        rfl
    rw [List.foldl_cons, ih, hp, List.map_cons, List.foldl_cons]

structure AgeHistory (δ : ℕ → Q → Q) (born : ℕ → Q)
    (L : ℕ → List Q) (v : ℕ → ℕ → Q) : Prop where
  initial : L 0 = []
  step : ∀ t, L (t+1) = ageNext (δ t) (born t) (L t)
  birth : ∀ k, v k (k+1) = born k
  path : ∀ k t, k < t → v k (t+1) = δ t (v k t)

variable {δ : ℕ → Q → Q} {born : ℕ → Q} {L : ℕ → List Q}
  {v : ℕ → ℕ → Q}

def agePrefix (v : ℕ → ℕ → Q) (n t : ℕ) : List Q :=
  ((List.range n).map (fun k => v k t)).foldl agePush []

theorem age_history_fold (h : AgeHistory δ born L v) (t : ℕ) :
    L t = agePrefix v t t := by
  induction t with
  | zero => exact h.initial
  | succ t ih =>
    have he : ((List.range t).map (fun k => v k t)).map (δ t) =
        (List.range t).map (fun k => v k (t+1)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro k hk
      exact (h.path k t (List.mem_range.mp hk)).symm
    rw [h.step, ageNext, ih, agePrefix, List.foldl_append, ageFold_map,
      he, agePrefix, List.range_succ, List.map_append, List.foldl_append,
      List.map_cons, List.map_nil, h.birth]
    rfl

theorem age_history_mem (h : AgeHistory δ born L v) (t : ℕ) (x : Q) :
    x ∈ L t ↔ ∃ k < t, v k t = x := by
  rw [age_history_fold h, agePrefix, (ageFold_spec [] _).2.2.1]
  simp [List.mem_map]

theorem age_history_prefix (h : AgeHistory δ born L v) {n t : ℕ} (ht : n ≤ t) :
    ∃ K, L t = agePrefix v n t ++ K := by
  have hr : ∃ J, List.range t = List.range n ++ J := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨[], by simp⟩
    | succ t _ ih =>
      obtain ⟨J,hJ⟩ := ih
      exact ⟨J ++ [t], by rw [List.range_succ,hJ,List.append_assoc]⟩
  obtain ⟨J,hJ⟩ := hr
  rw [age_history_fold h, agePrefix, hJ, List.map_append, List.foldl_append]
  exact (ageFold_spec (agePrefix v n t) (J.map (fun k => v k t))).1

theorem age_follow (h : AgeHistory δ born L v) (i : ℕ)
    (occupied : Runs.recurrent (fun t => ((L t)[i]?).isSome) true)
    (quiet : ¬ Runs.recurrent (fun t => ageLost (δ t) (L t) (L (t+1)) i) true) :
    ∃ k N, k < N ∧ ∀ t ≥ N, (L t)[i]? = some (v k t) := by
  unfold Runs.recurrent at quiet
  obtain ⟨s,hs⟩ := not_forall.mp quiet
  obtain ⟨N,hN,ho⟩ := occupied s
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ho
  obtain ⟨k,hk,rfl⟩ := (age_history_mem h N x).mp (List.mem_of_getElem? hx)
  refine ⟨k,N,hk,?_⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hx
  | succ t ht ih =>
    rw [h.path k t (hk.trans_le ht)]
    by_contra hn
    apply hs
    refine ⟨t,hN.trans ht,?_⟩
    simp [ageLost,ih,hn]

def AgeWidth (v : ℕ → ℕ → Q) (w : ℕ) : Prop :=
  ∀ n N, ∃ t ≥ N, (agePrefix v n t).length ≤ w

theorem age_history_rank (h : AgeHistory δ born L v) {w : ℕ}
    (width : AgeWidth v w) (k : ℕ) :
    ∃ i < w, ∃ N, k < N ∧ ∀ t ≥ N, (L t)[i]? = some (v k t) ∧
      ageLost (δ t) (L t) (L (t+1)) i = false := by
  have hm : v k (k+1) ∈ L (k+1) :=
    (age_history_mem h _ _).mpr ⟨k,Nat.lt_succ_self _,rfl⟩
  obtain ⟨i,N,hN,stable⟩ :=
    age_persistent δ born L h.step (v k) (k+1) hm
      (fun t ht => h.path k t ht)
  refine ⟨i,?_,N,hN,stable⟩
  obtain ⟨t,ht,hw⟩ := width (k+1) N
  have hp : v k t ∈ agePrefix v (k+1) t := by
    rw [agePrefix, (ageFold_spec [] _).2.2.1]
    exact .inr (List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩)
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨K,hK⟩ := age_history_prefix h (hN.trans ht)
  have e : (L t)[j]? = some (v k t) := by
    rw [hK,List.getElem?_append_left hj,List.getElem?_eq_getElem hj,ej]
  have hd : (L t).Nodup := by
    rw [age_history_fold h, agePrefix]
    exact (ageFold_spec [] _).2.2.2 (by simp)
  rw [ageRank_unique hd (stable t ht).1 e]
  exact hj.trans_le hw

end
end FixedQuery.Astra
