import Extensions.Astra0001

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {Q : Type}

theorem ageRank_lt {L : List Q} {i : ℕ} {x : Q} (h : L[i]? = some x) :
    i < L.length := by
  by_contra hn
  rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at h
  contradiction

theorem ageRank_unique {L : List Q} (hn : L.Nodup) {i j : ℕ} {x : Q}
    (hi : L[i]? = some x) (hj : L[j]? = some x) : i = j := by
  have li := ageRank_lt hi
  have lj := ageRank_lt hj
  rw [List.getElem?_eq_getElem li] at hi
  rw [List.getElem?_eq_getElem lj] at hj
  have he : L[i] = L[j] := Option.some.inj (hi.trans hj.symm)
  have sep := List.pairwise_iff_getElem.mp
    (show L.Pairwise (fun a b => a ≠ b) from hn)
  rcases lt_trichotomy i j with h|h|h
  · exact (sep i j li lj h he).elim
  · exact h
  · exact (sep j i lj li h he.symm).elim

variable [DecidableEq Q]

def agePush (L : List Q) (x : Q) : List Q :=
  if x ∈ L then L else L ++ [x]

theorem ageFold_spec (L K : List Q) :
    (∃ R, K.foldl agePush L = L ++ R) ∧
    (K.foldl agePush L).length ≤ L.length + K.length ∧
    (∀ q, q ∈ K.foldl agePush L ↔ q ∈ L ∨ q ∈ K) ∧
    (L.Nodup → (K.foldl agePush L).Nodup) := by
  induction K generalizing L with
  | nil => exact ⟨⟨[], by simp⟩, by simp, fun _ => by simp, fun h => h⟩
  | cons x K ih =>
    rw [List.foldl_cons]
    obtain ⟨⟨R,hr⟩,hl,hm,hn⟩ := ih (agePush L x)
    by_cases hx : x ∈ L
    · simp only [agePush, if_pos hx] at hr hl hm hn ⊢
      refine ⟨⟨R,hr⟩, ?_, ?_, hn⟩
      · rw [List.length_cons]
        omega
      · intro q
        rw [hm, List.mem_cons]
        constructor
        · rintro (h|h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h|rfl|h)
          · exact .inl h
          · exact .inl hx
          · exact .inr h
    · simp only [agePush, if_neg hx] at hr hl hm hn ⊢
      refine ⟨⟨x :: R, by simpa using hr⟩, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
        omega
      · intro q
        rw [hm, List.mem_append, List.mem_singleton, List.mem_cons, or_assoc]
      · intro hd
        apply hn
        have hs : (x :: L.reverse).Nodup := by simp [hx, hd]
        have hrev (A : List Q) (ha : A.Nodup) : A.reverse.Nodup := by
          simpa using ha
        simpa using hrev _ hs

def ageNext (d : Q → Q) (born : Q) (L : List Q) : List Q :=
  (L.map d ++ [born]).foldl agePush []

theorem ageNext_nodup (d : Q → Q) (born : Q) (L : List Q) :
    (ageNext d born L).Nodup :=
  (ageFold_spec [] (L.map d ++ [born])).2.2.2 (by simp)

theorem ageNext_mem (d : Q → Q) (born : Q) (L : List Q) (q : Q) :
    q ∈ ageNext d born L ↔ (∃ x ∈ L, d x = q) ∨ q = born := by
  simpa [ageNext, List.mem_map] using
    (ageFold_spec [] (L.map d ++ [born])).2.2.1 q

theorem ageNext_rank (d : Q → Q) (born : Q) {L : List Q} {i : ℕ} {x : Q}
    (h : L[i]? = some x) :
    ∃ j ≤ i, (ageNext d born L)[j]? = some (d x) := by
  have hi := ageRank_lt h
  rw [List.getElem?_eq_getElem hi] at h
  have hx : L[i] = x := Option.some.inj h
  let A := L.take (i+1)
  let K := (L.drop (i+1)).map d ++ [born]
  have ha : x ∈ A := by
    unfold A
    rw [List.take_succ_eq_append_getElem hi, hx]
    simp
  have he : L.map d ++ [born] = A.map d ++ K := by
    unfold A K
    rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
  obtain ⟨_,hb,hm,_⟩ := ageFold_spec [] (A.map d)
  have mem := (hm (d x)).mpr (.inr (List.mem_map.mpr ⟨x,ha,rfl⟩))
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  have len : ((A.map d).foldl agePush []).length ≤ i+1 := by
    simpa [A, Nat.min_eq_left (show i+1 ≤ L.length from hi)] using hb
  obtain ⟨R,hr⟩ := (ageFold_spec ((A.map d).foldl agePush []) K).1
  refine ⟨j, Nat.le_of_lt_succ (hj.trans_le len), ?_⟩
  rw [ageNext, he, List.foldl_append, hr, List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj, eq]

def ageLost (d : Q → Q) (L M : List Q) (i : ℕ) : Bool :=
  (L[i]?).isSome && decide (M[i]? ≠ (L[i]?).map d)

theorem ageLost_iff (d : Q → Q) (born : Q) {L : List Q} {i : ℕ} {x : Q}
    (h : L[i]? = some x) :
    ageLost d L (ageNext d born L) i = true ↔
      ∃ j < i, (ageNext d born L)[j]? = some (d x) := by
  rw [ageLost, h]
  change decide ((ageNext d born L)[i]? ≠ some (d x)) = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · intro ne
    obtain ⟨j,hj,e⟩ := ageNext_rank d born h
    exact ⟨j,lt_of_le_of_ne hj (fun he => ne (he ▸ e)),e⟩
  · rintro ⟨j,hj,e⟩ hi
    exact hj.ne (ageRank_unique (ageNext_nodup d born L) e hi)

theorem age_persistent (δ : ℕ → Q → Q) (born : ℕ → Q) (L : ℕ → List Q)
    (step : ∀ t, L (t+1) = ageNext (δ t) (born t) (L t))
    (v : ℕ → Q) (s : ℕ) (initial : v s ∈ L s)
    (path : ∀ t ≥ s, v (t+1) = δ t (v t)) :
    ∃ i N, s ≤ N ∧ ∀ t ≥ N, (L t)[i]? = some (v t) ∧
      ageLost (δ t) (L t) (L (t+1)) i = false := by
  let P (i : ℕ) := ∃ t ≥ s, (L t)[i]? = some (v t)
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp initial
  have hex : ∃ i, P i :=
    ⟨j,s,le_rfl,(List.getElem?_eq_getElem hj).trans (congrArg some e)⟩
  obtain ⟨N,hN,he⟩ := Nat.find_spec hex
  have stable (t : ℕ) (ht : N ≤ t) : (L t)[Nat.find hex]? = some (v t) := by
    induction t, ht using Nat.le_induction with
    | base => exact he
    | succ t ht ih =>
      have h := ageNext_rank (δ t) (born t) ih
      rw [← step t, ← path t (hN.trans ht)] at h
      obtain ⟨k,hk,ek⟩ := h
      have hmin := Nat.find_min' hex (show P k from ⟨t+1,by omega,ek⟩)
      have eq := le_antisymm hk hmin
      exact eq ▸ ek
  refine ⟨Nat.find hex,N,hN,fun t ht => ⟨stable t ht,?_⟩⟩
  simp [ageLost, stable t ht, stable (t+1) (by omega), path t (hN.trans ht)]

end
end FixedQuery.Astra
