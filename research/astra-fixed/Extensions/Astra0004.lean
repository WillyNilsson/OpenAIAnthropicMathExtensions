import Extensions.Astra0003

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def eventBits (n : ℕ) (E : ℕ → ℕ → Bool) : List Bool :=
  Runs.replies n (fun j => Runs.recurrent (E j) true)

theorem eventBits_get (n : ℕ) (E : ℕ → ℕ → Bool) {j : ℕ} (hj : j < n) :
    (eventBits n E).getD j false = true ↔ Runs.recurrent (E j) true := by
  simp [eventBits, Runs.replies, List.getD_eq_getElem?_getD, hj]

theorem ttInf_of_events {P : ℕ → Prop} {count : ℕ → ℕ}
    {E : ℕ × ℕ → ℕ → Bool} {rule : ℕ → List Bool → Bool}
    (hc : Computable count) (he : Computable₂ E) (hr : Computable₂ rule)
    (sem : ∀ z, P z ↔ rule z (eventBits (count z) (fun j => E (z,j))) = true) :
    Tarski.TTInf P := by
  let M (p : (ℕ × ℕ) × ℕ) (t : ℕ) := decide (p.2 ≤ t) && E p.1 t
  have hm : Computable₂ M := by
    apply Computable₂.mk
    exact Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp (snd.comp fst) snd)
      (he.comp (fst.comp fst) snd)
  apply ttInf_iff_piTwoTable.mpr
  refine ⟨count,M,rule,hc,hm,hr,fun z => ?_⟩
  have eq : (fun j => ∀ n, ∃ t, M ((z,j),n) t = true) =
      fun j => Runs.recurrent (E (z,j)) true := by
    funext j
    simp [M, Runs.recurrent]
  rw [eq]
  exact sem z

def ageCount (w n : ℕ) : ℕ :=
  (w+n+2) * (w+n+2) + (w+n+2) + (w+n+2) + 1

theorem ageCount_bound {w n i j : ℕ} (hi : i < w) (hj : j < n+2) :
    Nat.pair i j < ageCount w n := by
  have a := Nat.mul_le_mul (show i ≤ w+n+2 by omega) (show i ≤ w+n+2 by omega)
  have b := Nat.mul_le_mul (show j ≤ w+n+2 by omega) (show j ≤ w+n+2 by omega)
  unfold Nat.pair ageCount
  split <;> omega

def ageRow (n i : ℕ) (b : List Bool) : List Bool :=
  (List.range n).map fun j => b.getD (Nat.pair i (j+2)) false

def ageRule (w n : ℕ) (rule : List Bool → Bool) (b : List Bool) : Bool :=
  (List.range w).any fun i =>
    (b.getD (Nat.pair i 0) false && !(b.getD (Nat.pair i 1) false)) &&
      rule (ageRow n i b)

variable {Q : Type} [DecidableEq Q]

def ageChannel (d : Q → Q) (L M : List Q) (e : ℕ → Q → Bool) (p : ℕ) : Bool :=
  let i := p.unpair.1
  let j := p.unpair.2
  cond (decide (j = 0)) (L[i]?).isSome
    (cond (decide (j = 1)) (ageLost d L M i)
      (((L[i]?).map (e (j-2))).getD false))

def ageQuestions (δ : ℕ → Q → Q) (L : ℕ → List Q)
    (e : ℕ → ℕ → Q → Bool) (p t : ℕ) : Bool :=
  ageChannel (δ t) (L t) (L (t+1)) (e t) p

variable {δ : ℕ → Q → Q} {born : ℕ → Q} {L : ℕ → List Q}
  {v : ℕ → ℕ → Q} {w n : ℕ}

theorem ageRow_eq (e : ℕ → ℕ → Q → Bool) {i : ℕ} (hi : i < w)
    (u : ℕ → Q) {N : ℕ} (h : ∀ t ≥ N, (L t)[i]? = some (u t)) :
    ageRow n i (eventBits (ageCount w n) (ageQuestions δ L e)) =
      eventBits n (fun j t => e t j (u t)) := by
  change (List.range n).map (fun j =>
    (eventBits (ageCount w n) (ageQuestions δ L e)).getD (Nat.pair i (j+2)) false) =
      (List.range n).map (fun j => decide (Runs.recurrent (fun t => e t j (u t)) true))
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have he : Runs.recurrent (ageQuestions δ L e (Nat.pair i (j+2))) =
      Runs.recurrent (fun t => e t j (u t)) := by
    apply Runs.recurrent_eq (N := N)
    intro t ht
    simp [ageQuestions, ageChannel, h t ht]
  rw [Bool.eq_iff_iff, decide_eq_true_iff,
    eventBits_get _ _ (ageCount_bound hi (by omega)), he]

theorem age_muller (h : AgeHistory δ born L v) (width : AgeWidth v w)
    (e : ℕ → ℕ → Q → Bool) (n : ℕ) (rule : List Bool → Bool) :
    (∃ k, rule (eventBits n (fun j t => e t j (v k t))) = true) ↔
      ageRule w n rule (eventBits (ageCount w n) (ageQuestions δ L e)) = true := by
  let b := eventBits (ageCount w n) (ageQuestions δ L e)
  have occ (i : ℕ) (hi : i < w) :
      b.getD (Nat.pair i 0) false = true ↔
        Runs.recurrent (fun t => ((L t)[i]?).isSome) true := by
    have he : ageQuestions δ L e (Nat.pair i 0) =
        fun t => ((L t)[i]?).isSome := by
      funext t
      simp [ageQuestions, ageChannel]
    unfold b
    rw [eventBits_get _ _ (ageCount_bound hi (by omega)), he]
  have quiet (i : ℕ) (hi : i < w) :
      (!(b.getD (Nat.pair i 1) false)) = true ↔
        ¬ Runs.recurrent (fun t => ageLost (δ t) (L t) (L (t+1)) i) true := by
    have he : ageQuestions δ L e (Nat.pair i 1) =
        fun t => ageLost (δ t) (L t) (L (t+1)) i := by
      funext t
      simp [ageQuestions, ageChannel]
    unfold b
    rw [Bool.not_eq_true', ← Bool.not_eq_true,
      eventBits_get _ _ (ageCount_bound hi (by omega)), he]
  simp only [ageRule, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi,N,_,stable⟩ := age_history_rank h width k
    refine ⟨i,hi,⟨(occ i hi).mpr ?_,(quiet i hi).mpr ?_⟩,?_⟩
    · intro s
      refine ⟨max s N,le_max_left _ _,?_⟩
      exact Option.isSome_iff_exists.mpr ⟨_,(stable _ (le_max_right s N)).1⟩
    · intro loss
      obtain ⟨t,ht,hl⟩ := loss N
      change ageLost (δ t) (L t) (L (t+1)) i = true at hl
      rw [(stable t ht).2] at hl
      contradiction
    · rw [ageRow_eq e hi (v k) (N := N) (fun t ht => (stable t ht).1)]
      exact hk
  · rintro ⟨i,hi,⟨ho,hq⟩,ha⟩
    obtain ⟨k,N,_,track⟩ := age_follow h i ((occ i hi).mp ho) ((quiet i hi).mp hq)
    rw [ageRow_eq e hi (v k) (N := N) track] at ha
    exact ⟨k,ha⟩

end
end FixedQuery.Astra
