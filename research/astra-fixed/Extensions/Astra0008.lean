import Extensions.Astra0007

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem eventBits_tail {n N : ℕ} {E F : ℕ → ℕ → Bool}
    (h : ∀ j t, N ≤ t → E j t = F j t) :
    eventBits n E = eventBits n F := by
  unfold eventBits
  apply congrArg (Runs.replies n)
  funext j
  exact congrFun (Runs.recurrent_eq (N := N) (h j)) true

def AgeSparse (w : ℕ → List Bool) : Prop :=
  ∃ N, ∀ t ≥ N, ∀ b ∈ w t, b = false

def ageSkip (w : ℕ → List Bool) (t : ℕ) : List Bool :=
  false :: w t

def ageMark (w : ℕ → List Bool) (k t : ℕ) : List Bool :=
  decide (k = t) :: w t

def ageMarks (xs : List ℕ) (t : ℕ) : List Bool :=
  xs.map fun k => decide (k = t)

theorem AgeSparse.skip {w : ℕ → List Bool} (h : AgeSparse w) :
    AgeSparse (ageSkip w) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun t ht b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl|hm
  · rfl
  · exact hN t ht b hm

theorem ageMark_off (w : ℕ → List Bool) {k t : ℕ} (h : k ≠ t) :
    ageMark w k t = ageSkip w t := by
  simp [ageMark,ageSkip,h]

theorem ageMarks_sparse (xs : List ℕ) : AgeSparse (ageMarks xs) := by
  induction xs with
  | nil => exact ⟨0,fun _ _ _ h => by simp [ageMarks] at h⟩
  | cons k xs ih =>
    obtain ⟨N,hN⟩ := ih.skip
    refine ⟨max N (k+1),fun t ht b hb => ?_⟩
    change b ∈ ageMark (ageMarks xs) k t at hb
    rw [ageMark_off _ (by omega)] at hb
    exact hN t (by omega) b hb

structure AgeReader (Q : Type) where
  init : Q
  step : ℕ → List Bool → Q → Q
  event : ℕ → List Bool → ℕ → Q → Bool
  count : ℕ
  rule : List Bool → Bool
  width : ℕ

variable {Q : Type}

def AgeReader.state (R : AgeReader Q) (w : ℕ → List Bool) : ℕ → Q :=
  Runs.run (fun t => R.step t (w t)) (0,R.init)

theorem AgeReader.state_next (R : AgeReader Q) (w : ℕ → List Bool) (t : ℕ) :
    R.state w (t+1) = R.step t (w t) (R.state w t) :=
  Runs.run_next _ _ _ (Nat.zero_le _)

def AgeReader.bits (R : AgeReader Q) (w : ℕ → List Bool) : List Bool :=
  eventBits R.count (fun j t => R.event t (w t) j (R.state w t))

def AgeReader.Accepts (R : AgeReader Q) (w : ℕ → List Bool) : Prop :=
  R.rule (R.bits w) = true

def AgeReader.Bounded (R : AgeReader Q) : Prop :=
  ∀ w, AgeSparse w → AgeCapacity (fun t => R.step t (w t)) R.width

variable [DecidableEq Q]

def AgeReader.project (R : AgeReader Q) : AgeReader (Q × List Q) where
  init := (R.init,[])
  step t a := ageLift (R.step t (false :: a)) (R.step t (true :: a))
  event t a j p :=
    let d := R.step t (false :: a)
    let m := R.step t (true :: a)
    ageChannel d p.2 (ageLift d m p).2 (R.event t (false :: a)) j
  count := ageCount R.width R.count
  rule := ageRule R.width R.count R.rule
  width := ageLiftBound R.width

theorem AgeReader.Bounded.project {R : AgeReader Q} (h : R.Bounded) :
    R.project.Bounded := by
  intro w hw
  exact (h (ageSkip w) hw.skip).lift (fun t => R.step t (true :: w t))

theorem AgeReader.project_iff (R : AgeReader Q) (w : ℕ → List Bool)
    (cap : AgeCapacity (fun t => R.step t (ageSkip w t)) R.width) :
    R.project.Accepts w ↔ ∃ k, R.Accepts (ageMark w k) := by
  let d (t : ℕ) := R.step t (ageSkip w t)
  let m (t : ℕ) := R.step t (true :: w t)
  let e (t : ℕ) := R.event t (ageSkip w t)
  let r := R.project.state w
  let L (t : ℕ) := (r t).2
  let v (k : ℕ) := R.state (ageMark w k)
  let born (t : ℕ) := m t (r t).1
  have hr (t : ℕ) : r (t+1) = ageLift (d t) (m t) (r t) :=
    R.project.state_next w t
  have hv (k t : ℕ) : v k (t+1) = R.step t (ageMark w k t) (v k t) :=
    R.state_next (ageMark w k) t
  have pre (k t : ℕ) (ht : t ≤ k) : v k t = (r t).1 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [hv,hr,ageMark_off _ (by omega),ih (by omega)]
      rfl
  have hist : AgeHistory d born L v := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro t
      exact congrArg Prod.snd (hr t)
    · intro k
      rw [hv,pre k k le_rfl]
      simp [ageMark,born,m]
    · intro k t ht
      rw [hv,ageMark_off _ ht.ne]
  have parent : R.project.bits w =
      eventBits (ageCount R.width R.count) (ageQuestions d L e) := by
    apply eventBits_tail (N := 0)
    intro j t _
    exact congrArg (fun p : Q × List Q =>
      ageChannel (d t) (r t).2 p.2 (e t) j) (hr t).symm
  have child (k : ℕ) : R.bits (ageMark w k) =
      eventBits R.count (fun j t => e t j (v k t)) := by
    apply eventBits_tail (N := k+1)
    intro j t ht
    change R.event t (ageMark w k t) j (v k t) = _
    rw [ageMark_off _ (by omega)]
  unfold AgeReader.Accepts
  rw [parent]
  change ageRule R.width R.count R.rule
    (eventBits (ageCount R.width R.count) (ageQuestions d L e)) = true ↔ _
  rw [← age_muller hist (cap.width hist.path) e R.count R.rule]
  apply exists_congr
  intro k
  rw [child]

theorem AgeReader.project_marks {R : AgeReader Q} (h : R.Bounded)
    (xs : List ℕ) :
    R.project.Accepts (ageMarks xs) ↔ ∃ k, R.Accepts (ageMarks (k :: xs)) :=
  R.project_iff (ageMarks xs) (h _ (ageMarks_sparse xs).skip)

end
end FixedQuery.Astra
