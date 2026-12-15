import Extensions.Astra0076

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {A Q C : Type}

def EchoCopy (w : ℕ → A) (t k : ℕ) : Prop :=
  ∀ i < k, w (t+i) = w i

def EchoWord (w : ℕ → A) : Prop :=
  ∀ k N, ∃ t ≥ N, EchoCopy w t k

theorem EchoCopy.nest {w : ℕ → A} {t u k : ℕ}
    (h : EchoCopy w u (t+k)) (g : EchoCopy w t k) :
    EchoCopy w (u+t) k := by
  intro i hi
  rw [Nat.add_assoc,h (t+i) (by omega),g i hi]

theorem EchoCopy.run {w : ℕ → A} {t k : ℕ}
    (h : EchoCopy w t k) (δ : A → Q → Q) (q : Q)
    (i : ℕ) (hi : i ≤ k) :
    Runs.state δ q w (t+i) =
      Runs.state δ (Runs.state δ q w t) w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,Runs.state_next,Runs.state_next,h i hi,ih (by omega)]

theorem echoColor [Fintype C] {w : ℕ → A} (hw : EchoWord w)
    (c : ℕ → C) (n N : ℕ) :
    ∃ k ≥ n, ∃ t ≥ N, EchoCopy w t k ∧ c (t+k) = c k := by
  by_contra miss
  have aux (S : List C) :
      ∃ k ≥ n, ∀ t ≥ N, EchoCopy w t k → c (t+k) ∉ S := by
    induction S with
    | nil => exact ⟨n,le_rfl,fun _ _ _ => by simp⟩
    | cons a S ih =>
      obtain ⟨k,hk,avoid⟩ := ih
      by_cases ha : ∃ t ≥ N, EchoCopy w t k ∧ c (t+k) = a
      · obtain ⟨t,ht,copy,eq⟩ := ha
        refine ⟨t+k,by omega,?_⟩
        intro u hu h he
        rcases List.mem_cons.mp he with same | old
        · exact miss ⟨t+k,by omega,u,hu,h,same.trans eq.symm⟩
        · rw [← Nat.add_assoc] at old
          exact avoid (u+t) (by omega) (h.nest copy) old
      · refine ⟨k,hk,?_⟩
        intro t ht h he
        rcases List.mem_cons.mp he with same | old
        · exact ha ⟨t,ht,h,same⟩
        · exact avoid t ht h old
  obtain ⟨k,_,avoid⟩ := aux Finset.univ.toList
  obtain ⟨t,ht,h⟩ := hw k N
  exact avoid t ht h (by simp)

variable [Fintype Q]

def echoPairs (δ : A → Q → Q) (w : ℕ → A) (n : ℕ) : Finset (Q × Q) :=
  Finset.univ.filter fun p =>
    Runs.state δ p.1 w n = Runs.state δ p.2 w n

theorem echoPairs_mem (δ : A → Q → Q) (w : ℕ → A) (n : ℕ) (q r : Q) :
    (q,r) ∈ echoPairs δ w n ↔ Runs.state δ q w n = Runs.state δ r w n := by
  simp [echoPairs]

theorem echoPairs_mono (δ : A → Q → Q) (w : ℕ → A) :
    Monotone (echoPairs δ w) := by
  intro i j h
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rintro ⟨q,r⟩ hp
    have eq := (echoPairs_mem δ w j q r).mp (ih hp)
    apply (echoPairs_mem δ w (j+1) q r).mpr
    rw [Runs.state_next,Runs.state_next,eq]

theorem echoPeak (δ : A → Q → Q) (w : ℕ → A) :
    ∃ n, ∀ k, (echoPairs δ w k).card ≤ (echoPairs δ w n).card := by
  let P (m : ℕ) := ∃ k, (echoPairs δ w k).card = m
  have bound (k : ℕ) :
      (echoPairs δ w k).card ≤ Fintype.card (Q × Q) :=
    Finset.card_le_univ _
  obtain ⟨n,he⟩ := Nat.findGreatest_spec (P := P) (bound 0) ⟨0,rfl⟩
  refine ⟨n,fun k => ?_⟩
  rw [he]
  exact Nat.le_findGreatest (P := P) (bound k) ⟨k,rfl⟩

theorem echoReturn (δ : A → Q → Q) {w : ℕ → A} (hw : EchoWord w)
    {n : ℕ} (peak : ∀ k, (echoPairs δ w k).card ≤ (echoPairs δ w n).card)
    (L N : ℕ) (hn : n ≤ L) :
    ∃ t ≥ N, EchoCopy w t L ∧
      ∀ q i, n ≤ i → i ≤ L →
        Runs.state δ q w (t+i) = Runs.state δ q w i := by
  let c (k : ℕ) (q : Q) := Runs.state δ q w k
  obtain ⟨k,hk,t,ht,copy,eq⟩ := echoColor hw c L N
  have stable : echoPairs δ w n = echoPairs δ w k :=
    Finset.eq_of_subset_of_card_le (echoPairs_mono δ w (hn.trans hk)) (peak k)
  refine ⟨t,ht,fun i hi => copy i (by omega),?_⟩
  intro q i hi hil
  have hit : (Runs.state δ q w t,q) ∈ echoPairs δ w k := by
    apply (echoPairs_mem δ w k _ _).mpr
    rw [← copy.run δ q k le_rfl]
    exact congrFun eq q
  rw [← stable] at hit
  rw [copy.run δ q i (hil.trans hk)]
  exact (echoPairs_mem δ w i _ _).mp (echoPairs_mono δ w hi hit)

theorem echoObservation (δ : A → Q → Q) (q : Q)
    {w : ℕ → A} (hw : EchoWord w) {n : ℕ}
    (peak : ∀ k, (echoPairs δ w k).card ≤ (echoPairs δ w n).card)
    (seen : A → Q → Prop) :
    (∀ N, ∃ j ≥ N, seen (w j) (Runs.state δ q w j)) ↔
      ∃ i ≥ n, seen (w i) (Runs.state δ q w i) := by
  constructor
  · exact fun h => h n
  · rintro ⟨i,hi,hs⟩ N
    obtain ⟨t,ht,copy,back⟩ := echoReturn δ hw peak (i+1) N (by omega)
    refine ⟨t+i,by omega,?_⟩
    rw [copy i (by omega),back q i hi (by omega)]
    exact hs

theorem echoRecurrent (δ : A → Q → Q) (q : Q)
    {w : ℕ → A} (hw : EchoWord w) {n : ℕ}
    (peak : ∀ k, (echoPairs δ w k).card ≤ (echoPairs δ w n).card) :
    Runs.recurrent (Runs.state δ q w) =
      fun r => ∃ i ≥ n, Runs.state δ q w i = r := by
  funext r
  apply propext
  exact echoObservation δ q hw peak (fun _ s => s = r)

end
end FixedQuery.Astra
