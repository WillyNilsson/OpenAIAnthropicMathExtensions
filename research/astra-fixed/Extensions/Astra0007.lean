import Extensions.Astra0006

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {Q R S : Type}

def ageAdvance (d : ℕ → Q → Q) (s t : ℕ) (q : Q) : Q :=
  Runs.run d (s,q) t

theorem ageAdvance_start (d : ℕ → Q → Q) (s : ℕ) :
    ageAdvance d s s = _root_.id := by
  funext q
  exact Runs.run_before d (s,q) s le_rfl

theorem ageAdvance_next (d : ℕ → Q → Q) {s t : ℕ} (h : s ≤ t) :
    ageAdvance d s (t+1) = d t ∘ ageAdvance d s t := by
  funext q
  exact Runs.run_next d (s,q) t h

theorem ageAdvance_chain (d : ℕ → Q → Q) {s k t : ℕ}
    (hk : s ≤ k) (ht : k ≤ t) (q : Q) :
    ageAdvance d s t q = ageAdvance d k t (ageAdvance d s k q) := by
  induction t, ht using Nat.le_induction with
  | base => simp [ageAdvance_start]
  | succ t ht ih =>
    rw [ageAdvance_next _ (hk.trans ht), ageAdvance_next _ ht,
      Function.comp_apply, Function.comp_apply, ih]

def AgeCapacity (d : ℕ → Q → Q) (w : ℕ) : Prop :=
  ∀ s (A : List Q), ∃ t > s, ∃ C : List Q, C.length ≤ w ∧
    ∀ q ∈ A, ageAdvance d s t q ∈ C

def agePairs (A : List Q) (B : List R) (f : Q → R → S) : List S :=
  A.flatMap fun q => B.map (f q)

theorem agePairs_length (A : List Q) (B : List R) (f : Q → R → S) :
    (agePairs A B f).length = A.length * B.length := by
  induction A with
  | nil => simp [agePairs]
  | cons a A ih =>
    change (B.map (f a) ++ agePairs A B f).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem agePairs_mem (f : Q → R → S) {A : List Q} {B : List R}
    {q : Q} {r : R} (hq : q ∈ A) (hr : r ∈ B) :
    f q r ∈ agePairs A B f :=
  List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

def ageWords (A : List Q) : ℕ → List (List Q)
  | 0 => [[]]
  | n+1 => [] :: agePairs A (ageWords A n) List.cons

def ageWordBound (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => w * ageWordBound w n + 1

def ageLiftBound (w : ℕ) := w * ageWordBound w w

theorem ageLiftBound_computable : Computable ageLiftBound := by
  let step (p : ℕ × ℕ) (u : ℕ × ℕ) := p.1 * u.2 + 1
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact succ.comp (Primrec.nat_mul.to_comp.comp (fst.comp fst) (snd.comp snd))
  have hc : Computable₂ ageWordBound := by
    apply Computable₂.mk
    apply (Computable.nat_rec snd (const 1) hs).of_eq
    rintro ⟨w,n⟩
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun a => w * a + 1) ih
  exact Primrec.nat_mul.to_comp.comp Computable.id (hc.comp Computable.id Computable.id)

theorem ageWords_length {A : List Q} {w : ℕ} (h : A.length ≤ w) (n : ℕ) :
    (ageWords A n).length ≤ ageWordBound w n := by
  induction n with
  | zero => simp [ageWords, ageWordBound]
  | succ n ih =>
    rw [ageWords, List.length_cons, agePairs_length, ageWordBound]
    exact Nat.succ_le_succ (Nat.mul_le_mul h ih)

theorem ageWords_mem (A : List Q) {L : List Q} {n : ℕ}
    (hl : L.length ≤ n) (hs : ∀ q ∈ L, q ∈ A) : L ∈ ageWords A n := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp [ageWords]
    | cons x L => simp at hl
  | succ n ih =>
    cases L with
    | nil => simp [ageWords]
    | cons x L =>
      have hk : L.length ≤ n := Nat.le_of_succ_le_succ hl
      have ht := ih hk (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      rw [ageWords]
      exact List.mem_cons.mpr (.inr (agePairs_mem List.cons (hs x (by simp)) ht))

variable [DecidableEq Q]

theorem ageNodup_length {A C : List Q} (hn : A.Nodup)
    (hs : ∀ q ∈ A, q ∈ C) : A.length ≤ C.length := by
  have sub : A.toFinset ⊆ C.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hs x (List.mem_toFinset.mp hx))
  rw [← List.toFinset_card_of_nodup hn]
  exact (Finset.card_le_card sub).trans (by apply List.toFinset_card_le)

theorem AgeCapacity.width {d : ℕ → Q → Q} {w : ℕ} (h : AgeCapacity d w)
    {v : ℕ → ℕ → Q} (path : ∀ k t, k < t → v k (t+1) = d t (v k t)) :
    AgeWidth v w := by
  intro n N
  let s := max n N
  obtain ⟨t,ht,C,hC,cover⟩ := h s ((List.range n).map fun k => v k s)
  refine ⟨t,(le_max_right n N).trans ht.le,?_⟩
  unfold agePrefix
  refine (ageNodup_length ((ageFold_spec [] _).2.2.2 (by simp)) ?_).trans hC
  intro x hx
  rcases ((ageFold_spec [] _).2.2.1 x).mp hx with he|he
  · simp at he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  have ks : k < s := (List.mem_range.mp hk).trans_le (le_max_left _ _)
  have eq (u : ℕ) (hu : s ≤ u) : v k u = ageAdvance d s u (v k s) := by
    induction u, hu using Nat.le_induction with
    | base => simp [ageAdvance_start]
    | succ u hu ih =>
      rw [path k u (ks.trans_le hu), ageAdvance_next _ hu, Function.comp_apply, ih]
  rw [eq t ht.le]
  exact cover _ (List.mem_map.mpr ⟨k,hk,rfl⟩)

theorem ageLift_advance (d m : ℕ → Q → Q) {s t : ℕ} (hs : s < t) :
    ∃ K : Q → List Q, ∀ q L,
      ageAdvance (fun i => ageLift (d i) (m i)) s t (q,L) =
        (ageAdvance d s t q,
          (L.map (ageAdvance d s t) ++ K q).foldl agePush []) := by
  change s+1 ≤ t at hs
  induction t, hs using Nat.le_induction with
  | base =>
    refine ⟨fun q => [m s q],fun q L => ?_⟩
    rw [ageAdvance_next _ le_rfl, ageAdvance_next _ le_rfl]
    simp [ageAdvance_start, ageLift, ageNext]
  | succ t ht ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨fun q => (K q).map (d t) ++ [m t (ageAdvance d s t q)],fun q L => ?_⟩
    have le : s ≤ t := by omega
    rw [ageAdvance_next _ le, ageAdvance_next _ le, Function.comp_apply, hK]
    simp only [Function.comp_apply, ageLift, ageNext, List.foldl_append,
      ageFold_map, List.map_map, List.map_nil, List.foldl_nil]

theorem AgeCapacity.lift {d : ℕ → Q → Q} {w : ℕ} (h : AgeCapacity d w)
    (m : ℕ → Q → Q) :
    AgeCapacity (fun i => ageLift (d i) (m i)) (ageLiftBound w) := by
  intro s A
  let D (i : ℕ) := ageLift (d i) (m i)
  obtain ⟨k,hk,C,hC,h₁⟩ := h s (A.map Prod.fst)
  let U := A.map (ageAdvance D s k)
  obtain ⟨t,ht,E,hE,h₂⟩ := h k (U.flatMap Prod.snd)
  obtain ⟨K,hK⟩ := ageLift_advance d m ht
  obtain ⟨_,hF⟩ := ageLift_advance d m hk
  let f (q : Q) (L : List Q) := (ageAdvance d k t q, (K q).foldl agePush L)
  refine ⟨t,hk.trans ht,agePairs C (ageWords E w) f,?_,?_⟩
  · rw [agePairs_length]
    exact Nat.mul_le_mul hC (ageWords_length hE w)
  · rintro ⟨q,L⟩ hp
    let p := ageAdvance D s k (q,L)
    have hq : p.1 ∈ C := by
      change (ageAdvance (fun i => ageLift (d i) (m i)) s k (q,L)).1 ∈ C
      rw [hF]
      exact h₁ q (List.mem_map.mpr ⟨(q,L),hp,rfl⟩)
    have hu : p ∈ U := List.mem_map.mpr ⟨(q,L),hp,rfl⟩
    let J := (p.2.map (ageAdvance d k t)).foldl agePush []
    have hs : ∀ x ∈ J, x ∈ E := by
      intro x hx
      rcases ((ageFold_spec [] (p.2.map (ageAdvance d k t))).2.2.1 x).mp hx with he|he
      · simp at he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact h₂ a (List.mem_flatMap.mpr ⟨p,hu,ha⟩)
    have hj : J.length ≤ w :=
      (ageNodup_length ((ageFold_spec [] _).2.2.2 (by simp)) hs).trans hE
    rw [ageAdvance_chain _ hk.le ht.le]
    change ageAdvance (fun i => ageLift (d i) (m i)) k t (p.1,p.2) ∈ _
    rw [hK, List.foldl_append]
    exact agePairs_mem f hq (ageWords_mem E hj hs)

end
end FixedQuery.Astra
