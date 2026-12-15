import Extensions.Astra0093

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X A : Type} [Primcodable X]

def echoCollect (n : ℕ) (f : ℕ → List A) : List A :=
  Nat.rec (motive := fun _ => List A) [] (fun i l => l ++ f i) n

theorem echoCollect_computable [Primcodable A] {n : X → ℕ} {f : X → ℕ → List A}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => echoCollect (n x) (f x)) := by
  let step (x : X) (p : ℕ × List A) := p.2 ++ f x p.1
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.list_append.to_comp.comp (snd.comp snd)
      (hf.comp fst (fst.comp snd))
  exact Computable.nat_rec hn (const []) hs

theorem echoCollect_mem {n : ℕ} {f : ℕ → List A} {x : A} :
    x ∈ echoCollect n f ↔ ∃ i < n, x ∈ f i := by
  induction n with
  | zero => simp [echoCollect]
  | succ n ih =>
    change x ∈ echoCollect n f ++ f n ↔ _
    rw [List.mem_append,ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i = n
      · subst i
        exact Or.inr h
      exact Or.inl ⟨i,by omega,h⟩

def echoExpand (l : List (ℕ × ℕ)) (f : ℕ × ℕ → List A) : List A :=
  echoCollect l.length fun i => f (l.getD i (0,0))

theorem echoExpand_computable [Primcodable A] {l : X → List (ℕ × ℕ)}
    {f : X → ℕ × ℕ → List A} (hl : Computable l) (hf : Computable₂ f) :
    Computable (fun x => echoExpand (l x) (f x)) := by
  refine echoCollect_computable (list_length.comp hl) ?_
  apply Computable₂.mk
  exact hf.comp fst ((Primrec.list_getD (0,0)).to_comp.comp (hl.comp fst) snd)

theorem echoExpand_mem {l : List (ℕ × ℕ)} {f : ℕ × ℕ → List A} {x : A} :
    x ∈ echoExpand l f ↔ ∃ p ∈ l, x ∈ f p := by
  rw [echoExpand,echoCollect_mem]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨l[i],List.getElem_mem hi,by
      simpa [List.getD_eq_getElem?_getD,hi] using h⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨i,hi,by simpa [List.getD_eq_getElem?_getD,hi] using h⟩

theorem echoWindowPow_computable : Computable₂ (fun b i : ℕ => b^i) := by
  let step (x : ℕ × ℕ) (p : ℕ × ℕ) := p.2*x.1
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.nat_mul.to_comp.comp (snd.comp snd) (fst.comp fst)
  apply Computable₂.mk
  refine (Computable.nat_rec snd (const 1) hs).of_eq fun x => ?_
  have e (n : ℕ) : Nat.rec (motive := fun _ => ℕ) 1
      (fun i v => step x (i,v)) n = x.1^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact congrArg (fun v => v*x.1) ih
  exact e x.2

def echoValues (l : List (ℕ × ℕ)) (z : ℤ) : Prop :=
  ∃ p ∈ l, ageDiff p = z

def echoWindowList (b lo H Y : ℕ) : List (ℕ × ℕ) :=
  echoCollect (Y+1) fun i =>
    cond (decide (lo-b^i+(b^i-Y) = 0))
      (echoCollect (2*H+1) fun j => [(j*b^i,H*b^i)]) []

theorem echoWindowList_computable {b lo H Y : X → ℕ}
    (hb : Computable b) (hl : Computable lo) (hh : Computable H)
    (hy : Computable Y) :
    Computable (fun x => echoWindowList (b x) (lo x) (H x) (Y x)) := by
  refine echoCollect_computable (Primrec.succ.to_comp.comp hy) ?_
  apply Computable₂.mk
  have hp : Computable (fun p : X × ℕ => b p.1 ^ p.2) :=
    echoWindowPow_computable.comp (hb.comp fst) snd
  have test := Primrec.eq.decide.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_sub.to_comp.comp (hl.comp fst) hp)
      (Primrec.nat_sub.to_comp.comp hp (hy.comp fst))) (const 0)
  refine Computable.cond test (echoCollect_computable
    (Primrec.succ.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (const 2) (hh.comp fst))) ?_) (const [])
  apply Computable₂.mk
  exact Primrec.list_cons.to_comp.comp
    ((Primrec.nat_mul.to_comp.comp snd (hp.comp fst)).pair
      (Primrec.nat_mul.to_comp.comp (hh.comp (fst.comp fst)) (hp.comp fst)))
    (const [])

theorem echoWindowList_spec {b : ℕ} (hb : 2 ≤ b) (lo H Y : ℕ) (z : ℤ) :
    echoValues (echoWindowList b lo H Y) z ↔ EchoPowerWindow b lo H Y z := by
  unfold echoValues echoWindowList
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,_,h⟩ := echoCollect_mem.mp hp
    by_cases he : lo-b^i+(b^i-Y) = 0
    · simp only [he,decide_true,cond_true,echoCollect_mem,List.mem_singleton] at h
      obtain ⟨j,hj,rfl⟩ := h
      refine ⟨(j : ℤ)-H,i,by omega,by omega,by omega,?_⟩
      simp [ageDiff,sub_mul]
    · simp only [he,decide_false,cond_false,List.not_mem_nil] at h
  · rintro ⟨d,i,hd,low,high,rfl⟩
    let j := (d+H).toNat
    have ej : (j : ℤ)-H = d := by unfold j; omega
    have hi := (echoTwoPow i).trans ((Nat.pow_le_pow_left hb i).trans high)
    have he : lo-b^i+(b^i-Y) = 0 := by omega
    refine ⟨(j*b^i,H*b^i),echoCollect_mem.mpr ⟨i,by omega,?_⟩,?_⟩
    · simp only [he,decide_true,cond_true,echoCollect_mem,List.mem_singleton]
      exact ⟨j,by unfold j; omega,rfl⟩
    · simp only [ageDiff,Nat.cast_mul,← sub_mul,ej]

def echoSumStep (l s : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (0,0) :: echoExpand l fun p =>
    echoExpand s fun q => [(p.1+q.1,p.2+q.2)]

def echoSumList (l : List (ℕ × ℕ)) (k : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) [(0,0)]
    (fun _ s => echoSumStep l s) k

theorem echoSumStep_computable : Computable₂ echoSumStep := by
  apply Computable₂.mk
  refine Primrec.list_cons.to_comp.comp (const (0,0))
    (echoExpand_computable fst ?_)
  apply Computable₂.mk
  refine echoExpand_computable (snd.comp fst) ?_
  apply Computable₂.mk
  exact Primrec.list_cons.to_comp.comp
    ((Primrec.nat_add.to_comp.comp (fst.comp (snd.comp fst)) (fst.comp snd)).pair
      (Primrec.nat_add.to_comp.comp (snd.comp (snd.comp fst)) (snd.comp snd)))
    (const [])

theorem echoSumList_computable : Computable₂ echoSumList := by
  let step (x : List (ℕ × ℕ) × ℕ) (p : ℕ × List (ℕ × ℕ)) :=
    echoSumStep x.1 p.2
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact echoSumStep_computable.comp (fst.comp fst) (snd.comp snd)
  apply Computable₂.mk
  exact Computable.nat_rec snd (const [(0,0)]) hs

theorem echoSumList_spec (l : List (ℕ × ℕ)) (k : ℕ) (z : ℤ) :
    echoValues (echoSumList l k) z ↔ EchoSums k (echoValues l) z := by
  have add (p q : ℕ × ℕ) :
      ageDiff (p.1+q.1,p.2+q.2) = ageDiff p + ageDiff q := by
    simp only [ageDiff,Nat.cast_add]
    omega
  induction k generalizing z with
  | zero =>
    constructor
    · rintro ⟨p,hp,rfl⟩
      have e : p = (0,0) := List.mem_singleton.mp hp
      subst p
      exact ⟨[],by simp,by simp,by simp [ageDiff]⟩
    · rintro ⟨s,hs,_,rfl⟩
      have e : s = [] := List.length_eq_zero_iff.mp (by omega)
      subst s
      exact ⟨(0,0),List.mem_singleton.mpr rfl,by simp [ageDiff]⟩
  | succ k ih =>
    change echoValues (echoSumStep l (echoSumList l k)) z ↔ _
    constructor
    · rintro ⟨r,hr,rfl⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨[],by simp,by simp,by simp [ageDiff]⟩
      obtain ⟨p,hp,h⟩ := echoExpand_mem.mp hr
      obtain ⟨q,hq,h⟩ := echoExpand_mem.mp h
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨s,hs,ok,eq⟩ := (ih (ageDiff q)).mp ⟨q,hq,rfl⟩
      refine ⟨ageDiff p :: s,by simpa using hs,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨p,hp,rfl⟩
        exact ok x hx
      · rw [List.sum_cons,add]
        omega
    · rintro ⟨s,hs,ok,rfl⟩
      cases s with
      | nil => exact ⟨(0,0),List.mem_cons_self,by simp [ageDiff]⟩
      | cons x s =>
        obtain ⟨p,hp,rfl⟩ := ok x (by simp)
        obtain ⟨q,hq,eq⟩ := (ih s.sum).mpr
          ⟨s,by simpa using hs,fun y hy => ok y (List.mem_cons_of_mem _ hy),rfl⟩
        refine ⟨(p.1+q.1,p.2+q.2),List.mem_cons_of_mem _
          (echoExpand_mem.mpr ⟨p,hp,echoExpand_mem.mpr
            ⟨q,hq,List.mem_singleton.mpr rfl⟩⟩),?_⟩
        rw [List.sum_cons,add,eq]

theorem echoWindowSums_spec {b : ℕ} (hb : 2 ≤ b) (lo H Y k : ℕ) (z : ℤ) :
    echoValues (echoSumList (echoWindowList b lo H Y) k) z ↔
      EchoSums k (EchoPowerWindow b lo H Y) z := by
  rw [echoSumList_spec]
  have e : echoValues (echoWindowList b lo H Y) = EchoPowerWindow b lo H Y :=
    funext fun x => propext (echoWindowList_spec hb lo H Y x)
  rw [e]

end
end FixedQuery.Astra
