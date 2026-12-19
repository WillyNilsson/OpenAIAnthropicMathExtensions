import Extensions.Astra0099

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X : Type} [Primcodable X]

theorem echoEnumerate {f : X → ℕ → Bool} (hf : Computable₂ f)
    (zero : ∀ x, f x 0 = true)
    (unbounded : ∀ x n, ∃ t > n, f x t = true) :
    ∃ p : X → ℕ → ℕ, Computable₂ p ∧ ∀ x,
      p x 0 = 0 ∧ StrictMono (p x) ∧
      ∀ t, f x t = true ↔ ∃ i, p x i = t := by
  let test (y : X × ℕ) (t : ℕ) :=
    decide (y.2+1 ≤ t) && f y.1 t
  have ht : Computable₂ test := by
    apply Computable₂.mk
    exact Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp
        (Primrec.succ.to_comp.comp (snd.comp fst)) snd)
      (hf.comp (fst.comp fst) snd)
  have has (y : X × ℕ) : ∃ t, test y t = true := by
    obtain ⟨t,lt,hit⟩ := unbounded y.1 y.2
    refine ⟨t,?_⟩
    simp only [test,Bool.and_eq_true,decide_eq_true_iff]
    exact ⟨lt,hit⟩
  let jump (y : X × ℕ) := Nat.find (has y)
  have spec (y : X × ℕ) :
      y.2 < jump y ∧ f y.1 (jump y) = true := by
    have h : test y (jump y) = true := Nat.find_spec (has y)
    simp only [test,Bool.and_eq_true,decide_eq_true_iff] at h
    exact h
  have hj : Computable jump := by
    have hr : Partrec (fun y : X × ℕ =>
        Nat.rfind (fun t => Part.some (test y t))) :=
      Partrec.rfind ht.partrec
    apply hr.of_eq_tot
    intro y
    apply Nat.mem_rfind.mpr
    constructor
    · have hit : test y (jump y) = true := Nat.find_spec (has y)
      simp [hit]
    · intro t lt
      have miss : test y t = false := by
        cases e : test y t with
        | false => rfl
        | true => exact (lt.not_ge (Nat.find_min' (has y) e)).elim
      simp [miss]
  let p (x : X) (i : ℕ) :=
    Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => jump (x,u)) i
  have hc : Computable₂ p := by
    let step (y : X × ℕ) (z : ℕ × ℕ) := jump (y.1,z.2)
    have hs : Computable₂ step := by
      apply Computable₂.mk
      exact hj.comp ((fst.comp fst).pair (snd.comp snd))
    apply Computable₂.mk
    exact Computable.nat_rec snd (const 0) hs
  refine ⟨p,hc,?_⟩
  intro x
  have mono : StrictMono (p x) :=
    strictMono_nat_of_lt_succ fun i => (spec (x,p x i)).1
  have hit (i : ℕ) : f x (p x i) = true := by
    cases i with
    | zero => exact zero x
    | succ i => exact (spec (x,p x i)).2
  have cover (i : ℕ) : ∀ t ≤ p x i, f x t = true → ∃ j, p x j = t := by
    induction i with
    | zero =>
      intro t le _
      change t ≤ 0 at le
      exact ⟨0,show 0 = t by omega⟩
    | succ i ih =>
      intro t le good
      by_cases small : t ≤ p x i
      · exact ih t small good
      have ok : test (x,p x i) t = true := by
        simp only [test,Bool.and_eq_true,decide_eq_true_iff]
        exact ⟨by omega,good⟩
      have lower : p x (i+1) ≤ t := Nat.find_min' (has (x,p x i)) ok
      exact ⟨i+1,le_antisymm lower le⟩
  refine ⟨rfl,mono,fun t => ⟨cover t t (mono.id_le t),?_⟩⟩
  rintro ⟨i,rfl⟩
  exact hit i

structure EchoPartition (a b H k K R P : ℕ) (p : ℕ → ℕ) : Prop where
  origin : p 0 = 0
  mono : StrictMono p
  marks : ∀ t, (P ∣ t ∧ EchoPowerCut a b H k K R t) ↔ ∃ i, p i = t

theorem echoPartitions {a b C H k K R P : X → ℕ}
    (ca : Computable a) (cb : Computable b) (ch : Computable H)
    (ck : Computable k) (cc : Computable K) (cr : Computable R)
    (cp : Computable P)
    (ha : ∀ x, 2 ≤ a x) (hb : ∀ x, 2 ≤ b x)
    (ind : ∀ x i, 0 < i → ∀ n : ℕ, a x^i ≠ b x^n)
    (near : ∀ x, EchoNearBound (a x) (b x) (C x))
    (hr : ∀ x, echoRadius (a x) (b x) (C x) (H x) (k x) (K x) ≤ R x)
    (hp : ∀ x, 0 < P x) :
    ∃ p : X → ℕ → ℕ, Computable₂ p ∧ ∀ x,
      EchoPartition (a x) (b x) (H x) (k x) (K x) (R x) (P x) (p x) := by
  let f (x : X) (t : ℕ) :=
    decide (t % P x = 0) &&
      echoWindowBit (a x) (b x) (H x) (k x) (K x) (R x) t
  have hf : Computable₂ f := by
    apply Computable₂.mk
    exact Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp snd (cp.comp fst)) (const 0))
      (echoWindowBit_computable (ca.comp fst) (cb.comp fst) (ch.comp fst)
        (ck.comp fst) (cc.comp fst) (cr.comp fst) snd)
  have bit (x : X) := echoPowerBit_spec (ha x) (hb x) (ind x) (near x)
    (H x) (k x) (K x) (R x) (hr x)
  have eq (x : X) (t : ℕ) : f x t = true ↔
      P x ∣ t ∧ EchoPowerCut (a x) (b x) (H x) (k x) (K x) (R x) t := by
    simp only [f,Bool.and_eq_true,decide_eq_true_iff,
      Nat.dvd_iff_mod_eq_zero,(bit x).1 t]
  have zero (x : X) : f x 0 = true := by
    simp [f,(bit x).2 0 (Nat.zero_le _)]
  have many (x : X) (n : ℕ) : ∃ t > n, f x t = true := by
    obtain ⟨t,lt,div,good⟩ :=
      echoGoodMultiples (ha x) (hb x) (ind x) (near x) (hr x) (hp x) n
    exact ⟨t,lt,(eq x t).mpr ⟨div,good 0 (Nat.zero_le _)⟩⟩
  obtain ⟨p,hc,ok⟩ := echoEnumerate hf zero many
  exact ⟨p,hc,fun x => ⟨(ok x).1,(ok x).2.1,
    fun t => (eq x t).symm.trans ((ok x).2.2 t)⟩⟩

variable {a b H k K R P T Y h j : ℕ} {p : ℕ → ℕ}

theorem EchoPartition.spacing (e : EchoPartition a b H k K R P p) (i : ℕ) :
    p i + P ≤ p (i+1) := by
  have div (n : ℕ) : P ∣ p n := ((e.marks _).mpr ⟨n,rfl⟩).1
  have lt : p i < p (i+1) := e.mono (Nat.lt_succ_self i)
  have le : P ≤ p (i+1) - p i := Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    (Nat.dvd_sub (div (i+1)) (div i))
  omega

theorem EchoPartition.align (e : EchoPartition a b H k K R P p)
    (ph : P ∣ h) (copy : EchoCutCopy a b H k K R T Y h j) :
    ∃ r, p r = h ∧ ∀ i, p i ≤ T → p (r+i) = h+p i := by
  let w (u : ℕ) := P ∣ u ∧ EchoPowerCut a b H k K R u
  have same (u : ℕ) (hu : u ≤ T) : w (h+u) = w u := by
    have div : P ∣ h+u ↔ P ∣ u := by
      constructor
      · intro d
        simpa using Nat.dvd_sub d ph
      · exact fun d => dvd_add ph d
    unfold w
    rw [div,Nat.add_comm h u,← copy.cuts u hu]
  have start : w (h+0) := by
    rw [same 0 (Nat.zero_le _)]
    exact (e.marks 0).mpr ⟨0,e.origin⟩
  obtain ⟨r,hr⟩ := (e.marks h).mp start
  refine ⟨r,hr,?_⟩
  intro i hi
  exact echoMarked_align (w := w) e.mono (fun z => z) e.marks h r
    (by rw [e.origin,Nat.add_zero,hr]) i (fun u hu => same u (by omega))

end
end FixedQuery.Astra
