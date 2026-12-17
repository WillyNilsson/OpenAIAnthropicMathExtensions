import Extensions.SearchHeight

/-! Locality of atomic sign and residue tests suffices for one jump.
In particular no complexity bound on elimination or effective translation
of the local descriptions is required. -/
namespace Extensions.WindowBound
open FixedQuery Eliminate Pooling Substitution Windows Towers
open TailGame (size)
open scoped Classical

structure Params (A : Type) where
  size : ℕ
  value : A → ℤ
  le : ∀ i, (value i).natAbs ≤ size

def seq (u : ℕ → ℕ) (_ : Unit) (i : ℕ) : ℤ := u i

structure Data (u : ℕ → ℕ) where
  comp : Computable u
  low : ∀ i, i ≤ u i
  high : Dom u
  windows : System
  sign : ∀ {I A : Type} [Finite I] (t : Term Unit A I),
    Respect windows (Params.size (A := A)) (fun d v => 0 ≤ t.eval (seq u) d.value v)
  div : ∀ {I A : Type} [Finite I] (t : Term Unit A I) (m : ℕ), 0 < m →
    Respect windows (Params.size (A := A)) (fun d v => (m:ℤ) ∣ t.eval (seq u) d.value v)

variable {u : ℕ → ℕ} {I A : Type}

theorem describe (a : Data u) [fin : Finite I] (p : Form Unit Empty A I) :
    Respect a.windows (Params.size (A := A)) (fun d v => p.sat (seq u) Empty.elim d.value v) := by
  revert fin
  induction p with
  | pos t => intro fin; exact a.sign t
  | dvd m g t => intro fin; exact a.div t m g
  | test i => intro fin; exact i.elim
  | neg _ ih => intro fin; exact Respect.neg (F := a.windows) (B := Params.size (A := A)) (@ih fin)
  | conj _ _ ih jh => intro fin; exact Respect.conj (F := a.windows) (B := Params.size (A := A)) (@ih fin) (@jh fin)
  | ex _ ih => intro fin; exact Respect.ex (F := a.windows) (B := Params.size (A := A)) (@ih inferInstance)

def Bounded (u : ℕ → ℕ) (ρ : A → ℤ) (ν : I → ℕ) (x : ℕ) :=
  (∀ a, (ρ a).natAbs ≤ x) ∧ ∀ i, u (ν i) ≤ x

theorem index_bound (a : Data u) [Finite I] (t : Form Unit Empty A (Option I)) :
    ∃ k, ∀ ρ ν x, Bounded u ρ ν x → (∃ i, t.sat (seq u) Empty.elim ρ (push i ν)) →
      ∃ j, u j ≤ tower k x ∧ t.sat (seq u) Empty.elim ρ (push j ν) := by
  obtain ⟨r,k,find⟩ := least (I := I) (F := a.windows) (B := Params.size (A := A)) (R := fun d v => t.sat (seq u) Empty.elim d.value v) (describe a t)
  obtain ⟨m,e⟩ := a.windows.linear r
  obtain ⟨l,g⟩ := a.high
  obtain ⟨n,h⟩ := (const (k+m)).mul (input.add (const 1))
  refine ⟨n+l,fun ρ ν x b p => ?_⟩
  let d : Params A := ⟨x,ρ,b.1⟩
  obtain ⟨i,f,o⟩ := find d ν p
  refine ⟨i,(g i).trans ((mono l ?_).trans_eq (compose l n x)),f⟩
  apply le_trans _ (h x)
  rcases o with s|⟨j,s⟩
  · exact s.trans (Nat.mul_le_mul_right _ (by omega))
  · exact (e _ _ s).trans (Nat.mul_le_mul (by omega)
      (Nat.succ_le_succ ((a.low _).trans (b.2 j))))

theorem term_bound {ρ : A → ℤ} {ν : I → ℕ} {x : ℕ} (h : Bounded u ρ ν x) (t : Term Unit A I) :
    (t.eval (seq u) ρ ν).natAbs ≤ size t * (x+1) := by
  induction t with
  | lit a => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | var z => simpa [Term.eval,size] using Nat.le_succ_of_le (h.1 z)
  | seq _ i => simp [Term.eval,size,seq]; have := h.2 i; omega
  | add t w it iw =>
    rw [Term.eval,size,Nat.add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add it iw)
  | scale a t it =>
    rw [Term.eval,size,Int.natAbs_mul,Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) it

def Trial (u : ℕ → ℕ) (p : Form Unit Empty (Option A) I) (ρ : A → ℤ) (ν : I → ℕ) (b : ℕ) :=
  ∃ y : ℕ, y ≤ b ∧ p.sat (seq u) Empty.elim (push (y : ℤ) ρ) ν

theorem try_bound {p : Form Unit Empty (Option A) I} {ρ : A → ℤ} {ν : I → ℕ} {x d : ℕ}
    (h : Bounded u ρ ν x) (t : Term Unit A I) (hd : 0 < d)
    (e : (Form.tryAt d hd t p).sat (seq u) Empty.elim ρ ν) :
    Trial u p ρ ν (size t * (x+1)) := by
  obtain ⟨y,eq,hy⟩ := (Form.sat_tryAt _ _ _ _ _ _ _ _).mp e
  have b := term_bound h t
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at b
  exact ⟨y,(Nat.le_mul_of_pos_left _ hd).trans b,hy⟩

theorem Trial.up {p : Form Unit Empty (Option A) I} {ρ : A → ℤ} {ν : I → ℕ} {b c : ℕ}
    (h : Trial u p ρ ν b) (e : b ≤ c) : Trial u p ρ ν c := by
  obtain ⟨y,l,m⟩ := h
  exact ⟨y,l.trans e,m⟩

theorem search_bound (a : Data u) [fin : Finite I] (q : ℕ) (r p : Form Unit Empty (Option A) I) :
    ∃ k, ∀ ρ ν x, Bounded u ρ ν x → (Form.search q r p).sat (seq u) Empty.elim ρ ν →
      Trial u p ρ ν (tower k x) := by
  revert fin
  induction r with
  | pos t =>
    intro fin
    let c := (t.coeff.natAbs+1)*(t.coeff.natAbs*q+2*size t.rest)
    obtain ⟨k,g⟩ := (const c).mul (input.add (const 1))
    refine ⟨k,fun ρ ν x h f => ?_⟩
    rw [Form.search,Form.near,Form.sat_upto] at f
    obtain ⟨j,l,w⟩ := f
    rw [Form.sat_disj] at w
    have cand (z : ℤ) (hz : z.natAbs ≤ t.coeff.natAbs*q)
        (e : (Form.candidate t p z).sat (seq u) Empty.elim ρ ν) : Trial u p ρ ν (tower k x) := by
      unfold Form.candidate at e
      apply (try_bound h _ _ e).up
      apply le_trans _ (g x)
      simp only [c,size,Int.natAbs_neg,Int.natAbs_one]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hz _))
    exact w.elim (cand _ (by simpa)) (cand _ (by simpa))
  | dvd | test =>
    intro fin
    exact ⟨0,fun _ _ _ _ h => by simp [Form.search,Form.sat,Term.eval] at h⟩
  | neg _ ih => exact ih p
  | conj r t ir it =>
    intro fin
    obtain ⟨k,hk⟩ := ir p
    obtain ⟨j,hj⟩ := it p
    refine ⟨k+j,fun ρ ν x h e => ?_⟩
    rw [Form.search,Form.sat_disj] at e
    exact e.elim (fun f => (hk _ _ _ h f).up (heights x (by omega)))
      (fun f => (hj _ _ _ h f).up (heights x (by omega)))
  | ex r ih =>
    intro fin
    obtain ⟨k,hk⟩ := ih (p.ren some)
    obtain ⟨j,hj⟩ := index_bound a (Form.search q r (p.ren some))
    refine ⟨j+k,fun ρ ν x h e => ?_⟩
    rw [Form.search,Form.sat] at e
    obtain ⟨i,l,f⟩ := hj _ _ _ h e
    have b : Bounded u ρ (push i ν) (tower j x) := by
      refine ⟨fun z => (h.1 z).trans (base j x),?_⟩
      rintro (_|z)
      · exact l
      · exact (h.2 z).trans (base j x)
    obtain ⟨y,w,g⟩ := hk _ _ _ b f
    exact ⟨y,w.trans_eq (compose k j x),(p.sat_up _ _ _ ν i).mp g⟩

theorem numerical (a : Data u) [Finite I] (p : Form Unit Empty (Option A) I) :
    ∃ k, ∀ ρ ν x, Bounded u ρ ν x → (∃ y : ℕ, p.sat (seq u) Empty.elim (push (y : ℤ) ρ) ν) →
      Trial u p ρ ν (tower k x) := by
  obtain ⟨k,hk⟩ := search_bound a p.period p p
  obtain ⟨j,hj⟩ := (const p.period).mul (input.add (const 1))
  refine ⟨k+j,fun ρ ν x h e => ?_⟩
  rw [← Form.sat_eliminate,Form.eliminate,Form.sat_disj,Form.sat_upto] at e
  rcases e with ⟨z,l,f⟩|f
  · apply (try_bound h _ _ f).up
    simp only [size,Int.natAbs_natCast]
    exact ((Nat.mul_le_mul_right _ l).trans (hj x)).trans (heights x (by omega))
  · exact (hk _ _ _ h f).up (heights x (by omega))


def lang (u : ℕ → ℕ) := single (fun x => ∃ n, x = u n)
def data (a : Data u) : ScheduledData := ⟨u,a.comp,id⟩

theorem agrees (a : Data u) : holds (lang u) = ScheduledCode.sat (data a) := by
  funext z x
  induction z using Nat.strong_induction_on generalizing x with
  | ind z ih =>
    cases z with
    | zero => rw [holds,ScheduledCode.sat]
    | succ k =>
      have hd := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have hi := (Nat.unpair_left_le k.unpair.2).trans_lt hd
      have hj := (Nat.unpair_right_le k.unpair.2).trans_lt hd
      rw [holds,ScheduledCode.sat]
      simp only [ih _ hd,ih _ hi,ih _ hj]
      rfl

open Tarski in
theorem witness (a : Data u) (z : ℕ) :
    ∃ k, ∀ x, (∃ y, holds (lang u) z (Nat.pair y x)) →
      ∃ y ≤ tower k x, holds (lang u) z (Nat.pair y x) := by
  let p := (ScheduledCode.translate z (ScheduledCode.lift id)).compile
  let rho := fun x i => (lookup x i : ℤ)
  have eq (x y : ℕ) : holds (lang u) z (Nat.pair y x) ↔
      p.sat (seq u) Empty.elim (push (y : ℤ) (rho x)) Empty.elim := by
    rw [agrees a,Query.sat_compile]
    symm
    refine ScheduledCode.translate_sat (data a) z (Nat.pair y x) (ScheduledCode.lift id) (push (y : ℤ) (rho x)) ?_
    rintro (_|i)
    · rw [lookup_pair_zero]; rfl
    · rw [lookup_pair_succ]; rfl
  obtain ⟨k,h⟩ := numerical a p
  refine ⟨k,fun x ⟨y,f⟩ => ?_⟩
  have b : Bounded u (rho x) Empty.elim x := by
    refine ⟨fun i => ?_,fun i => i.elim⟩
    simp only [rho,Int.natAbs_natCast]
    clear * - x i
    induction i generalizing x with
    | zero => exact Nat.unpair_left_le x
    | succ i ih => exact (ih x.unpair.2).trans (Nat.unpair_right_le x)
  obtain ⟨w,l,g⟩ := h _ _ _ b ⟨y,(eq x y).mp f⟩
  exact ⟨w,l,(eq x w).mpr g⟩


open Computable BoundedEval Jump in
theorem compiler (a : Data u) (O : Set (ℕ →. ℕ)) (h : Nat.RecursiveIn O haltOracle) :
    Compiles O (holds (lang u)) := by
  apply SearchHeight.compiler (fun x => ∃ n, x = u n) _ (witness a) h
  have g : Computable₂ (fun x i => decide (x = u i)) :=
    Primrec.eq.decide.to_comp.comp fst (a.comp.comp snd)
  apply (someBit_c Computable.id g).of_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [someBit,decide_eq_true_eq,id_eq]
  exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,e ▸ a.low i,e⟩⟩

end Extensions.WindowBound
