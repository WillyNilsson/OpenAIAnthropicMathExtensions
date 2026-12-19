import Extensions.Astra0032

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X Y R J : Type} [Primcodable X] [Primcodable Y] {n B : ℕ}

theorem line_pred_and {P Q : X → Prop} (hp : ComputablePred P)
    (hq : ComputablePred Q) : ComputablePred (fun x => P x ∧ Q x) := by
  refine ComputablePred.computable_iff.mpr
    ⟨_,Primrec.and.to_comp.comp hp.decide hq.decide,funext fun x => propext ?_⟩
  simp

theorem line_pred_all [Fintype R] (P : R → X → Prop)
    (hp : ∀ i, ComputablePred (P i)) :
    ComputablePred (fun x => ∀ i, P i x) := by
  classical
  have hs (s : Finset R) : ComputablePred (fun x => ∀ i ∈ s, P i x) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ComputablePred.computable_iff.mpr
        ⟨_,const true,funext fun _ => propext ?_⟩
      simp
    | @insert i s _ ih =>
      exact (line_pred_and (hp i) ih).of_eq fun x => by simp
  simpa using hs Finset.univ

theorem line_bounded_exists {P : X → ℕ → Prop} {u : X → ℕ}
    (hu : Computable u)
    (hp : ComputablePred (fun y : X × ℕ => P y.1 y.2)) :
    ComputablePred (fun x => ∃ i < u x, P x i) := by
  let step (x : X) (p : ℕ × Bool) := p.2 || decide (P x p.1)
  have hs : Computable₂ step :=
    Primrec.or.to_comp.comp (snd.comp snd)
      (hp.decide.comp (fst.pair (fst.comp snd)))
  refine ComputablePred.computable_iff.mpr
    ⟨_,nat_rec hu (const false) hs,funext fun x => propext ?_⟩
  let run (k : ℕ) := Nat.rec (motive := fun _ => Bool) false
    (fun i b => step x (i,b)) k
  have he (k : ℕ) : (∃ i < k, P x i) ↔ run k = true := by
    induction k with
    | zero => simp [run]
    | succ k ih =>
      change (∃ i < k+1, P x i) ↔ (run k || decide (P x k)) = true
      rw [Bool.or_eq_true,decide_eq_true_iff,← ih]
      constructor
      · rintro ⟨i,hi,h⟩
        by_cases e : i = k
        · exact Or.inr (e ▸ h)
        · exact Or.inl ⟨i,by omega,h⟩
      · rintro (⟨i,hi,h⟩ | h)
        · exact ⟨i,by omega,h⟩
        · exact ⟨k,by omega,h⟩
  exact he (u x)

theorem line_power_computable (B : ℕ) : Computable (fun k : ℕ => B ^ k) := by
  let step (_ : ℕ) (p : ℕ × ℕ) := p.2 * B
  have hs : Computable₂ step :=
    Primrec.nat_mul.to_comp.comp (snd.comp snd) (const B)
  refine (nat_rec Computable.id (const 1) hs).of_eq fun k => ?_
  change Nat.rec (motive := fun _ => ℕ) 1 (fun i a => step k (i,a)) k = B ^ k
  have he (l : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 1 (fun i a => step k (i,a)) l = B ^ l := by
    induction l with
    | zero => exact (pow_zero B).symm
    | succ l ih => exact (congrArg (fun a => a * B) ih).trans (pow_succ B l).symm
  exact he k

theorem line_range_computable (hB : 2 ≤ B) {a : X → ℕ} (ha : Computable a) :
    ComputablePred (fun x => ∃ t : ℕ, a x = t * B ^ t) := by
  have ht : ComputablePred (fun y : X × ℕ => a y.1 = y.2 * B ^ y.2) := by
    refine ComputablePred.computable_iff.mpr
      ⟨_,Primrec.eq.decide.to_comp.comp (ha.comp fst)
        (Primrec.nat_mul.to_comp.comp snd ((line_power_computable B).comp snd)),
        funext fun _ => propext ?_⟩
    simp
  refine (line_bounded_exists (P := fun x t => a x = t * B ^ t)
    (Primrec.succ.to_comp.comp ha) ht).of_eq fun x => ?_
  constructor
  · rintro ⟨t,_,h⟩
    exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    have hl := Nat.le_mul_of_pos_right t (Nat.pow_pos (by omega : 0 < B) (n := t))
    exact ⟨t,by omega,h⟩

def LineInt (f : X → ℤ) : Prop :=
  ∃ p q : X → ℕ, Computable p ∧ Computable q ∧
    ∀ x, f x = (p x : ℤ) - (q x : ℤ)

theorem line_int_const (a : ℤ) : LineInt (fun _ : X => a) := by
  refine ⟨_,_,const a.toNat,const (-a).toNat,fun _ => ?_⟩
  change a = (a.toNat : ℤ) - ((-a).toNat : ℤ)
  omega

theorem line_int_nat {a : X → ℕ} (ha : Computable a) :
    LineInt (fun x => (a x : ℤ)) :=
  ⟨_,_,ha,const 0,fun _ => by simp⟩

theorem line_int_comp {f : X → ℤ} {g : Y → X} (hf : LineInt f)
    (hg : Computable g) : LineInt (fun y => f (g y)) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  exact ⟨_,_,hp.comp hg,hq.comp hg,fun y => h (g y)⟩

theorem line_int_add {f g : X → ℤ} (hf : LineInt f) (hg : LineInt g) :
    LineInt (fun x => f x + g x) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  obtain ⟨r,s,hr,hs,k⟩ := hg
  refine ⟨_,_,Primrec.nat_add.to_comp.comp hp hr,
    Primrec.nat_add.to_comp.comp hq hs,fun x => ?_⟩
  change f x + g x = ((p x + r x : ℕ) : ℤ) - ((q x + s x : ℕ) : ℤ)
  rw [h x,k x,Int.natCast_add,Int.natCast_add]
  omega

theorem line_int_mul_nat {f : X → ℤ} {a : X → ℕ}
    (hf : LineInt f) (ha : Computable a) :
    LineInt (fun x => f x * (a x : ℤ)) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  refine ⟨_,_,Primrec.nat_mul.to_comp.comp hp ha,
    Primrec.nat_mul.to_comp.comp hq ha,fun x => ?_⟩
  change f x * (a x : ℤ) =
    ((p x * a x : ℕ) : ℤ) - ((q x * a x : ℕ) : ℤ)
  rw [h x,sub_mul,Int.natCast_mul,Int.natCast_mul]

theorem line_int_sum {f : Fin n → X → ℤ} (hf : ∀ j, LineInt (f j)) :
    LineInt (fun x => ∑ j, f j x) := by
  choose p q hp hq h using hf
  refine ⟨_,_,line_sum_computable hp,line_sum_computable hq,fun x => ?_⟩
  simp only [h,Nat.cast_sum,Finset.sum_sub_distrib]

theorem line_int_eq {f g : X → ℤ} (hf : LineInt f) (hg : LineInt g) :
    ComputablePred (fun x => f x = g x) := by
  obtain ⟨p,q,hp,hq,h⟩ := hf
  obtain ⟨r,s,hr,hs,k⟩ := hg
  refine ComputablePred.computable_iff.mpr
    ⟨_,Primrec.eq.decide.to_comp.comp (Primrec.nat_add.to_comp.comp hp hs)
      (Primrec.nat_add.to_comp.comp hr hq),funext fun x => propext ?_⟩
  simp only [decide_eq_true_iff,h,k]
  omega

theorem line_affine_member [Fintype R] [Fintype J] (hB : 2 ≤ B)
    (M : X → R → Fin n → ℤ) (col : J → Fin n)
    (u v : X → R → ℤ) (b : X → ℕ) (a : X → Fin n → ℕ)
    (hM : ∀ i j, LineInt (fun x => M x i j))
    (hu : ∀ i, LineInt (fun x => u x i))
    (hv : ∀ i, LineInt (fun x => v x i))
    (hb : Computable b) (ha : ∀ j, Computable (fun x => a x j)) :
    ComputablePred (fun x => a x ∈ lineFiber B (M x) col
      (fun i => u x i + (b x : ℤ) * v x i)) := by
  apply line_pred_and
  · apply line_pred_all (P := fun i x =>
      (∑ j, M x i j * (a x j : ℤ)) = u x i + (b x : ℤ) * v x i)
    intro i
    have hl := line_int_sum (f := fun j x => M x i j * (a x j : ℤ))
      (fun j => line_int_mul_nat (hM i j) (ha j))
    exact (line_int_eq hl (line_int_add (hu i) (line_int_mul_nat (hv i) hb))).of_eq
      fun x => by rw [mul_comm (v x i)]
  · exact line_pred_all (fun k x => ∃ t : ℕ, a x (col k) = t * B ^ t)
      (fun k => line_range_computable hB (ha (col k)))

end
end FixedQuery.Astra
