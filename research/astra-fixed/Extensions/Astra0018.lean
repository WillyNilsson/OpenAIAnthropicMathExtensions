import Extensions.Astra0017

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

abbrev AgeCoeffs := List (ℕ × ℕ)

abbrev AgeAffine := (ℕ × ℕ) × AgeCoeffs × AgeCoeffs

def ageDiff (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

def ageDot (L : AgeCoeffs) (f : ℕ → ℕ) : ℕ :=
  (L.map fun p => p.2 * f p.1).sum

def ageLinear (p : AgeAffine) (f : ℕ → ℕ) : ℤ :=
  ageDiff p.1 + ageDiff (ageDot p.2.1 f,ageDot p.2.2 f)

def ageAffineEval (B : ℕ) (p : AgeAffine) (xs : List ℕ) : ℤ :=
  ageLinear p (fun j => xs.getD j 0 * B ^ xs.getD j 0)

def ageSignal (t : ℕ) (a : List Bool) (j : ℕ) : ℕ :=
  cond (a.getD j false) t 0

def ageAffineDigit (p : AgeAffine) (t : ℕ) (a : List Bool) : ℕ × ℕ :=
  (ageDot p.2.1 (ageSignal t a),ageDot p.2.2 (ageSignal t a))

theorem ageNatListSum_computable :
    Computable (fun L : List ℕ => L.sum) := by
  let step (L : List ℕ) (p : ℕ × ℕ) := p.2 + L.getD p.1 0
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.nat_add.to_comp.comp (snd.comp snd)
      ((Primrec.list_getD 0).to_comp.comp fst (fst.comp snd))
  refine (Computable.nat_rec list_length (const 0) hs).of_eq fun L => ?_
  have h (n : ℕ) (hn : n ≤ L.length) :
      Nat.rec (motive := fun _ => ℕ) 0 (fun k q => step L (k,q)) n =
        (L.take n).sum := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : n < L.length := hn
      rw [List.take_succ_eq_append_getElem ht,List.sum_append]
      simp only [step,ih ht.le]
      simp [List.getD_eq_getElem?_getD,ht]
  simpa using h _ (Nat.le_refl _)

variable {X : Type} [Primcodable X]

theorem ageDot_computable {L : X → AgeCoeffs} {f : X → ℕ → ℕ}
    (hL : Computable L) (hf : Computable₂ f) :
    Computable (fun x => ageDot (L x) (f x)) := by
  have hm : Computable₂ (fun x (p : ℕ × ℕ) => p.2 * f x p.1) := by
    apply Computable₂.mk
    exact Primrec.nat_mul.to_comp.comp (snd.comp snd)
      (hf.comp fst (fst.comp snd))
  exact ageNatListSum_computable.comp (ageListMap_computable (0,0) hL hm)

theorem ageAffineDigit_computable {p : X → AgeAffine} {t : X → ℕ}
    {a : X → List Bool} (hp : Computable p) (ht : Computable t)
    (ha : Computable a) :
    Computable (fun x => ageAffineDigit (p x) (t x) (a x)) := by
  have hf : Computable₂ (fun x => ageSignal (t x) (a x)) := by
    apply Computable₂.mk
    exact Computable.cond
      ((Primrec.list_getD false).to_comp.comp (ha.comp fst) snd)
      (ht.comp fst) (const 0)
  exact (ageDot_computable (fst.comp (snd.comp hp)) hf).pair
    (ageDot_computable (snd.comp (snd.comp hp)) hf)

theorem ageDot_cons (p : ℕ × ℕ) (L : AgeCoeffs) (f : ℕ → ℕ) :
    ageDot (p :: L) f = p.2 * f p.1 + ageDot L f := by
  simp [ageDot]

theorem ageSignal_stable (B : ℕ) (xs : List ℕ) (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∑ i ∈ Finset.range n, ageSignal i (ageMarks xs i) j * B ^ i) =
        xs.getD j 0 * B ^ xs.getD j 0 := by
  induction xs generalizing j with
  | nil =>
    exact ⟨0,fun _ _ => by
      simp [ageSignal,ageMarks,List.getD_eq_getElem?_getD]⟩
  | cons k xs ih =>
    cases j with
    | zero =>
      refine ⟨k+1,fun n hn => ?_⟩
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hn)]
      · simp [ageSignal,ageMarks,List.getD_eq_getElem?_getD]
      · intro i _ hik
        simp [ageSignal,ageMarks,List.getD_eq_getElem?_getD,Ne.symm hik]
    | succ j =>
      simpa [ageSignal,ageMarks,List.getD_eq_getElem?_getD] using ih j

theorem ageDot_stable (B : ℕ) (xs : List ℕ) (L : AgeCoeffs) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∑ i ∈ Finset.range n,
        ageDot L (ageSignal i (ageMarks xs i)) * B ^ i) =
      ageDot L (fun j => xs.getD j 0 * B ^ xs.getD j 0) := by
  induction L with
  | nil => exact ⟨0,fun _ _ => by simp [ageDot]⟩
  | cons p L ih =>
    obtain ⟨M,hM⟩ := ageSignal_stable B xs p.1
    obtain ⟨N,hN⟩ := ih
    refine ⟨max M N,fun n hn => ?_⟩
    simp only [ageDot_cons,add_mul,Finset.sum_add_distrib,mul_assoc]
    rw [← Finset.mul_sum,hM n (by omega),hN n (by omega)]

theorem ageAffine_stable (B : ℕ) (p : AgeAffine) (xs : List ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ageDiff p.1 + (∑ i ∈ Finset.range n,
        ageDiff (ageAffineDigit p i (ageMarks xs i)) * (B : ℤ)^i) =
      ageAffineEval B p xs := by
  obtain ⟨M,hM⟩ := ageDot_stable B xs p.2.1
  obtain ⟨N,hN⟩ := ageDot_stable B xs p.2.2
  refine ⟨max M N,fun n hn => ?_⟩
  simp only [ageAffineEval,ageLinear,ageAffineDigit,ageDiff,sub_mul,
    Finset.sum_sub_distrib,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_sum,
    hM n (by omega),hN n (by omega)]

def ageAffineReader (B : ℕ) (p : AgeAffine) : AgeReader ℤ :=
  ageSignReader B (ageDiff p.1) (fun t a => ageDiff (ageAffineDigit p t a))

theorem ageAffineReader_bounded {B : ℕ} (hB : 2 ≤ B) (p : AgeAffine) :
    (ageAffineReader B p).Bounded :=
  ageSignReader_bounded hB _ _

theorem ageAffineReader_iff {B : ℕ} (hB : 2 ≤ B) (p : AgeAffine)
    (xs : List ℕ) :
    (ageAffineReader B p).Accepts (ageMarks xs) ↔ 0 ≤ ageAffineEval B p xs := by
  obtain ⟨N,hN⟩ := ageAffine_stable B p xs
  exact ageSignReader_iff hB (ageDiff p.1)
    (fun t a => ageDiff (ageAffineDigit p t a)) (ageMarks xs) (N := N) hN

end
end FixedQuery.Astra
