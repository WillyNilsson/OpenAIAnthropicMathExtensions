import Extensions.Astra0018

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {Q S : Type} {put : Q → S} {get : S → Q}

def AgeReader.transport (R : AgeReader Q) (put : Q → S) (get : S → Q) :
    AgeReader S where
  init := put R.init
  step t a q := put (R.step t a (get q))
  event t a j q := R.event t a j (get q)
  count := R.count
  rule := R.rule
  width := R.width

theorem ageAdvance_transport (d : ℕ → Q → Q)
    (hk : ∀ q, get (put q) = q) {s t : ℕ} (ht : s < t) (n : S) :
    ageAdvance (fun i x => put (d i (get x))) s t n =
      put (ageAdvance d s t (get n)) := by
  change s+1 ≤ t at ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ageAdvance_next _ le_rfl,ageAdvance_next d le_rfl]
    simp [ageAdvance_start]
  | succ t ht ih =>
    have hs : s ≤ t := by omega
    rw [ageAdvance_next _ hs,ageAdvance_next d hs]
    simp only [Function.comp_apply,ih,hk]

theorem AgeReader.Bounded.transport {R : AgeReader Q} (h : R.Bounded)
    (hk : ∀ q, get (put q) = q) :
    (R.transport put get).Bounded := by
  intro w hw s A
  obtain ⟨t,ht,C,hC,cover⟩ := h w hw s (A.map get)
  refine ⟨t,ht,C.map put,?_,?_⟩
  · rw [List.length_map]
    exact hC
  intro n hn
  change ageAdvance (fun i x => put (R.step i (w i) (get x))) s t n ∈ C.map put
  rw [ageAdvance_transport (fun i => R.step i (w i)) hk ht n]
  exact List.mem_map.mpr ⟨_,cover _ (List.mem_map.mpr ⟨n,hn,rfl⟩),rfl⟩

theorem AgeReader.transport_iff (R : AgeReader Q)
    (hk : ∀ q, get (put q) = q) (w : ℕ → List Bool) :
    (R.transport put get).Accepts w ↔ R.Accepts w := by
  have hs (t : ℕ) : (R.transport put get).state w t = put (R.state w t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [AgeReader.state_next (R.transport put get),AgeReader.state_next R,ih]
      simp only [AgeReader.transport,hk]
  have hb : (R.transport put get).bits w = R.bits w := by
    unfold AgeReader.bits
    apply eventBits_tail (N := 0)
    intro j t _
    rw [hs]
    simp only [AgeReader.transport,hk]
  change R.rule ((R.transport put get).bits w) = true ↔ R.rule (R.bits w) = true
  rw [hb]

def ageSplit (z : ℤ) : ℕ × ℕ := (z.toNat,(-z).toNat)

theorem ageDiff_split (z : ℤ) : ageDiff (ageSplit z) = z :=
  Int.toNat_sub_toNat_neg z

theorem ageSignedDiv {B : ℕ} (hB : 2 ≤ B) (x y : ℕ) :
    ageDiff ((x + y * (B-1)) / B,y) = ageDiff (x,y) / (B : ℤ) := by
  have he : (x : ℤ) - y + (y : ℤ) * B = ↑(x + y * (B-1)) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ B),Nat.cast_one]
    ring
  have h := Int.add_mul_ediv_right ((x : ℤ) - y) (y : ℤ)
    (c := (B : ℤ)) (by omega)
  rw [he,← Int.natCast_ediv] at h
  simp only [ageDiff]
  omega

variable {X : Type} [Primcodable X]

theorem ageSplitDiff_computable {p : X → ℕ × ℕ} (hp : Computable p) :
    Computable (fun x => ageSplit (ageDiff (p x))) := by
  have hx := fst.comp hp
  have hy := snd.comp hp
  refine ((Primrec.nat_sub.to_comp.comp hx hy).pair
    (Primrec.nat_sub.to_comp.comp hy hx)).of_eq fun x => ?_
  apply Prod.ext <;> simp only [ageSplit,ageDiff] <;> omega

theorem ageSplitDiv_computable {B : ℕ} (hB : 2 ≤ B)
    {p : X → ℕ × ℕ} (hp : Computable p) :
    Computable (fun x => ageSplit (ageDiff (p x) / (B : ℤ))) := by
  have hx := fst.comp hp
  have hy := snd.comp hp
  have hr := Primrec.nat_div.to_comp.comp
    (Primrec.nat_add.to_comp.comp hx
      (Primrec.nat_mul.to_comp.comp hy (const (B-1)))) (const B)
  refine (ageSplitDiff_computable (hr.pair hy)).of_eq fun x => ?_
  exact congrArg ageSplit (ageSignedDiv hB (p x).1 (p x).2)

theorem ageSignedStep_computable {B : ℕ} (hB : 2 ≤ B)
    {p q : X → ℕ × ℕ} (hp : Computable p) (hq : Computable q) :
    Computable (fun x =>
      ageSplit ((ageDiff (p x) + ageDiff (q x)) / (B : ℤ))) := by
  have hx := Primrec.nat_add.to_comp.comp (fst.comp hp) (fst.comp hq)
  have hy := Primrec.nat_add.to_comp.comp (snd.comp hp) (snd.comp hq)
  refine (ageSplitDiv_computable hB (hx.pair hy)).of_eq fun x => ?_
  apply congrArg (fun z : ℤ => ageSplit (z / (B : ℤ)))
  simp only [ageDiff,Nat.cast_add]
  omega

theorem ageDiffTest_computable {p : X → ℕ × ℕ} (hp : Computable p) :
    Computable (fun x => decide (0 ≤ ageDiff (p x))) := by
  refine (ageLe_computable (snd.comp hp) (fst.comp hp)).of_eq fun x => ?_
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff,ageDiff,sub_nonneg]
  exact Int.ofNat_le.symm

def ageSignedReader (B : ℕ) (p : AgeAffine) : AgeReader (ℕ × ℕ) :=
  (ageAffineReader B p).transport ageSplit ageDiff

theorem ageSigned_effective {B : ℕ} (hB : 2 ≤ B) :
    AgeEffective (ageSignedReader B) := by
  refine ⟨ageSplitDiff_computable fst,?_,?_,const 1,?_,const 2⟩
  · apply Computable₂.mk
    exact ageSignedStep_computable hB snd
      (ageAffineDigit_computable (fst.comp fst)
        (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst)))
  · apply Computable₂.mk
    exact ageDiffTest_computable snd
  · apply Computable₂.mk
    exact (Primrec.list_getD false).to_comp.comp snd (const 0)

theorem ageSigned_ttInf {B : ℕ} (hB : 2 ≤ B)
    {p : ℕ → AgeAffine} (hp : Computable p) :
    Tarski.TTInf (fun z =>
      ageIndexSat (fun i xs => 0 ≤ ageAffineEval B (p i) xs) z []) := by
  refine ageIndex_ttInf ((ageSigned_effective hB).recode.precomp hp) ?_ ?_
  · intro z
    exact ((ageAffineReader_bounded hB (p z)).transport ageDiff_split).recode
  · intro z xs
    rw [AgeReader.recode_iff]
    unfold ageSignedReader
    rw [AgeReader.transport_iff _ ageDiff_split,ageAffineReader_iff hB]

end
end FixedQuery.Astra
