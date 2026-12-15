import Extensions.Astra0021

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

abbrev AgeMixed := AgeAffine × AgeAffine

abbrev AgeTest := ℕ × AgeMixed

def ageMixedEval (B : ℕ) (p : AgeMixed) (x : ℕ) (xs : List ℕ) : ℤ :=
  ageLinear p.1 (Tarski.lookup x) + ageAffineEval B p.2 xs

def ageTestSat (B : ℕ) (p : AgeTest) (x : ℕ) (xs : List ℕ) : Prop :=
  if p.1 = 0 then 0 ≤ ageMixedEval B p.2 x xs
  else (p.1 : ℤ) ∣ ageMixedEval B p.2 x xs

def ageMixedAdd (p q : AgeMixed) : AgeMixed :=
  (ageAffineAdd p.1 q.1,ageAffineAdd p.2 q.2)

def ageMixedScale (s : ℕ × ℕ) (p : AgeMixed) : AgeMixed :=
  (ageAffineScale s p.1,ageAffineScale s p.2)

def ageMixedTail (p : AgeMixed) : AgeMixed :=
  (ageAffineTail p.1,p.2)

def ageMixedLift (n : ℕ) (p : AgeMixed) : AgeMixed :=
  (p.1,ageAffineShift n p.2)

theorem ageMixedEval_add (B : ℕ) (p q : AgeMixed) (x : ℕ) (xs : List ℕ) :
    ageMixedEval B (ageMixedAdd p q) x xs =
      ageMixedEval B p x xs + ageMixedEval B q x xs := by
  simp only [ageMixedEval,ageMixedAdd,ageAffineEval,ageLinear_add]
  ring

theorem ageMixedEval_scale (B : ℕ) (s : ℕ × ℕ) (p : AgeMixed)
    (x : ℕ) (xs : List ℕ) :
    ageMixedEval B (ageMixedScale s p) x xs = ageDiff s * ageMixedEval B p x xs := by
  simp only [ageMixedEval,ageMixedScale,ageAffineEval,ageLinear_scale,mul_add]

theorem ageMixedEval_split (B : ℕ) (p : AgeMixed) (x y : ℕ) (xs : List ℕ) :
    ageMixedEval B p (Nat.pair y x) xs =
      ageDiff (ageAffineHead p.1) * y + ageMixedEval B (ageMixedTail p) x xs := by
  simp only [ageMixedEval,ageMixedTail,
    ageLinear_split p.1 (Tarski.lookup x) (Tarski.lookup (Nat.pair y x)) y
      (Tarski.lookup_pair_zero y x) (Tarski.lookup_pair_succ y x),add_assoc]

theorem ageMixedEval_lift (B : ℕ) (p : AgeMixed) (x : ℕ) (us xs : List ℕ) :
    ageMixedEval B (ageMixedLift us.length p) x (us ++ xs) =
      ageMixedEval B p x xs := by
  have he (j : ℕ) : (us ++ xs).getD (j + us.length) 0 = xs.getD j 0 := by
    induction us with
    | nil => rfl
    | cons k us ih =>
      simpa only [List.cons_append,List.length_cons,Nat.add_succ,
        List.getD_eq_getElem?_getD,List.getElem?_cons_succ] using ih
  simp only [ageMixedEval,ageMixedLift,ageAffineEval,ageLinear_shift,he]

def ageClearTerm (d : ℕ) (N p : AgeMixed) : AgeMixed :=
  ageMixedAdd (ageMixedScale (ageAffineHead p.1) N)
    (ageMixedScale (d,0) (ageMixedTail p))

def ageClearTest (d : ℕ) (N : AgeMixed) (p : AgeTest) : AgeTest :=
  (d * p.1,ageClearTerm d N p.2)

theorem ageMixedEval_clear (B x : ℕ) (xs : List ℕ) {d y : ℕ} {N : AgeMixed}
    (h : ageMixedEval B N x xs = (d : ℤ) * y) (p : AgeMixed) :
    ageMixedEval B (ageClearTerm d N p) x xs =
      (d : ℤ) * ageMixedEval B p (Nat.pair y x) xs := by
  rw [ageClearTerm,ageMixedEval_add,ageMixedEval_scale,ageMixedEval_scale,
    h,ageMixedEval_split]
  have he : ageDiff (d,0) = (d : ℤ) := by simp [ageDiff]
  rw [he]
  ring

theorem ageTestSat_clear (B x : ℕ) (xs : List ℕ) {d y : ℕ} (hd : 0 < d)
    {N : AgeMixed} (h : ageMixedEval B N x xs = (d : ℤ) * y) (p : AgeTest) :
    ageTestSat B (ageClearTest d N p) x xs ↔
      ageTestSat B p (Nat.pair y x) xs := by
  have hd' : 0 < (d : ℤ) := by omega
  simp only [ageTestSat,ageClearTest,ageMixedEval_clear B x xs h]
  by_cases hm : p.1 = 0
  · simp only [hm,mul_zero,if_true]
    exact mul_nonneg_iff_of_pos_left hd'
  · have hdm := Nat.mul_ne_zero hd.ne' hm
    simp only [hdm,hm,if_false,Int.natCast_mul]
    exact Int.mul_dvd_mul_iff_left hd'.ne'

theorem ageTestSat_clear_lift (B x : ℕ) (us xs : List ℕ) {d y : ℕ} (hd : 0 < d)
    {N : AgeMixed} (h : ageMixedEval B N x xs = (d : ℤ) * y) (p : AgeTest) :
    ageTestSat B (ageClearTest d (ageMixedLift us.length N) p) x (us ++ xs) ↔
      ageTestSat B p (Nat.pair y x) (us ++ xs) :=
  ageTestSat_clear B x (us ++ xs) hd ((ageMixedEval_lift B N x us xs).trans h) p

theorem ageTestSat_guard (B x : ℕ) (xs : List ℕ) {d : ℕ} (hd : 0 < d)
    (N : AgeMixed) :
    ageTestSat B (0,N) x xs ∧ ageTestSat B (d,N) x xs ↔
      ∃ y : ℕ, ageMixedEval B N x xs = (d : ℤ) * y := by
  simp only [ageTestSat,hd.ne',if_false,if_true]
  constructor
  · rintro ⟨hn,k,hk⟩
    have hk' : 0 ≤ k :=
      Int.nonneg_of_mul_nonneg_right (hk ▸ hn) (by omega : 0 < (d : ℤ))
    exact ⟨k.toNat,by rw [Int.toNat_of_nonneg hk']; exact hk⟩
  · rintro ⟨y,hy⟩
    rw [hy]
    exact ⟨Int.mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg y),
      ⟨(y : ℤ),rfl⟩⟩

variable {X : Type} [Primcodable X]

theorem ageMixedAdd_computable {p q : X → AgeMixed}
    (hp : Computable p) (hq : Computable q) :
    Computable (fun x => ageMixedAdd (p x) (q x)) :=
  (ageAffineAdd_computable (fst.comp hp) (fst.comp hq)).pair
    (ageAffineAdd_computable (snd.comp hp) (snd.comp hq))

theorem ageMixedScale_computable {s : X → ℕ × ℕ} {p : X → AgeMixed}
    (hs : Computable s) (hp : Computable p) :
    Computable (fun x => ageMixedScale (s x) (p x)) :=
  (ageAffineScale_computable hs (fst.comp hp)).pair
    (ageAffineScale_computable hs (snd.comp hp))

theorem ageMixedTail_computable : Computable ageMixedTail :=
  (ageAffineTail_computable.comp fst).pair snd

theorem ageMixedLift_computable {n : X → ℕ} {p : X → AgeMixed}
    (hn : Computable n) (hp : Computable p) :
    Computable (fun x => ageMixedLift (n x) (p x)) :=
  (fst.comp hp).pair (ageAffineShift_computable hn (snd.comp hp))

theorem ageClearTest_computable {d : X → ℕ} {N : X → AgeMixed} {p : X → AgeTest}
    (hd : Computable d) (hN : Computable N) (hp : Computable p) :
    Computable (fun x => ageClearTest (d x) (N x) (p x)) := by
  have ht := snd.comp hp
  exact (Primrec.nat_mul.to_comp.comp hd (fst.comp hp)).pair
    (ageMixedAdd_computable
      (ageMixedScale_computable (ageAffineHead_computable.comp (fst.comp ht)) hN)
      (ageMixedScale_computable (hd.pair (const 0)) (ageMixedTail_computable.comp ht)))

end
end FixedQuery.Astra
