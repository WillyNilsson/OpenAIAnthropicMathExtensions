import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Extensions.Parity

/-! Integral interpolation on one progression. If the kth forward
difference is divisible by p^(2k), a value taken infinitely often
must already occur at the first point. Only finite polynomials are
needed. The number of roots used need not be effectively bounded. -/
namespace Extensions.Interpolation
open NormalForm Polynomial Finset

def delta (s : ℕ) (u : Seq) : ℕ → Seq
  | 0 => u
  | k+1 => fun n => delta s u k (n+s) - delta s u k n

theorem newton (s : ℕ) (u : Seq) (a n i : ℕ) :
    delta s u i (a+s*n) =
      ∑ j ∈ range (n+1), (n.choose j:ℤ)*delta s u (i+j) a := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [show a+s*(n+1)=a+s*n+s by ring,
      show delta s u i (a+s*n+s) = delta s u (i+1) (a+s*n)+delta s u i (a+s*n)
        by rw [delta,sub_add_cancel],ih,ih]
    conv_rhs => rw [sum_range_succ']
    have ext : (∑ j ∈ range (n+1), (n.choose (j+1):ℤ)*delta s u (i+(j+1)) a) =
        ∑ j ∈ range n, (n.choose (j+1):ℤ)*delta s u (i+(j+1)) a := by
      rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : n < n+1)]
      simp
    rw [sum_range_succ' (fun j => (n.choose j:ℤ)*delta s u (i+j) a),← ext]
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,← add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,show i+1+j=i+j+1 by omega]

/-- At d distinct integer roots, any multiple of M times a high
degree polynomial can be replaced by a multiple of M of degree < d. -/
private theorem interpolate (s : Finset ℕ) (f g : ℤ[X]) (M : ℤ)
    (h : f.natDegree < s.card)
    (z : ∀ i ∈ s, (f+C M*g).eval (i:ℤ) = 0) : M ∣ (f+C M*g).eval 0 := by
  let t : ℤ[X] := ∏ i ∈ s, (X-C (i:ℤ))
  have mt : t.Monic := monic_prod_X_sub_C _ _
  have dt : t.natDegree = s.card := natDegree_finsetProd_X_sub_C_eq_card _ _
  have nt : t ≠ 1 := by intro e; rw [e,natDegree_one] at dt; omega
  have sm := natDegree_modByMonic_lt g mt nt
  have q : f+C M*(g %ₘ t) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : s => (i.val:ℤ)) (fun a b e => Subtype.ext (Int.ofNat_inj.mp e))
    · intro i
      have m : t.eval (i.val:ℤ) = 0 := by
        unfold t
        rw [eval_prod]
        exact prod_eq_zero i.property (by simp)
      simpa only [modByMonic_eq_sub_mul_div,eval_add,eval_mul,eval_sub,m,zero_mul,sub_zero]
        using z i.val i.property
    · rw [Fintype.card_coe]
      exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h
        ((natDegree_C_mul_le _ _).trans_lt (by omega)))
  have g' := congrArg (eval (0:ℤ)) q
  simp only [eval_add,eval_mul,eval_C,eval_zero] at g' ⊢
  exact ⟨g.eval 0-(g %ₘ t).eval 0,by linear_combination g'⟩

variable {p : ℕ} [hp : Fact p.Prime]

private noncomputable def unitPart (p i : ℕ) := i.factorial / p^multiplicity p i.factorial

private theorem unit (i : ℕ) : p.Coprime (unitPart p i) := by
  apply hp.out.coprime_iff_not_dvd.mpr
  have e : p^multiplicity p i.factorial * unitPart p i = i.factorial :=
    Nat.mul_div_cancel' (pow_multiplicity_dvd _ _)
  have f : unitPart p i ≠ 0 := by
    intro h; rw [h,mul_zero] at e; exact (Nat.factorial_ne_zero i) e.symm
  rw [dvd_iff_multiplicity_ne_zero f,unitPart,Nat.multiplicity_div_pow
    (pow_multiplicity_dvd _ _),Nat.sub_self]
  simp

private theorem clear {i d : ℕ} {a : ℤ} (h : unitPart p i ∣ d)
    (e : (p:ℤ)^(2*i) ∣ a) : ∃ w : ℤ, (d:ℤ)*a = (p:ℤ)^i*w*i.factorial := by
  let m := multiplicity p i.factorial
  have l : m ≤ i := multiplicity_factorial_le p i
  have f : (p:ℤ)^m*unitPart p i = i.factorial := by
    exact_mod_cast (show p^m*unitPart p i = i.factorial from
      Nat.mul_div_cancel' (pow_multiplicity_dvd _ _))
  obtain ⟨b,rfl⟩ := h
  obtain ⟨c,rfl⟩ := e
  refine ⟨(p:ℤ)^(i-m)*b*c,?_⟩
  rw [Nat.cast_mul,← f,show 2*i = i+(i-m)+m by omega,pow_add,pow_add]
  ring

omit hp in
theorem repeated (hp' : p.Prime) (u : Seq) (a s : ℕ)
    (h : ∀ i, (p:ℤ)^(2*i) ∣ delta s u i a) (y : ℤ)
    (e : {n : ℕ | u (a+s*n)=y}.Infinite) : u a = y := by
  let : Fact p.Prime := ⟨hp'⟩
  let k := (u a-y).natAbs+1
  obtain ⟨S,hs,sz⟩ := e.exists_subset_card_eq k
  let N := k+S.sup id+1
  have hN : k ≤ N := by unfold N; omega
  let d := ∏ j ∈ range N, unitPart p j
  have cop : p.Coprime d := Nat.Coprime.prod_right (fun i _ => unit i)
  have coeff (j : ℕ) : ∃ w : ℤ, j < N →
      (d:ℤ)*delta s u j a = (p:ℤ)^j*w*j.factorial := by
    by_cases t : j < N
    · obtain ⟨w,z⟩ := clear (dvd_prod_of_mem (unitPart p) (mem_range.mpr t)) (h j)
      exact ⟨w,fun _ => z⟩
    exact ⟨0,fun b => (t b).elim⟩
  choose w hw using coeff
  let term (j : ℕ) : ℤ[X] := C ((p:ℤ)^j*w j)*descPochhammer ℤ j
  let f := (∑ j ∈ range k, term j)-C ((d:ℤ)*y)
  let g := ∑ j ∈ Ico k N, C ((p:ℤ)^(j-k)*w j)*descPochhammer ℤ j
  have low : f.natDegree < S.card := by
    have pos : 0 < k := Nat.succ_pos _
    have b : (∑ j ∈ range k, term j).natDegree ≤ k-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have l := mem_range.mp hi
      apply (natDegree_C_mul_le _ _).trans
      rw [descPochhammer_natDegree]
      omega
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (by omega) (by rw [natDegree_C]; omega))
  have val (n : ℕ) (t : n < N) :
      (f+C ((p:ℤ)^k)*g).eval (n:ℤ) = d*(u (a+s*n)-y) := by
    have idg : C ((p:ℤ)^k)*g = ∑ j ∈ Ico k N, term j := by
      unfold g
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      have := (mem_Ico.mp hj).1
      rw [← mul_assoc,← map_mul,← mul_assoc,← pow_add,Nat.add_sub_of_le this]
    rw [idg,show f = _ from rfl,sub_add_eq_add_sub,sum_range_add_sum_Ico _ hN,eval_sub,
      eval_C,mul_sub,eval_finsetSum]
    congr 1
    have z := newton s u a n 0
    simp only [delta,Nat.zero_add] at z
    rw [z,Finset.mul_sum,← sum_range_add_sum_Ico _ (show n+1 ≤ N from t)]
    have b (j : ℕ) (l : j < N) :
        (term j).eval (n:ℤ) = d*((n.choose j:ℤ)*delta s u j a) := by
      unfold term
      rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,← hw j l]
      ring
    rw [sum_eq_zero (s := Ico (n+1) N) (fun j hj => by
      rw [b _ (mem_Ico.mp hj).2,Nat.choose_eq_zero_of_lt (mem_Ico.mp hj).1]; simp),add_zero]
    exact sum_congr rfl fun j hj => b j ((mem_range.mp hj).trans_le t)
  have z := interpolate S f g ((p:ℤ)^k) low (fun i hi => by
    rw [val i (by have b : i ≤ S.sup id := le_sup (f := id) hi; unfold N; omega),
      show u (a+s*i)=y from hs hi,sub_self,mul_zero])
  have v := val 0 (by unfold N; omega)
  simp only [Nat.cast_zero,mul_zero,add_zero] at v
  rw [v,← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at z
  have m := (cop.pow_left k).dvd_of_dvd_mul_left z
  by_contra f
  have n := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr f)) m
  have l : k < p^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp'.two_le k)
  unfold k at *
  omega
end Extensions.Interpolation
