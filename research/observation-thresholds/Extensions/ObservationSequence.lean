import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
Disturbance of a sequence of actual binary complex matrix projections.
This file treats arbitrary finite dimensions, including zero, and sequences
of any finite length. Repeated projections are allowed. Outcomes with equal
matrices occur separately in the list. Trace norms here are unnormalized.
-/

open Matrix
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace Extensions.ObservationSequence

abbrev Mat (n : Type) := Matrix n n ℂ

variable {n : Type} [Fintype n]

def ip (A B : Mat n) : ℝ := (Aᴴ * B).trace.re
def sq (A : Mat n) : ℝ := ip A A

private lemma symm (A B : Mat n) : ip A B = ip B A := by
  unfold ip
  conv_lhs => rw [← conjTranspose_conjTranspose B]
  rw [← conjTranspose_mul, trace_conjTranspose]
  rfl

private lemma pos (A : Mat n) : 0 ≤ sq A :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1

private lemma sub_left (A B C : Mat n) : ip (A - B) C = ip A C - ip B C := by
  simp only [ip, conjTranspose_sub, sub_mul, trace_sub, Complex.sub_re]

private lemma sub_right (A B C : Mat n) : ip A (B - C) = ip A B - ip A C := by
  simp only [ip, mul_sub, trace_sub, Complex.sub_re]

private lemma add_left (A B C : Mat n) : ip (A + B) C = ip A C + ip B C := by
  simp only [ip, conjTranspose_add, add_mul, trace_add, Complex.add_re]

private lemma add_right (A B C : Mat n) : ip A (B + C) = ip A B + ip A C := by
  simp only [ip, mul_add, trace_add, Complex.add_re]

private lemma diff (A B : Mat n) :
    sq (A-B) = sq A + sq B - 2*ip A B := by
  rw [sq,sub_left,sub_right,sub_right,symm B A]
  unfold sq
  ring

private lemma young (A B : Mat n) :
    4 * ip A B ≤ 4 * sq A + sq B := by
  have hp := pos (A+A-B)
  rw [diff,add_left,show sq (A+A) = 4*sq A by
    unfold sq
    rw [add_left, add_right]
    ring] at hp
  linarith

structure Test (n : Type) [Fintype n] where
  p : Mat n
  herm : pᴴ = p
  idem : p * p = p

variable [DecidableEq n]

def Test.q (T : Test n) : Mat n := 1-T.p

private lemma qstar (T : Test n) : T.qᴴ = T.q := by
  rw [Test.q,conjTranspose_sub,conjTranspose_one,T.herm]

private lemma qq (T : Test n) : T.q*T.q = T.q := by
  simp only [Test.q, sub_mul, mul_sub, one_mul, mul_one, T.idem, sub_self, sub_zero]

private lemma pq (T : Test n) : T.p*T.q = 0 := by
  rw [Test.q,mul_sub,mul_one,T.idem,sub_self]

private lemma qp (T : Test n) : T.q*T.p = 0 := by
  rw [Test.q,sub_mul,one_mul,T.idem,sub_self]

def channel (T : Test n) (A : Mat n) : Mat n := T.p*A*T.p + T.q*A*T.q

private lemma selfadj (T : Test n) (A B : Mat n) :
    ip A (channel T B) = ip (channel T A) B := by
  rw [channel,channel, add_right,add_left]
  congr 1
  · unfold ip
    rw [conjTranspose_mul,conjTranspose_mul,T.herm, ← Matrix.mul_assoc,
      trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  · unfold ip
    rw [conjTranspose_mul,conjTranspose_mul,qstar, ← Matrix.mul_assoc,
      trace_mul_cycle]
    simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
private lemma compressed (P Q A : Mat n) :
    P*(Q*A*Q)*P = (P*Q)*A*(Q*P) := by
  simp only [Matrix.mul_assoc]

private lemma idem (T : Test n) (A : Mat n) :
    channel T (channel T A) = channel T A := by
  simp only [channel, mul_add,add_mul,compressed,T.idem,qq,pq,qp,
    mul_zero,zero_mul,add_zero,zero_add]

private lemma residual (T : Test n) (A B : Mat n) :
    ip (A-channel T A) (B-channel T B) = ip A B - ip A (channel T B) := by
  rw [sub_left, sub_right, sub_right, ←selfadj, ←selfadj, idem]
  ring

private lemma discarded (T : Test n) (A : Mat n) :
    sq (A-channel T A) = sq A - sq (channel T A) := by
  unfold sq
  rw [residual, ← selfadj T A (channel T A),idem]

private lemma iso (P A : Mat n) (hp : P*Pᴴ=1) : sq (A*P) = sq A := by
  unfold sq ip
  rw [conjTranspose_mul, trace_mul_comm (Pᴴ*Aᴴ), ← Matrix.mul_assoc,
    Matrix.mul_assoc A P Pᴴ, hp, Matrix.mul_one, trace_mul_comm]

private lemma projdiff (T : Test n) (A : Mat n) :
    sq (A-channel T A) = sq (A*T.p-T.p*A) := by
  have hp : (T.p - T.q)*(T.p - T.q)ᴴ = 1 := by
    rw [conjTranspose_sub,T.herm,qstar,sub_mul,mul_sub,mul_sub,T.idem,pq,qp,qq,Test.q]
    abel
  have e : A-channel T A = (A*T.p-T.p*A)*(T.p-T.q) := by
    rw [channel, Test.q]
    simp only [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, T.idem]
    abel
  rw [e,iso _ _ hp]

/-- Later measurements are consed at the head. -/
def run : List (Test n) → Mat n → Mat n
  | [], A => A
  | T :: ts, A => channel T (run ts A)

/-- Sum of squared Hilbert-Schmidt commutators in the initial matrix. -/
def cost : List (Test n) → Mat n → ℝ
  | [], _ => 0
  | T :: ts, A => sq (A*T.p-T.p*A) + cost ts A

private lemma potential (ts : List (Test n)) (A : Mat n) :
    4 * (sq A - ip A (run ts A)) ≤ 4 * cost ts A + sq A - sq (run ts A) := by
  induction ts with
  | nil => simp [run,cost,sq]
  | cons T ts ih =>
    simp only [run,cost]
    have h := young (A-channel T A) (run ts A-channel T (run ts A))
    rw [residual,projdiff,discarded] at h
    linarith

/-- Dephasing cannot disturb the trace pairing more than a sum of the
individual squared commutators. No commutation hypotheses are assumed. -/
theorem disturbance (ts : List (Test n)) (A : Mat n) :
    2 * (sq A - ip A (run ts A)) ≤ 4 * cost ts A := by
  have h := pos (A - run ts A)
  rw [diff] at h
  linarith only [h, potential ts A]

/-- Every transcript occurs, including zero and coincident outcomes. -/
def branches : List (Test n) → List (Mat n)
  | [] => [1]
  | T :: ts =>
    (branches ts).map (fun K => T.p*K) ++ (branches ts).map (fun K => T.q*K)

omit [DecidableEq n] in
private lemma sum_lift (ks : List (Mat n)) (P A : Mat n) :
    ((ks.map (fun K => P*K)).map (fun J => J*A*Jᴴ)).sum =
    P*(ks.map (fun J => J*A*Jᴴ)).sum*Pᴴ := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [mul_add, add_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- The nonselective channel equals the sum over all actual ordered branches. -/
theorem branches_apply (ts : List (Test n)) (A : Mat n) :
    ((branches ts).map (fun K => K*A*Kᴴ)).sum = run ts A := by
  induction ts with
  | nil => simp [branches, run]
  | cons T ts ih =>
    rw [branches, List.map_append, List.sum_append, sum_lift, sum_lift,
      T.herm,qstar,ih,run,channel]

private lemma run_one (ts : List (Test n)) : run ts 1 = 1 := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    rw [run, ih, channel, mul_one, mul_one, T.idem,qq,Test.q]
    abel

private lemma trace_run (ts : List (Test n)) (A : Mat n) :
    (run ts A).trace = A.trace := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    rw [run,channel,trace_add,trace_mul_cycle,trace_mul_cycle T.q, T.idem,qq,
      ← trace_add,← add_mul,show T.p+T.q=1 by rw [Test.q]; abel,one_mul,ih]

private lemma term (K A : Mat n) :
    sq (A*K - K*A) =
      (Aᴴ * A * (K * 1 * Kᴴ)).trace.re +
      (K * (A*Aᴴ) * Kᴴ).trace.re - 2*ip A (K*A*Kᴴ) := by
  rw [diff,Matrix.mul_one]
  have e1 : sq (A*K) = (Aᴴ * A * (K*Kᴴ)).trace.re := by
    unfold sq ip
    rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm Kᴴ]
    simp only [Matrix.mul_assoc]
  have e2 : sq (K*A) = (K * (A*Aᴴ) * Kᴴ).trace.re := by
    unfold sq ip
    rw [conjTranspose_mul, trace_mul_comm (Aᴴ*Kᴴ)]
    simp only [Matrix.mul_assoc]
  have e3 : ip (A*K) (K*A) = ip A (K*A*Kᴴ) := by
    unfold ip
    rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm Kᴴ]
    simp only [Matrix.mul_assoc]
  rw [e1,e2,e3]

private lemma terms (ks : List (Mat n)) (A : Mat n) :
    (ks.map (fun K => sq (A*K - K*A))).sum =
      (Aᴴ*A * (ks.map (fun K => K*1*Kᴴ)).sum).trace.re +
      (ks.map (fun K => K*(A*Aᴴ)*Kᴴ)).sum.trace.re -
      2 * ip A (ks.map (fun K => K*A*Kᴴ)).sum := by
  induction ks with
  | nil => simp [ip]
  | cons K ks ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [term,ih,mul_add,trace_add,trace_add,Complex.add_re,Complex.add_re,add_right]
    ring

/-- Sharp form of the disturbance identity on the explicit branch product list. -/
theorem sum_identity (ts : List (Test n)) (A : Mat n) :
    ((branches ts).map (fun K => sq (A*K-K*A))).sum =
      2 * (sq A - ip A (run ts A)) := by
  rw [terms, branches_apply, branches_apply, branches_apply, run_one, trace_run,
    Matrix.mul_one, trace_mul_comm A Aᴴ]
  unfold sq
  change ip A A + ip A A - 2 * ip A (run ts A) = _
  ring

/-- For every ordered list of actual binary orthogonal projections and
every matrix, sum over all recorded branch products with multiplicities. -/
theorem sum_commutators (ts : List (Test n)) (A : Mat n) :
    ((branches ts).map (fun K => sq (A*K-K*A))).sum ≤ 4 * cost ts A := by
  rw [sum_identity]
  exact disturbance ts A

/-- Unnormalized mass of the two ways a binary readout can change, for
one fixed intervening measurement transcript. -/
def wrong (R : Test n) (K : Mat n) : ℝ :=
  sq (R.p*K*R.q) + sq (R.q*K*R.p)

private lemma wrong_eq (R : Test n) (K : Mat n) :
    wrong R K = sq (R.p*K - K*R.p) := by
  have he : R.p*K - K*R.p = R.p*K*R.q - R.q*K*R.p := by
    simp only [Test.q,mul_sub,sub_mul,one_mul,mul_one,Matrix.mul_assoc]
    abel
  have h0 : ip (R.p*K*R.q) (R.q*K*R.p) = 0 := by
    rw [ip,conjTranspose_mul,conjTranspose_mul,R.herm]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc R.p R.q, pq]
    simp
  rw [he,diff,h0,wrong]
  ring

/-- On the maximally mixed input, the left-hand side is dimension times
the unconditional probability that a second reading of R disagrees with
a first reading separated by the intervening list of measurements. -/
theorem reread_error (ts : List (Test n)) (R : Test n) :
    ((branches ts).map (wrong R)).sum ≤ 4 * cost ts R.p := by
  rw [show wrong R = (fun K => sq (R.p*K-K*R.p)) from funext (wrong_eq R)]
  exact sum_commutators ts R.p

omit [DecidableEq n] in
private lemma sq_adj (K : Mat n) : sq Kᴴ = sq K := by
  unfold sq ip
  rw [conjTranspose_conjTranspose, trace_mul_comm]

omit [DecidableEq n] in
private lemma sq_neg (K : Mat n) : sq (-K) = sq K := by
  simp [sq,ip]

omit [DecidableEq n] in
private lemma cost_adj (ts : List (Test n)) (L : Mat n) : cost ts Lᴴ = cost ts L := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    rw [cost,cost,ih,←sq_adj (L*T.p-T.p*L),conjTranspose_sub,conjTranspose_mul,
      conjTranspose_mul, T.herm, ←neg_sub (T.p*Lᴴ),sq_neg]

omit [DecidableEq n] in
private lemma pcontract (A : Mat n) (h : A*Aᴴ*A = A) (K : Mat n) :
    sq (A*K) ≤ sq K := by
  have h' : (Aᴴ * A)*(Aᴴ * A) = Aᴴ * A := by
    rw [Matrix.mul_assoc,←Matrix.mul_assoc A Aᴴ,h]
  have h1 : sq (A*K) = ip K ((Aᴴ*A)*K) := by
    simp only [sq,ip,conjTranspose_mul,Matrix.mul_assoc]
  have h2 : sq ((Aᴴ*A)*K) = ip K ((Aᴴ*A)*K) := by
    unfold sq ip
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Aᴴ*A), h']
  have hm := pos (K-(Aᴴ*A)*K)
  rw [diff,h2] at hm
  linarith

omit [DecidableEq n] in
private lemma padj (A : Mat n) (h : A*Aᴴ*A = A) : Aᴴ*Aᴴᴴ*Aᴴ = Aᴴ := by
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using congrArg (fun M => Mᴴ) h

omit [DecidableEq n] in
private lemma cauchy (A B : Mat n) :
    |ip A B| ≤ Real.sqrt (sq A) * Real.sqrt (sq B) := by
  have h (t : ℝ) : 0 ≤ t^2 * sq A + sq B - 2*t*ip A B := by
    have e : ip (t • A) B = t * ip A B := by
      simp [ip, Matrix.smul_mul]
    have f : sq (t • A) = t^2 * sq A := by
      simp [sq, ip, Matrix.smul_mul, Matrix.mul_smul, pow_two,mul_assoc]
    have hp := pos (t • A - B)
    rw [diff,f,e] at hp
    linarith
  have b : ip A B ^ 2 ≤ sq A * sq B := by
    by_cases h0 : sq A = 0
    · by_cases g : ip A B = 0
      · simp [g,h0]
      · have d := h ((sq B + 1)/(2*ip A B))
        rw [h0,mul_zero,zero_add,mul_right_comm (2:ℝ) _ (ip A B),mul_div_cancel₀ _ (by aesop)] at d
        linarith
    have d := h (ip A B / sq A)
    have hpos : 0 < sq A := lt_of_le_of_ne (pos A) (Ne.symm h0)
    field_simp at d
    nlinarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (pos A)]
  exact Real.sqrt_le_sqrt b

omit [DecidableEq n] in
private lemma sq_cyc (L K : Mat n) :
    (Lᴴ*L*(K*Kᴴ)).trace.re = sq (L*K) := by
  rw [sq,ip,conjTranspose_mul,Matrix.mul_assoc Kᴴ, trace_mul_comm Kᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
private lemma split (L K : Mat n) :
    ((Lᴴ*L - L*Lᴴ)*(K*Kᴴ)).trace.re =
       ip (L*K) (L*K-K*L) + ip (Kᴴ*L) (L*Kᴴ-Kᴴ*L) := by
  have eq1 : ip (L*K) (K*L) = ip (Kᴴ*L) (L*Kᴴ) := by
    unfold ip
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc Kᴴ, trace_mul_comm Kᴴ]
    simp only [Matrix.mul_assoc]
  have eq2 : ip (Kᴴ*L) (Kᴴ*L) = (L*Lᴴ*(K*Kᴴ)).trace.re := by
    rw [ip, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc Lᴴ,trace_mul_comm Lᴴ,trace_mul_comm (L*Lᴴ)]
    simp only [Matrix.mul_assoc]
  rw [sub_mul,trace_sub,Complex.sub_re,sub_right,sub_right,eq1,eq2,sq_cyc,sq]
  ring

omit [DecidableEq n] in
private lemma commute_adj (K L : Mat n) :
    sq (L*Kᴴ-Kᴴ*L) = sq (Lᴴ*K-K*Lᴴ) := by
  rw [← sq_adj (L*Kᴴ-Kᴴ*L),conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose, ←neg_sub (Lᴴ*K),sq_neg]

omit [Fintype n] [DecidableEq n] in
private lemma sum_enum (ks : List (Mat n)) (f : Mat n → ℝ) :
    (ks.map f).sum = ∑ i, f (ks.get i) := by
  conv_lhs => rw [← List.ofFn_get ks, List.map_ofFn, List.sum_ofFn]
  rfl

omit [DecidableEq n] in
private lemma sq_total (ks : List (Mat n)) :
    (ks.map sq).sum = ((ks.map (fun K => K*Kᴴ)).sum).trace.re := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
    simp only [List.map_cons, List.sum_cons, trace_add, Complex.add_re, ih]
    unfold sq ip
    rw [trace_mul_comm]

private lemma size_total (ts : List (Test n)) :
    (∑ i, sq ((branches ts).get i)) = (Fintype.card n : ℝ) := by
  have he := branches_apply ts 1
  simp only [mul_one,run_one] at he
  rw [←sum_enum _ sq, sq_total, he, trace_one]
  simp

private lemma cs_sum (ts : List (Test n)) (L : Mat n) :
    (∑ i, Real.sqrt (sq ((branches ts).get i)) *
           Real.sqrt (sq (L*(branches ts).get i-(branches ts).get i*L))) ≤
       Real.sqrt (Fintype.card n : ℝ) * (2 * Real.sqrt (cost ts L)) := by
  have h := Real.sum_sqrt_mul_sqrt_le (f := fun i => sq ((branches ts).get i))
      (g := fun i => sq (L*(branches ts).get i-(branches ts).get i*L))
      Finset.univ (fun _ => pos _) (fun _ => pos _)
  apply le_trans h
  rw [size_total]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have he := sum_commutators ts L
  rw [sum_enum] at he
  have ht := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at ht
  rw [show Real.sqrt 4 = 2 by
    rw [show (4:ℝ) = 2*2 by norm_num]
    exact Real.sqrt_mul_self (by norm_num)] at ht
  exact ht

/-- Trace bias of the switch V†U on the unnormalized maximally mixed
input. Both factors are partial isometries. The list includes every
intervening binary outcome. Divide through by dimension to read this with
a normalized trace and use normalized squared norms in the cost. -/
theorem switch_bound (ts : List (Test n)) (U V : Mat n)
    (hu : U*Uᴴ*U = U) (hv : V*Vᴴ*V = V) :
    let L := Vᴴ*U
    ((branches ts).map (fun K => |((Lᴴ*L-L*Lᴴ)*(K*Kᴴ)).trace.re|)).sum ≤
      4 * Real.sqrt (Fintype.card n : ℝ) * Real.sqrt (cost ts L) := by
  intro L
  have h1 (K : Mat n) : sq (L*K) ≤ sq K := by
    unfold L
    rw [Matrix.mul_assoc]
    exact (pcontract _ (padj V hv) _).trans (pcontract _ hu _)
  have h2 (K : Mat n) : sq (Kᴴ*L) ≤ sq K := by
    rw [←sq_adj,conjTranspose_mul,conjTranspose_conjTranspose]
    unfold L
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    exact (pcontract _ (padj U hu) _).trans (pcontract _ hv _)
  have per (K : Mat n) : |((Lᴴ*L-L*Lᴴ)*(K*Kᴴ)).trace.re| ≤
      Real.sqrt (sq K) * Real.sqrt (sq (L*K-K*L)) +
      Real.sqrt (sq K) * Real.sqrt (sq (Lᴴ*K-K*Lᴴ)) := by
    rw [split, ←commute_adj K L]
    apply (abs_add_le _ _).trans
    exact add_le_add
      ((cauchy _ _).trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (h1 K)) (Real.sqrt_nonneg _)))
      ((cauchy _ _).trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (h2 K)) (Real.sqrt_nonneg _)))
  rw [sum_enum]
  apply le_trans (Finset.sum_le_sum (fun i _ => per ((branches ts).get i)))
  rw [Finset.sum_add_distrib]
  apply le_trans (add_le_add (cs_sum ts L) (cs_sum ts Lᴴ))
  rw [cost_adj]
  exact le_of_eq (by ring)

#print axioms Extensions.ObservationSequence.disturbance
#print axioms Extensions.ObservationSequence.branches_apply
#print axioms Extensions.ObservationSequence.sum_identity
#print axioms Extensions.ObservationSequence.sum_commutators
#print axioms Extensions.ObservationSequence.reread_error
#print axioms Extensions.ObservationSequence.switch_bound

end Extensions.ObservationSequence
