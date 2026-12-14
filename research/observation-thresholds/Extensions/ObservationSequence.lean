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

/-- The subnormalized amplitude on one prescribed sequence of outcomes.
    As for run, the latest measurement comes first in the list. -/
def accepted : List (Test n) → Mat n → Mat n
  | [], A => A
  | T :: ts, A => T.p * accepted ts A

def initialLoss : List (Test n) → Mat n → ℝ
  | [], _ => 0
  | T :: ts, A => sq (T.q*A) + initialLoss ts A

private lemma allowed_ip (T : Test n) (A B : Mat n) :
    ip (T.q*A) (T.q*B) = ip A B - ip A (T.p*B) := by
  rw [ip, conjTranspose_mul, qstar]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc T.q,qq,Test.q,sub_mul,one_mul]
  simp only [mul_sub,trace_sub,Complex.sub_re,ip]

private lemma loss_step (T : Test n) (A : Mat n) :
    sq (T.q*A) = sq A - sq (T.p*A) := by
  rw [sq, allowed_ip]
  have h : ip A (T.p*A) = sq (T.p*A) := by
    rw [sq, ip, ip, conjTranspose_mul,T.herm,Matrix.mul_assoc, ← Matrix.mul_assoc T.p,T.idem]
  rw [h]
  rfl

private lemma path_potential (ts : List (Test n)) (A : Mat n) :
    4 * (sq A - ip A (accepted ts A)) ≤
      4 * initialLoss ts A + sq A - sq (accepted ts A) := by
  induction ts with
  | nil => simp [accepted,initialLoss,sq]
  | cons T ts ih =>
    have h := young (T.q*A) (T.q*accepted ts A)
    rw [allowed_ip, loss_step T (accepted ts A)] at h
    rw [accepted,initialLoss]
    linarith only [ih,h]

/-- A union bound for one ordered branch, including a branch of correct
    answers chosen by adaptive control. A may be a purification matrix. -/
theorem ordered_union (ts : List (Test n)) (A : Mat n) :
    sq A - sq (accepted ts A) ≤ 4 * initialLoss ts A := by
  have hh := pos (A - accepted ts A)
  rw [diff] at hh
  linarith only [hh,path_potential ts A]


/-! One measurement for all functions of a hidden history.
The ambient matrix space here is the support of the sum of the
prior-weighted density operators. Hence the total is positive definite.
The bound uses raw traces and does not require the prior to sum to one.
-/

open Finset
variable {ι γ : Type} [Fintype ι] [Fintype γ] [DecidableEq γ]

def groupTable (A : ι → Mat n) (f : ι → γ) (y : γ) : Mat n :=
  ∑ x, if f x = y then A x else 0

def payoff (B M : γ → Mat n) : ℝ :=
  ∑ y, ((B y * M y).trace).re

def historyTest (A : ι → Mat n) (x : ι) : Mat n :=
  let D := (CFC.sqrt (∑ z, A z))⁻¹
  D * A x * D

private lemma sqrt_eq (R : Mat n) (hR : R.PosSemidef) :
    CFC.sqrt R * CFC.sqrt R = R := by
  rw [← pow_two, CFC.sq_sqrt R hR.nonneg]

theorem history_measurement (A : ι → Mat n)
    (hA : ∀ x, (A x).PosSemidef) (hs : (∑ x, A x).PosDef) :
    (∀ x, (historyTest A x).PosSemidef) ∧ (∑ x, historyTest A x) = 1 ∧
    ∀ x, CFC.sqrt (∑ z, A z) * historyTest A x * CFC.sqrt (∑ z, A z) = A x := by
  let R := CFC.sqrt (∑ z, A z)
  have he : R*R = ∑ z, A z := sqrt_eq _ hs.posSemidef
  have hp : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hu : IsUnit R := by
    apply (isUnit_pow_iff (show 2 ≠ (0 : ℕ) by decide)).mp
    rw [pow_two, he]
    exact hs.isUnit
  have hleft := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hu)
  have hright := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hu)
  refine ⟨?_,?_,?_⟩
  · intro x
    have h := (hA x).mul_mul_conjTranspose_same R⁻¹
    rw [hp.inv.isHermitian.eq] at h
    exact h
  · change ∑ x, R⁻¹ * A x * R⁻¹ = 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← he, ← Matrix.mul_assoc,
      hleft, one_mul, hright]
  · intro x
    change R*(R⁻¹*A x*R⁻¹)*R = A x
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hright,one_mul,
      Matrix.mul_assoc,hleft,mul_one]

omit [DecidableEq n] [Fintype n] [Fintype γ] in
private lemma group_positive (A : ι → Mat n) (h : ∀ i, (A i).PosSemidef)
    (f : ι → γ) (y : γ) : (groupTable A f y).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  split
  · exact h _
  · exact Matrix.PosSemidef.zero

omit [DecidableEq n] [Fintype n] in
private lemma group_sum (A : ι → Mat n) (f : ι → γ) :
    ∑ y, groupTable A f y = ∑ x, A x := by
  simp only [groupTable]
  rw [Finset.sum_comm]
  simp

theorem grouped_measurement (A : ι → Mat n)
    (hA : ∀ x, (A x).PosSemidef) (hs : (∑ x, A x).PosDef) (f : ι → γ) :
    (∀ y, (groupTable (historyTest A) f y).PosSemidef) ∧
    (∑ y, groupTable (historyTest A) f y) = 1 ∧
    ∀ y, CFC.sqrt (∑ z, A z) * groupTable (historyTest A) f y *
       CFC.sqrt (∑ z, A z) = groupTable A f y := by
  obtain ⟨hp,h1,he⟩ := history_measurement A hA hs
  refine ⟨group_positive _ hp f,by rw [group_sum,h1],?_⟩
  intro y
  rw [groupTable, groupTable, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact he i
  · simp

private lemma weighted_square (R X : Mat n) (hR : R.PosSemidef) (hX : Xᴴ = X) :
    0 ≤ (R*X*R*X).trace.re := by
  let B := CFC.sqrt R
  have hb : Bᴴ = B := (CFC.sqrt_nonneg R).posSemidef.isHermitian.eq
  have he : B*B = R := sqrt_eq _ hR
  have h := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (B*X*B)).trace_nonneg).1
  rw [conjTranspose_mul,conjTranspose_mul,hb,hX, trace_mul_comm _ (B*X*B)] at h
  have eq : B*X*B*(B*(X*B)) = B*X*R*X*B := by
    rw [← he]
    simp only [Matrix.mul_assoc]
  rw [eq,trace_mul_cycle,← Matrix.mul_assoc,← Matrix.mul_assoc,he] at h
  exact h

private lemma trace_pos_mul (A B : Mat n) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  have h := (Complex.nonneg_iff.mp
    (hB.conjTranspose_mul_mul_same (CFC.sqrt A)).trace_nonneg).1
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,
      trace_mul_cycle, sqrt_eq A hA] at h
  exact h

private lemma payoff_step (R M T : Mat n) (hR : R.PosSemidef)
    (hM : M.PosSemidef) (hT : T.PosSemidef) (hm : M ≤ 1) :
    2 * (R*T*R*M).trace.re ≤ ((R*R)*M).trace.re + (R*T*R*T).trace.re := by
  have he : (M-T)ᴴ=M-T := by rw [conjTranspose_sub,hM.isHermitian.eq,hT.isHermitian.eq]
  have h := weighted_square R (M-T) hR he
  have hat : (R*M*R*T).trace = (R*T*R*M).trace := by
    rw [Matrix.mul_assoc (R*M), trace_mul_comm (R*M),← Matrix.mul_assoc]
  simp only [mul_sub,sub_mul,trace_sub,hat,Complex.sub_re] at h
  have hm' : (1-M).PosSemidef := (sub_nonneg.mpr hm).posSemidef
  have hr := hM.conjTranspose_mul_mul_same R
  rw [hR.isHermitian.eq] at hr
  have h1 := trace_pos_mul _ _ hr hm'
  rw [mul_sub,mul_one,trace_sub,trace_mul_cycle R M R,Complex.sub_re] at h1
  linarith

/-- Grouping the same physical measurement by ANY function f of the
    history has at most twice the error of any measurement for f alone.
    The input matrices include the prior. Work in a basis of their joint support. -/
theorem simultaneous_history (A : ι → Mat n)
    (hA : ∀ x, (A x).PosSemidef) (hs : (∑ x, A x).PosDef) (f : ι → γ)
    (M : γ → Mat n) (hm : ∀ y, (M y).PosSemidef) (hone : ∑ y, M y = 1) :
    (∑ x, A x).trace.re - payoff (groupTable A f) (groupTable (historyTest A) f) ≤
          2*((∑ x, A x).trace.re - payoff (groupTable A f) M) := by
  let R := CFC.sqrt (∑ x, A x)
  obtain ⟨hp,_,he⟩ := grouped_measurement A hA hs f
  have hr : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hsq : R * R = ∑ x, A x := sqrt_eq _ hs.posSemidef
  have h (y : γ) :
      2 * (groupTable A f y * M y).trace.re ≤
        ((∑ x, A x)*M y).trace.re +
         (groupTable A f y * groupTable (historyTest A) f y).trace.re := by
    have hmy : M y ≤ 1 :=
      (Finset.single_le_sum (f := M) (fun j _ => (hm j).nonneg) (mem_univ y)).trans_eq hone
    have hh := payoff_step _ _ _ hr (hm y) (hp y) hmy
    have hh' : R * groupTable (historyTest A) f y * R = groupTable A f y := he y
    rw [hsq,hh'] at hh
    exact hh
  have he' := Finset.sum_le_sum (s := Finset.univ) (fun y _ => h y)
  have trm : (∑ y, ((∑ x, A x)*M y).trace.re) = (∑ x, A x).trace.re := by
    rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,hone,mul_one]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,trm] at he'
  unfold payoff
  linarith only [he']

/-! Optimal binary decision and parity on actual complex matrices.
    Distances use half the trace norm, and effects can be joint. -/
open scoped Kronecker
variable {m : Type} [Fintype m] [DecidableEq m]

def distance (A B : Mat n) : ℝ := (CFC.abs (A-B)).trace.re / 2

def effect (E : Mat n) : Prop := E.PosSemidef ∧ (1-E).PosSemidef

theorem abs_tensor (A : Mat n) (B : Mat m) :
    CFC.abs (A ⊗ₖ B) = CFC.abs A ⊗ₖ CFC.abs B := by
  have hp := ((CFC.abs_nonneg A).posSemidef.kronecker
    (CFC.abs_nonneg B).posSemidef).nonneg
  apply (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg (A ⊗ₖ B)) hp).mpr
  rw [← Matrix.mul_kronecker_mul,CFC.abs_mul_abs,CFC.abs_mul_abs,
    star_eq_conjTranspose,star_eq_conjTranspose,star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul]

def halfMix (A B : Mat n) : Mat n := (1/2 : ℝ) • (A+B)

/-- Trace distance between the two mixtures for even and odd parity. -/
theorem tensor_parity (A B : Mat n) (C D : Mat m) :
    distance (halfMix (A ⊗ₖ C) (B ⊗ₖ D)) (halfMix (A ⊗ₖ D) (B ⊗ₖ C)) =
        distance A B * distance C D := by
  have he : (A ⊗ₖ C) + (B ⊗ₖ D) - ((A ⊗ₖ D) + (B ⊗ₖ C)) =
      (A-B) ⊗ₖ (C-D) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.kronecker_apply]
    ring
  have hzero := (Complex.nonneg_iff.mp
    (CFC.abs_nonneg (A-B)).posSemidef.trace_nonneg).2
  rw [distance,halfMix,halfMix,← smul_sub,he,CFC.abs_smul,abs_tensor,
    Matrix.trace_smul,Matrix.trace_kronecker,Complex.smul_re, smul_eq_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    Complex.mul_re,← hzero,distance,distance]
  ring

private lemma one_side (X E : Mat n) (hx : X.IsHermitian) (hz : X.trace = 0)
    (he : effect E) : (X * E).trace.re ≤ (CFC.abs X).trace.re / 2 := by
  have h1 : (CFC.abs X - X).PosSemidef := by
    rw [CFC.abs_sub_self X hx.isSelfAdjoint,two_smul]
    exact (CFC.negPart_nonneg X).posSemidef.add (CFC.negPart_nonneg X).posSemidef
  have h2 : (CFC.abs X + X).PosSemidef := by
    rw [CFC.abs_add_self X hx.isSelfAdjoint,two_smul]
    exact (CFC.posPart_nonneg X).posSemidef.add (CFC.posPart_nonneg X).posSemidef
  have ha := trace_pos_mul _ _ h1 he.1
  have hb := trace_pos_mul _ _ h2 he.2
  simp only [mul_sub,sub_mul,add_mul,mul_one,trace_add,trace_sub,
    Complex.add_re,Complex.sub_re,hz,Complex.zero_re] at ha hb
  linarith

private lemma spectral_test (X : Mat n) (hx : X.IsHermitian) :
    ∃ E : Mat n, effect E ∧ X*E+X*E = CFC.abs X + X := by
  let U := Unitary.conjStarAlgAut ℂ _ hx.eigenvectorUnitary
  let L : Mat n := diagonal (RCLike.ofReal ∘ hx.eigenvalues)
  let D : Mat n := diagonal (fun i => if 0 ≤ hx.eigenvalues i then 1 else 0)
  have he : X = U L := hx.spectral_theorem
  have hd : D * D = D := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    split <;> simp
  have hD : D.PosSemidef := by
    unfold D
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    split <;> simp
  have hm : star (U D) = U D := by rw [← map_star, hD.isHermitian.isSelfAdjoint.star_eq]
  have hi : U D * U D = U D := by rw [← map_mul,hd]
  have hp : (U D).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (U D)
    rw [← star_eq_conjTranspose,hm,hi] at h
    exact h
  have hq : (1-U D).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1-U D)
    rw [← star_eq_conjTranspose,star_sub,star_one,hm,sub_mul,one_mul,mul_sub,mul_one,hi,
      sub_self,sub_zero] at h
    exact h
  refine ⟨U D,⟨hp,hq⟩,?_⟩
  let W : Mat n := diagonal (RCLike.ofReal ∘ (‖·‖ : ℝ → ℝ) ∘ hx.eigenvalues)
  have hab : CFC.abs X = U W := by
    rw [CFC.abs_eq_cfc_norm X hx.isSelfAdjoint,hx.cfc_eq]
    rfl
  rw [hab,he,← map_mul,← map_add,← map_add]
  apply congrArg U
  unfold L D W
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply,Matrix.diagonal_apply_eq, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal,Real.norm_eq_abs]
    split
    next h => rw [abs_of_nonneg h]; ring
    next h => rw [abs_of_neg (not_le.mp h),Complex.ofReal_neg]; ring
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Binary Helstrom variational formula on a finite-dimensional system.
    For equal-trace positive inputs it suffices to optimize one effect. -/
theorem binary_optimum (A B : Mat n) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ht : A.trace=B.trace) :
    IsGreatest {p : ℝ | ∃ E : Mat n, effect E ∧ p = ((A-B)*E).trace.re}
      (distance A B) := by
  have h : (A-B).IsHermitian := ha.isHermitian.sub hb.isHermitian
  have z : (A-B).trace=0 := by rw [trace_sub,ht,sub_self]
  constructor
  · obtain ⟨E,hE,he⟩ := spectral_test _ h
    refine ⟨E,hE,?_⟩
    have h' := congrArg (fun M : Mat n => M.trace.re) he
    simp only [trace_add,Complex.add_re,z,Complex.zero_re] at h'
    unfold distance
    linarith
  · rintro p ⟨E,hE,rfl⟩
    exact one_side _ E h z hE

/-- Mixtures with equal priors of tensor-product states are normalized. -/
theorem half_state (A B : Mat n) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ht : A.trace=1) (hu : B.trace=1) :
    (halfMix A B).PosSemidef ∧ (halfMix A B).trace = 1 := by
  constructor
  · have hs : (0 : ℝ) ≤ 1 / 2 := by norm_num
    exact (smul_nonneg hs (ha.add hb).nonneg).posSemidef
  · rw [halfMix,trace_smul,trace_add,ht,hu,Complex.real_smul]
    norm_num

/-- An operational consequence of tensor_parity. Among all joint binary
    effects the best success at equal priors for the parity of two independent
    fair hidden bits equals (1 + distance A B * distance C D)/2. -/
theorem best_joint_parity (A B : Mat n) (C D : Mat m)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef) (hd : D.PosSemidef)
    (ta : A.trace = 1) (tb : B.trace = 1) (tc : C.trace = 1) (td : D.trace = 1) :
    let X := halfMix (A ⊗ₖ C) (B ⊗ₖ D)
    let Y := halfMix (A ⊗ₖ D) (B ⊗ₖ C)
    IsGreatest {p : ℝ | ∃ E : Mat (n × m), effect E ∧
       p = ((X*E).trace.re + (Y*(1-E)).trace.re) / 2}
      ((1+distance A B * distance C D)/2) := by
  intro X Y
  obtain ⟨hx,tx⟩ : X.PosSemidef ∧ X.trace = 1 :=
    half_state _ _ (ha.kronecker hc) (hb.kronecker hd)
      (by rw [trace_kronecker,ta,tc,one_mul]) (by rw [trace_kronecker,tb,td,one_mul])
  obtain ⟨hy,ty⟩ : Y.PosSemidef ∧ Y.trace = 1 :=
    half_state _ _ (ha.kronecker hd) (hb.kronecker hc)
      (by rw [trace_kronecker,ta,td,one_mul]) (by rw [trace_kronecker,tb,tc,one_mul])
  obtain ⟨⟨E,hE,he⟩,hmax⟩ := binary_optimum X Y hx hy (tx.trans ty.symm)
  have heq : distance X Y = distance A B * distance C D := tensor_parity _ _ _ _
  rw [← heq]
  have pay (F : Mat (n × m)) : (X*F).trace.re + (Y*(1-F)).trace.re =
      1+((X-Y)*F).trace.re := by
    rw [mul_sub,mul_one,sub_mul,trace_sub,trace_sub,ty,Complex.sub_re,
      Complex.sub_re,Complex.one_re]
    ring
  constructor
  · exact ⟨E,hE,by rw [pay E,he]⟩
  · rintro p ⟨F,hF,rfl⟩
    have hu : ((X-Y)*F).trace.re ≤ distance X Y := hmax ⟨F,hF,rfl⟩
    rw [pay F]
    linarith

#print axioms Extensions.ObservationSequence.abs_tensor
#print axioms Extensions.ObservationSequence.tensor_parity
#print axioms Extensions.ObservationSequence.binary_optimum
#print axioms Extensions.ObservationSequence.half_state
#print axioms Extensions.ObservationSequence.best_joint_parity
#print axioms Extensions.ObservationSequence.history_measurement
#print axioms Extensions.ObservationSequence.grouped_measurement
#print axioms Extensions.ObservationSequence.simultaneous_history

#print axioms Extensions.ObservationSequence.ordered_union
#print axioms Extensions.ObservationSequence.disturbance
#print axioms Extensions.ObservationSequence.branches_apply
#print axioms Extensions.ObservationSequence.sum_identity
#print axioms Extensions.ObservationSequence.sum_commutators
#print axioms Extensions.ObservationSequence.reread_error
#print axioms Extensions.ObservationSequence.switch_bound

end Extensions.ObservationSequence
