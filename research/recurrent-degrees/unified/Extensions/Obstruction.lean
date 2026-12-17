import Extensions.Exact

/-! No classification by the minimal equation alone, even up to
pointwise error one. A pair with identical annihilators can hide
and reveal the nonnegative range of any given integer recurrence. -/
namespace Extensions.Obstruction
open Recurrences Content Substitution Pooling FixedQuery Formula Clock Terms

abbrev Seq := ℕ → ℤ

/-- All integral shift polynomials, including nonmonic relations. -/
inductive Op : (Seq → Seq) → Prop
  | zero : Op (fun _ _ => 0)
  | shift (k : ℕ) : Op (fun u n => u (n+k))
  | sub {p q} (a : Op p) (b : Op q) : Op (fun u n => p u n - q u n)
  | scale (a : ℤ) {p} (h : Op p) : Op (fun u n => a * p u n)

def Same (u v : Seq) : Prop := ∀ p, Op p → (p u = 0 ↔ p v = 0)

def d (n : ℕ) : ℤ := if n%4 = 1 then 1 else if n%4 = 3 then -1 else 0

def row (u : Seq) (t : ℕ) (n : ℕ) : ℤ :=
  (if n%2 = 0 then 2*((n/4 : ℕ) : ℤ)+2 else 8*u (n/4)+4) + t*d n

variable {p q : Seq → Seq} {u v : Seq} {r : ℕ} {c : Fin r → ℤ}

private theorem rot (n : ℕ) : d (n+2) = -d n := by
  unfold d
  split_ifs <;> omega

private theorem Op.move (hp : Op p) (u : Seq) (k : ℕ) :
    p (fun n => u (n+k)) = fun n => p u (n+k) := by
  induction hp with
  | zero => rfl
  | shift j => funext n; dsimp; rw [Nat.add_right_comm]
  | sub _ _ a b => simp only [a,b]
  | scale _ _ a => simp only [a]

private theorem Op.linear (hp : Op p) (u v : Seq) (a b : ℤ) (n : ℕ) :
    p (fun i => a*u i + b*v i) n = a*p u n + b*p v n := by
  induction hp generalizing n with
  | zero => simp
  | shift j => rfl
  | sub _ _ h g => dsimp; rw [h,g]; ring
  | scale _ _ h => dsimp; rw [h]; ring

private theorem Op.vanish (hp : Op p) : p 0 = 0 := by
  induction hp with
  | zero | shift => rfl
  | sub _ _ h g => funext n; simp [h,g]
  | scale _ _ h => funext n; simp [h]

private theorem Op.commute (hp : Op p) (hq : Op q) (u : Seq) :
    p (q u) = q (p u) := by
  induction hq with
  | zero => exact hp.vanish
  | shift j => exact hp.move _ _
  | @sub f g _ _ a b =>
    funext n
    simpa [a,b,sub_eq_add_neg] using hp.linear (f u) (g u) 1 (-1) n
  | @scale k f _ h =>
    funext n
    simpa [h] using hp.linear (f u) (f u) k 0 n

private theorem coords (hp : Op p) :
    ∃ a b : ℤ, ∀ n, p d n = a*d n + b*d (n+1) := by
  induction hp with
  | zero => exact ⟨0,0,by simp⟩
  | shift j =>
    induction j with
    | zero => exact ⟨1,0,by simp⟩
    | succ j ih =>
      obtain ⟨a,b,h⟩ := ih
      refine ⟨-b,a,fun n => ?_⟩
      dsimp only at h
      change d (n+(j+1)) = _
      rw [show n+(j+1) = n+1+j by omega,h,rot]
      ring
  | sub _ _ a b =>
    obtain ⟨s,t,h⟩ := a
    obtain ⟨x,y,g⟩ := b
    exact ⟨s-x,t-y,fun n => by dsimp; rw [h,g]; ring⟩
  | scale k _ a =>
    obtain ⟨s,t,h⟩ := a
    exact ⟨k*s,k*t,fun n => by dsimp; rw [h]; ring⟩

private theorem no_zero_divisor (hp : Op p) (hq : Op q) (h : p (q d) = 0)
    (ne : q d ≠ 0) : p d = 0 := by
  obtain ⟨a,b,e⟩ := coords hq
  have pos : 0 < a*a + b*b := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => ne (by funext n; simp [e,ha,hb])
      nlinarith [sq_pos_of_ne_zero hb]
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
  have z (n : ℕ) : a*p d n + b*p d (n+1) = 0 := by
    have r := hp.linear d (fun i => d (i+1)) a b n
    rw [← funext e,h,hp.move] at r
    exact r.symm
  have neg (n : ℕ) : p d (n+2) = -p d n := by
    have r := hp.linear d d (-1) 0 n
    rw [show (fun i => -1*d i + 0*d i) = fun i => d (i+2) by funext i; simp [rot],
        hp.move] at r
    simpa using r
  funext n
  have s := z (n+1)
  rw [neg] at s
  apply (mul_eq_zero.mp (show (a*a+b*b)*p d n = 0 from ?_)).resolve_left pos.ne'
  linear_combination a * z n - b * s

private theorem affine (hp : Op p) (u : Seq) (s t n : ℕ) :
    p (row u s) n = p (row u t) n + ((s:ℤ)-t)*p d n := by
  have h := hp.linear (row u t) d 1 ((s:ℤ)-t) n
  rw [show (fun i => 1*row u t i + ((s:ℤ)-t)*d i) = row u s by
    funext i; unfold row; ring, one_mul] at h
  exact h

/-- Conjugating by alternating signs sends E to -E. -/
private def flip (v : Seq) : Seq := fun n => (-1:ℤ)^n * v n

private theorem conjugate (hp : Op p) : Op (fun v => flip (p (flip v))) := by
  induction hp with
  | zero =>
    convert Op.zero using 1
    funext u n
    simp [flip]
  | shift k =>
    convert Op.scale ((-1:ℤ)^k) (.shift k) using 1
    funext v n
    have e : (-1:ℤ)^n * (-1:ℤ)^n = 1 := by rw [← mul_pow]; simp
    simp only [flip,pow_add,← mul_assoc,e,one_mul]
  | sub _ _ a b =>
    convert Op.sub a b using 1
    funext u n
    simp [flip,mul_sub]
  | scale k _ a =>
    convert Op.scale k a using 1
    funext v n
    unfold flip
    ring

private theorem sign (n : ℕ) : (-1:ℤ)^n = if n%2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,ih]; split_ifs <;> omega

private def second (v : Seq) : Seq := fun n => v (n+5) - 2*v (n+3) + v (n+1)

private theorem extract (u : Seq) (t : ℕ) :
    second (fun i => 1*row u t i + 1*flip (row u t) i) = fun i => -4*d i + 0*d i := by
  have a (i) : 1*row u t i + 1*flip (row u t) i =
      if i%2 = 0 then 4*((i/4 : ℕ):ℤ)+4 else 0 := by
    unfold flip row d
    rw [sign]
    split_ifs <;> omega
  funext n
  unfold second
  simp only [a,d]
  split_ifs <;> omega

private theorem forced (hp : Op p) {t : ℕ} (h : p (row u t) = 0) : p d = 0 := by
  let q := fun v => flip (p (flip v))
  have hq : Op q := conjugate hp
  have z : q (flip (row u t)) = 0 := by
    have twice : flip (flip (row u t)) = row u t := by
      funext n
      simp only [flip,← mul_assoc,← mul_pow]
      simp
    unfold q
    rw [twice,h]
    funext n
    simp [flip]
  have s : Op second := by
    unfold second
    simpa using Op.sub (.sub (.shift 5) (.scale 2 (.shift 3))) (.scale (-1) (.shift 1))
  let v := fun i => 1*row u t i + 1*flip (row u t) i
  have a : p (q v) = 0 := by
    have b : q v = q (row u t) := by
      funext n
      unfold v
      rw [hq.linear,z]; simp
    rw [b,hp.commute hq,h,hq.vanish]
  have k : p (q d) = 0 := by
    have b : p (q (second v)) = 0 := by
      rw [hq.commute s,hp.commute s,a,s.vanish]
    have g : q (second v) = fun i => -4*q d i + 0*q d i := by
      rw [show second v = _ from extract u t]
      exact funext (hq.linear d d (-4) 0)
    rw [g] at b
    funext n
    have e := congrFun b n
    rw [hp.linear,Pi.zero_apply] at e
    simp only [Pi.zero_apply]
    omega
  by_cases ne : q d ≠ 0
  · exact no_zero_divisor hp hq k ne
  have fd : flip d = fun i => -1*d i + 0*d i := by
    funext n
    unfold flip d
    rw [sign]
    split_ifs <;> omega
  funext n
  have a := congrFun (not_ne_iff.mp ne) n
  change (-1:ℤ)^n * p (flip d) n = 0 at a
  rw [fd,hp.linear,sign] at a
  simp only [Pi.zero_apply]
  split_ifs at a <;> omega

/-- All offsets give the same annihilators, for any input sequence. -/
theorem same (u : Seq) (s t : ℕ) : Same (row u s) (row u t) := by
  intro p hp
  constructor
  · intro x
    funext i
    rw [affine hp u t s,x,forced hp x]; simp
  · intro x
    funext i
    rw [affine hp u s t,x,forced hp x]; simp

private theorem sum_op (c : Fin r → ℤ) (s : Finset (Fin r)) :
    Op (fun u n => ∑ i ∈ s, c i * u (n+i.val)) := by
  induction s using Finset.induction_on with
  | empty => simpa using Op.zero
  | @insert i s h ih =>
    simpa only [Finset.sum_insert h,neg_one_mul,sub_neg_eq_add] using
      Op.sub (Op.scale (c i) (.shift i.val)) (.scale (-1) ih)

theorem Same.equation (h : Same u v) (c : Fin r → ℤ) :
    Equation c u ↔ Equation c v := by
  simpa only [funext_iff,Pi.zero_apply,sub_eq_zero,Equation] using
    h _ (.sub (.shift r) (sum_op c Finset.univ))

private theorem coefficients (h : Span u (· < r) v) :
    ∃ c : Fin r → ℤ, ∀ n, v n = ∑ i, c i * u (n+i.val) := by
  induction h with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | @shift k h =>
    exact ⟨fun i => if i = ⟨k,h⟩ then 1 else 0,fun n => by simp [ite_mul]⟩
  | sub _ _ a b =>
    obtain ⟨c,h⟩ := a
    obtain ⟨d,g⟩ := b
    exact ⟨fun i => c i - d i,fun n => by simp only [sub_mul,Finset.sum_sub_distrib,h,g]⟩
  | scale k _ a =>
    obtain ⟨c,h⟩ := a
    exact ⟨fun i => k*c i,fun n => by simp only [h,Finset.mul_sum,mul_assoc]⟩

private theorem combine (c : Fin r → ℤ) (s : Finset (Fin r)) :
    Span u (· < r) (fun n => ∑ i ∈ s, c i * u (n+i.val)) := by
  induction s using Finset.induction_on with
  | empty => simpa using Span.nil
  | @insert i s h ih =>
    simpa only [Finset.sum_insert h,neg_one_mul,sub_neg_eq_add] using
      Span.sub (Span.scale (c i) (Span.shift (u := u) (I := (· < r)) (k := i.val) i.isLt)) (.scale (-1) ih)

private theorem push_minimal (h : Same u v) (m : Minimal r u) : Minimal r v := by
  intro j hj a ha s
  obtain ⟨c,e⟩ := coefficients s
  have g := h _ (.sub (.scale a (.shift j)) (sum_op c Finset.univ))
  simp only [funext_iff,Pi.zero_apply,sub_eq_zero] at g
  apply m j hj a ha
  rw [funext (g.mpr e)]
  exact combine _ _

theorem Same.minimal (h : Same u v) (r : ℕ) : Minimal r u ↔ Minimal r v :=
  ⟨push_minimal h,push_minimal (fun p a => (h p a).symm)⟩

private def diff (v : Seq) (n : ℕ) := v (n+8) - (2*v (n+4) - v n)

private theorem step (u : Seq) (t n k : ℕ) :
    diff (row u t) (n+4*k) =
      if n%2 = 0 then 0 else
        8*(u (n/4+2+k) - (2*u (n/4+1+k) - u (n/4+k))) := by
  unfold diff row d
  rw [show (n+4*k+8)%2 = n%2 by omega,show (n+4*k+4)%2 = n%2 by omega,
      show (n+4*k)%2 = n%2 by omega,show (n+4*k+8)%4 = n%4 by omega,
      show (n+4*k+4)%4 = n%4 by omega,show (n+4*k)%4 = n%4 by omega,
      show (n+4*k+8)/4 = n/4+2+k by omega,show (n+4*k+4)/4 = n/4+1+k by omega,
      show (n+4*k)/4 = n/4+k by omega]
  by_cases a : n%2 = 0 <;> simp only [a,ite_true,ite_false] <;> push_cast <;> ring

private theorem inherits (eq : Equation c u) (t n : ℕ) :
    diff (row u t) (n+4*r) = ∑ i, c i * diff (row u t) (n+4*i.val) := by
  simp only [step]
  split
  · simp
  · rw [eq (n/4+2),eq (n/4+1),eq (n/4)]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- An explicit bound on the order, independent of the coefficients. -/
theorem recurrence (eq : Equation c u) (t : ℕ) :
    ∃ a : Fin (4*r+8) → ℤ, Equation a (row u t) := by
  apply coefficients (r := 4*r+8)
  let v := row u t
  have h (s : Finset (Fin r)) : Span v (· < 4*r+8)
      (fun n => ∑ i ∈ s, c i * diff v (n+4*i.val)) := by
    induction s using Finset.induction_on with
    | empty => simpa using Span.nil
    | @insert i s hi ih =>
      have l : Span v (· < 4*r+8) (fun n => diff v (n+4*i.val)) := by
        simp only [diff,Nat.add_assoc]
        exact .sub (.shift (by omega)) (.sub (.scale 2 (.shift (by omega))) (.shift (by omega)))
      simpa only [Finset.sum_insert hi,neg_one_mul,sub_neg_eq_add] using
        Span.sub (Span.scale (c i) l) (.scale (-1) ih)
  have last : Span v (· < 4*r+8) (fun n => 2*v (n+(4*r+4)) - v (n+4*r)) :=
    .sub (.scale 2 (.shift (by omega))) (.shift (by omega))
  convert Span.sub (h Finset.univ) (.scale (-1) last) using 1
  funext n
  change v (n+(4*r+8)) = _
  rw [← show diff v (n+4*r) = _ from inherits eq t n]
  unfold diff
  rw [Nat.add_assoc,Nat.add_assoc]
  ring

def posEven (x : ℕ) := 0 < x ∧ x%2 = 0

private theorem image (u : Seq) (t : ℕ) (h : t ≤ 3) (x : ℕ) :
    (∃ i, (x:ℤ) = row u t i) ↔ posEven x ∨
      ∃ y : ℕ, (∃ i, (y:ℤ) = u i) ∧ (x = y*8+(4+t) ∨ x = y*8+(4-t)) := by
  constructor
  · rintro ⟨i,e⟩
    unfold row d at e
    by_cases k : i%2 = 0
    · left
      unfold posEven
      rw [ite_eq_left k,ite_eq_right (show i%4 ≠ 1 by omega),ite_eq_right (show i%4 ≠ 3 by omega)] at e
      omega
    · right
      rw [ite_eq_right k] at e
      refine ⟨(u (i/4)).toNat,⟨i/4,?_⟩,?_⟩ <;> split_ifs at e <;> omega
  · rintro (a|⟨y,⟨i,b⟩,g⟩)
    · unfold posEven at a
      refine ⟨4*(x/2-1),?_⟩
      simp [row,d]
      omega
    · rcases g with g|g
      · refine ⟨4*i+1,?_⟩
        unfold row d
        rw [show (4*i+1)/4 = i by omega,ite_eq_right (show (4*i+1)%2 ≠ 0 by omega),
          ite_eq_left (show (4*i+1)%4 = 1 by omega)]
        omega
      · refine ⟨4*i+3,?_⟩
        unfold row d
        rw [show (4*i+3)/4 = i by omega,ite_eq_right (show (4*i+3)%2 ≠ 0 by omega),
          ite_eq_right (show (4*i+3)%4 ≠ 1 by omega),ite_eq_left (show (4*i+3)%4 = 3 by omega)]
        omega

private theorem periodic : Masked.Periodic posEven :=
  ⟨1,2,by decide,fun x a y b e => by unfold posEven; omega⟩

theorem hidden (u : Seq) {t : ℕ} (a : t = 0 ∨ t = 2) :
    Clipping.observed (row u t) = single posEven := by
  funext j x
  apply propext
  rw [Clipping.observed,single,single,image _ t (by omega)]
  unfold posEven
  constructor
  · rintro (h|⟨y,_,e⟩) <;> omega
  · exact Or.inl

theorem revealed (u : Seq) {t : ℕ} (a : t = 1 ∨ t = 3) :
    Masked.Equivalent (Clipping.observed (row u t)) (Clipping.observed u) := by
  constructor
  · apply single_tr
    apply close
    let S := Clipping.observed u
    have q : Masked.Top S (fun x => ∃ y : ℕ, (∃ i, (y:ℤ) = u i) ∧
        (x = y*8+(4+t) ∨ x = y*8+(4-t))) := by
      apply Form.ex
      apply ((arg S top).member 3 (Or.inl rfl)).and
      exact (((((arg S top).scale 8).add (num S _ (4+t))).eqVar atTop.up).not.and
        ((((arg S top).scale 8).add (num S _ (4-t))).eqVar atTop.up).not).not.change
          (by intros; tauto)
    apply ((Masked.periodic_form periodic S).not.and q.not).not.change
    intro _ x
    rw [image _ t (by omega)]
    dsimp only
    rw [← not_or,not_not]
  · apply single_tr
    apply close
    let R := Clipping.observed (row u t)
    apply ((((arg R atTop).scale 8).add (num R _ (4+t))).member 3 (Or.inl rfl)).change
    intro _ x
    change (∃ i, (_:ℤ) = row u t i) ↔ _
    rw [image _ t (by omega)]
    unfold posEven
    constructor
    · rintro (e|⟨y,h,g⟩)
      · omega
      · rwa [show Tarski.lookup x 0 = y by omega]
    · exact fun h => Or.inr ⟨_,h,.inl rfl⟩

/-- Every recurrence range occurs up to primitive recursive formula
translations next to a decidable one. They satisfy exactly the same
homogeneous linear relations and differ pointwise by at most one. -/
theorem obstruction (eq : Equation c u) :
    let v := row u 0
    let w := row u 1
    (∃ a : Fin (4*r+8) → ℤ, Equation a v ∧ Equation a w) ∧
      Same v w ∧ (∀ n, |v n - w n| ≤ 1) ∧
      ((∀ i, 0 ≤ u i) → ∀ i, 0 < v i ∧ 0 < w i) ∧
      Clipping.observed v = single posEven ∧
      (∀ O : Set (ℕ →. ℕ), Jump.Compiles O (holds (Clipping.observed v)) ∧
        Nat.RecursiveIn O (truth (Clipping.observed v))) ∧
      Masked.Equivalent (Clipping.observed w) (Clipping.observed u) := by
  have h := same u 0 1
  obtain ⟨b,e⟩ := recurrence eq 0
  refine ⟨⟨b,e,(h.equation b).mp e⟩,h,?_,?_,hidden u (.inl rfl),?_,revealed u (.inl rfl)⟩
  · intro n
    rw [abs_le]
    unfold row d
    split_ifs <;> omega
  · intro k i
    have z := k (i/4)
    unfold row d
    split_ifs <;> omega
  · intro O
    rw [hidden u (.inl rfl)]
    have cp := (single_tr (close (Masked.periodic_form periodic _))).compiler
      (Unary.compiler 2 (by decide) O)
    exact ⟨cp,OneJump.compiler_truth _ cp⟩

/-- A positive pair, with the full contrast from decidability to true
arithmetic. The two ranges also differ on fixed-query computability. -/
theorem extremes :
    ∃ v w : Seq, (∃ a : Fin 20 → ℤ, Equation a v ∧ Equation a w) ∧
      Same v w ∧ (∀ n, |v n - w n| ≤ 1) ∧ (∀ i, 0 < v i ∧ 0 < w i) ∧
      (∀ O : Set (ℕ →. ℕ), Jump.Compiles O (holds (Clipping.observed v)) ∧
        Nat.RecursiveIn O (truth (Clipping.observed v))) ∧
      Degrees.Complete (Clipping.observed w) := by
  let s : Seq := fun i => (i:ℤ)*i
  let coef : Fin 3 → ℤ := fun i => if i.val = 0 then 1 else if i.val = 1 then -3 else 3
  have eq : Equation coef s := by
    intro n
    simp [Fin.sum_univ_succ,coef,s]
    ring
  obtain ⟨b,h,k,p,_,e,m⟩ := obstruction eq
  let w := row s 1
  refine ⟨row s 0,w,b,h,k,p (fun i => mul_self_nonneg _),e,?_⟩
  have same : Clipping.observed s = Arithmetic.arithmetic := by
    funext j x
    apply propext
    apply exists_congr
    intro i
    change ((x:ℤ) = (i:ℤ)*i) ↔ x = i*i
    exact_mod_cast (Iff.rfl : x = i*i ↔ x = i*i)
  rw [same] at m
  have g : Exposes (Clipping.observed w) := by
    constructor
    · intro X E u v f a
      exact liftForm m.2 (Arithmetic.exposed.graph f a)
    · obtain ⟨i,hi⟩ := Arithmetic.exposed.ternary
      obtain ⟨f,_,hf⟩ := m.2
      exact ⟨f i,fun x => (hf _ _).trans (hi x)⟩
  exact Degrees.complete g m.1

end Extensions.Obstruction
