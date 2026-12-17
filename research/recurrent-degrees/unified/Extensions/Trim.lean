import Extensions.NormalForm

/-! Cancel inactive factors one at a time, keeping multiplicities.
The original split presentation may be nonminimal. -/
namespace Extensions.Trim
open NormalForm Recurrences Content FixedQuery Substitution Clipping Jump TwoRoots

variable {a j : ℕ} {u v : Seq} {l t : List ℕ}

theorem cons (a : ℕ) (l : List ℕ) (u : Seq) : run (a::l) u = diff a (run l u) :=
  (commute a _ u).symm

theorem zero (l : List ℕ) : run l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons,ih]; funext n; simp [diff]

theorem sub (l : List ℕ) (u v : Seq) : run l (u-v) = run l u - run l v := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons,cons,cons,ih]; funext n; simp [diff]; ring

theorem scale (l : List ℕ) (b : ℤ) (u : Seq) :
    run l (fun n => b*u n) = fun n => b*run l u n := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [cons,cons,ih]; funext n; simp only [diff]; ring

theorem shift (l : List ℕ) (k : ℕ) (u : Seq) :
    run l (fun n => u (n+k)) = fun n => run l u (n+k) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons,cons,ih]; funext n; simp [diff,Nat.add_right_comm n 1]

theorem sublist (h : t.Sublist l) (e : run t u = 0) : run l u = 0 := by
  induction h generalizing u with
  | slnil => exact e
  | cons a _ ih => rw [cons,ih e]; funext i; simp [diff]
  | cons_cons _ _ ih => exact ih e

/-- Each shift through j is a multiple of the zeroth shift plus a
combination of shifts of the first difference strictly below j. -/
private theorem divide (a : ℕ) (h : Span u (· < j+1) v) :
    ∃ c : ℤ, Span (diff a u) (· < j) (fun n => v n-c*u n) := by
  induction h with
  | nil => exact ⟨0,by simpa using (Span.nil (u := diff a u) (I := (· < j)))⟩
  | @shift k b =>
    refine ⟨(a:ℤ)^k,?_⟩
    induction k with
    | zero => simpa using (Span.nil (u := diff a u) (I := (· < j)))
    | succ k ih =>
      have d := Span.shift (u := diff a u) (I := (· < j)) (k := k) (by omega)
      have f := d.sub ((ih (by omega)).scale (-(a:ℤ)))
      convert f using 1
      funext n
      simp only [diff,pow_succ,← add_assoc]
      ring
  | sub _ _ ih kh =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨c,k⟩ := kh
    refine ⟨b-c,?_⟩
    convert h.sub k using 1
    funext; ring
  | scale k _ ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨k*b,?_⟩
    convert h.scale k using 1
    funext; ring

private theorem liftMinimal (r : run l (diff a u) = 0) (nz : lead l u ≠ 0)
    (m : Content.Minimal l.length (diff a u)) :
    Content.Minimal (l.length+1) u := by
  have vanish {w : Seq} {j} (h : Span (diff a u) (· < j) w) : run l w = 0 := by
    induction h with
    | nil => exact zero _
    | shift t => rw [shift,r]; rfl
    | sub v w ih gh =>
      change run l (_ - _) = 0
      rw [sub,ih,gh,sub_self]
    | scale p _ ih => rw [scale,ih]; funext n; simp
  intro i b p hp f
  cases i with
  | zero =>
    have z {w} (k : Span u (· < 0) w) : w = 0 := by
      induction k with
      | nil => rfl
      | shift h => omega
      | sub _ _ h g => funext n; simp [h,g]
      | scale _ _ h => funext n; simp [h]
    have e : u = 0 := by funext n; exact (mul_eq_zero.mp (congrFun (z f) n)).resolve_left hp
    exact nz (by rw [lead,e,zero]; rfl)
  | succ j =>
    have w : Span u (· < j+1) (fun n => p * diff a u (n+j)) := by
      convert f.sub ((Span.shift (k := j) (by omega)).scale (p*a)) using 1
      funext n; simp only [diff,add_assoc]; ring
    obtain ⟨c,d⟩ := divide a w
    have e := vanish d
    have g : run l (fun n => p*diff a u (n+j)) = 0 := by
      rw [scale,shift,r]; funext n; simp
    rw [show (fun n => p*diff a u (n+j)-c*u n) =
      (fun n => p*diff a u (n+j)) - (fun n => c*u n) by rfl,sub,g,scale] at e
    have k : c*lead l u = 0 := by
      have t := congrFun e 0
      simpa [lead] using t
    obtain rfl := (mul_eq_zero.mp k).resolve_right nz
    apply m j (by omega) p hp
    simpa using d

def trim : List ℕ → Seq → List ℕ
  | [], _ => []
  | a::l, u =>
    if lead l u = 0 then trim l u else a :: trim l (diff a u)

theorem correct (e : run l u = 0) :
    (trim l u).Sublist l ∧ run (trim l u) u = 0 ∧ Content.Minimal (trim l u).length u := by
  induction l generalizing u with
  | nil => exact ⟨.slnil,e,by intro j h; exact (Nat.not_lt_zero j h).elim⟩
  | cons a l ih =>
    rw [trim]
    split
    · rename_i h
      have f : Split l a u := (cons a l u).symm.trans e
      have z : run l u = 0 := funext fun n => by rw [isolate f,h,mul_zero]; rfl
      obtain ⟨r,k,w⟩ := ih z
      exact ⟨r.cons _,k,w⟩
    · rename_i h
      obtain ⟨r,k,w⟩ := ih (u := diff a u) e
      have z : lead (trim l (diff a u)) u ≠ 0 := by
        intro f
        have g : Split (trim l (diff a u)) a u := (cons _ _ _).symm.trans k
        have q : run (trim l (diff a u)) u = 0 := funext fun n => by
          rw [isolate g,f,mul_zero]; rfl
        exact h (by rw [lead,sublist r q]; rfl)
      exact ⟨r.cons_cons _,k,liftMinimal k z w⟩

/-- The test is executable on a finite prefix. The displayed list is
the reverse of the retained list, with the largest root first. -/
def testAux : List ℕ → Seq → Bool
  | [], _ => false
  | b::t, u => decide ((2 ≤ b ∨ (b = 1 ∧ 1 ∈ t.reverse)) ∧ 0 < lead t.reverse u)

def referenceAux : List ℕ → Seq
  | [] => 0
  | b::t => model b t.reverse

def test (l : List ℕ) (u : Seq) := testAux (trim l u).reverse u
def reference (l : List ℕ) (u : Seq) := referenceAux (trim l u).reverse

theorem finite_input (l : List ℕ) (u v : Seq) (e : ∀ i < l.length, u i = v i) :
    trim l u = trim l v ∧ test l u = test l v := by
  have sub (l : List ℕ) (u : Seq) : (trim l u).Sublist l := by
    induction l generalizing u with
    | nil => exact .slnil
    | cons a l ih =>
      rw [trim]; split
      · exact (ih _).cons _
      · exact (ih _).cons_cons _
  have f : trim l u = trim l v := by
    induction l generalizing u v with
    | nil => rfl
    | cons a l ih =>
      rw [trim,trim,finite_test _ u v (fun i h => e _ (Nat.lt_succ_of_le h))]
      split
      · exact ih _ _ (fun i h => e _ (Nat.lt_succ_of_lt h))
      · congr 1
        apply ih
        intro i h
        rw [diff,diff,e _ (Nat.succ_lt_succ h),e _ (Nat.lt_succ_of_lt h)]
  refine ⟨f,?_⟩
  rw [test,test,f]
  have z : (trim l v).reverse.length ≤ l.length := by simpa using (sub l v).length_le
  cases h : (trim l v).reverse with
  | nil => rfl
  | cons b t =>
    rw [h,List.length_cons] at z
    have g := finite_test t.reverse u v (fun i p => e _ (by rw [List.length_reverse] at p; omega))
    simp only [testAux,g]

theorem reduce (o : l.Pairwise (· ≤ ·)) (eq : run l u = 0) :
    ((Range u).Infinite ↔ test l u = true) ∧
    (test l u = true → Masked.Equivalent (observed u) (observed (reference l u))) := by
  obtain ⟨f,g,m⟩ := correct eq
  have k := o.sublist f
  rw [test,reference]
  cases e : (trim l u).reverse with
  | nil =>
    have w : trim l u = [] := by simpa using congrArg List.reverse e
    rw [w] at g
    have z : u = 0 := g
    have b : (Range u).Finite := finite_of_bound (B := 0) ⟨0,fun _ _ => by rw [z]; exact le_rfl⟩
    simp [testAux,b.not_infinite]
  | cons b t =>
    have w : trim l u = t.reverse ++ [b] := by simpa using congrArg List.reverse e
    rw [w,run_append] at g
    rw [w,List.length_append,List.length_singleton] at m
    rw [w] at k
    simp only [testAux,decide_eq_true_eq,referenceAux]
    exact ⟨infinite_iff g k m,equivalent g k m⟩

theorem classify (o : l.Pairwise (· ≤ ·)) (e : run l u = 0) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔
      (test l u = true → Nat.RecursiveIn O (truth (observed (reference l u))))) ∧
    (Compiles O (holds (observed u)) ↔
      (test l u = true → Compiles O (holds (observed (reference l u))))) := by
  obtain ⟨f,g⟩ := reduce o e
  by_cases h : test l u = true
  · obtain ⟨a,b⟩ := g h
    exact ⟨⟨fun z _ => b.decide z,fun z => a.decide (z h)⟩,
      ⟨fun z _ => b.compiler z,fun z => a.compiler (z h)⟩⟩
  · have finite : (Range u).Finite := by by_contra x; exact h (f.mp x)
    obtain ⟨a,b⟩ := finite_easy finite O
    exact ⟨⟨fun _ a => (h a).elim,fun _ => b⟩,⟨fun _ a => (h a).elim,fun _ => a⟩⟩

end Extensions.Trim
