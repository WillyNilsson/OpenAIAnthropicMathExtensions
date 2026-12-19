/-
A 21-sensor array of span 79 that survives any single interior failure
Lean 4.33.1 (this repository's pinned toolchain), standard library only. Run  lean Arrays21.lean

Sensors sit at integer positions. A distance d is measured when two working
sensors are exactly d apart. The array below has 21 sensors, runs from 0 to 79,
and still measures every distance from 1 to 79 after any one sensor other than
the two end sensors is removed. In the healthy array every distance from 1 to 78
is measured by at least two different pairs.

This file certifies the witness only. That no 21-sensor array with this property
has a larger span rests on the exhaustive computer search in ../arrays and is
not proved here.

The proof is kernel evaluation of the stated finite conditions. The final command
reports the axioms used.
-/
namespace RobustArray

def witness : List Nat :=
  [0, 1, 2, 3, 12, 13, 14, 15, 32, 47, 48, 50, 52, 54, 56, 70, 71, 74, 75, 78, 79]

/-- Positions strictly increase along the list. -/
def Increasing : List Nat → Prop
  | a :: b :: rest => a < b ∧ Increasing (b :: rest)
  | _ => True

instance : (s : List Nat) → Decidable (Increasing s)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: rest =>
    have : Decidable (Increasing (b :: rest)) := instDecidableIncreasing (b :: rest)
    inferInstanceAs (Decidable (a < b ∧ Increasing (b :: rest)))

/-- With sensor `f` switched off, two other sensors of `s` are exactly `d` apart. -/
def MeasuresWithout (s : List Nat) (f d : Nat) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ f ∧ y ≠ f ∧ y = x + d

/-- Every distance from 1 to `L` survives the loss of any one sensor strictly inside the array. -/
def SurvivesOneFailure (s : List Nat) (L : Nat) : Prop :=
  ∀ f ∈ s, f ≠ 0 → f ≠ L → ∀ d ∈ List.range' 1 L, MeasuresWithout s f d

/-- Number of sensor pairs of the healthy array that are exactly `d` apart. -/
def pairsAt (s : List Nat) (d : Nat) : Nat :=
  (s.filter fun x => s.contains (x + d)).length

theorem range_spec (L d : Nat) : d ∈ List.range' 1 L ↔ 1 ≤ d ∧ d ≤ L := by
  rw [List.mem_range'_1]
  omega

theorem witness_shape :
    witness.length = 21 ∧ Increasing witness ∧
    witness.head? = some 0 ∧ witness.getLast? = some 79 := by
  decide

theorem witness_survives : SurvivesOneFailure witness 79 := by
  unfold SurvivesOneFailure MeasuresWithout
  decide +kernel

theorem witness_redundant : ∀ d ∈ List.range' 1 78, 2 ≤ pairsAt witness d := by
  decide +kernel

/-- The same facts with the distance written as an ordinary range. -/
theorem robustArray21 :
    witness.length = 21 ∧ Increasing witness ∧
    witness.head? = some 0 ∧ witness.getLast? = some 79 ∧
    (∀ f ∈ witness, f ≠ 0 → f ≠ 79 → ∀ d, 1 ≤ d → d ≤ 79 → MeasuresWithout witness f d) ∧
    (∀ d, 1 ≤ d → d ≤ 78 → 2 ≤ pairsAt witness d) := by
  refine ⟨witness_shape.1, witness_shape.2.1, witness_shape.2.2.1, witness_shape.2.2.2, ?_, ?_⟩
  · intro f hf h0 hL d h1 h2
    exact witness_survives f hf h0 hL d ((range_spec 79 d).mpr ⟨h1, h2⟩)
  · intro d h1 h2
    exact witness_redundant d ((range_spec 78 d).mpr ⟨h1, h2⟩)

#print axioms RobustArray.robustArray21
end RobustArray
