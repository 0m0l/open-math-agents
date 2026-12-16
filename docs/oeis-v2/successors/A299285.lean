import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A299285 · version 2 · finite data [0, 42]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A299/A299285.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A299285
namespace Received
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 10
  | 2 => 33
  | 3 => 73
  | 4 => 128
  | 5 => 199
  | 6 => 285
  | 7 => 388
  | 8 => 506
  | 9 => 640
  | 10 => 789
  | 11 => 955
  | 12 => 1136
  | 13 => 1333
  | 14 => 1545
  | 15 => 1774
  | 16 => 2018
  | 17 => 2278
  | 18 => 2553
  | 19 => 2845
  | 20 => 3152
  | 21 => 3475
  | 22 => 3813
  | 23 => 4168
  | 24 => 4538
  | 25 => 4924
  | 26 => 5325
  | 27 => 5743
  | 28 => 6176
  | 29 => 6625
  | 30 => 7089
  | 31 => 7570
  | 32 => 8066
  | 33 => 8578
  | 34 => 9105
  | 35 => 9649
  | 36 => 10208
  | 37 => 10783
  | 38 => 11373
  | 39 => 11980
  | 40 => 12602
  | 41 => 13240
  | _ => 1
def claim : Prop := a 42 = 1
theorem allEntries : (List.range 43).map (fun i => a (i + 0)) = [1, 10, 33, 73, 128, 199, 285, 388, 506, 640, 789, 955, 1136, 1333, 1545, 1774, 2018, 2278, 2553, 2845, 3152, 3475, 3813, 4168, 4538, 4924, 5325, 5743, 6176, 6625, 7089, 7570, 8066, 8578, 9105, 9649, 10208, 10783, 11373, 11980, 12602, 13240, 1] := by
  decide
#print axioms allEntries
theorem endpoint : a 42 = 1 := by
  rfl
#print axioms endpoint
theorem checked : a 42 = 1 := by

  rfl
#print axioms checked
end Received
namespace Repaired
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 10
  | 2 => 33
  | 3 => 73
  | 4 => 128
  | 5 => 199
  | 6 => 285
  | 7 => 388
  | 8 => 506
  | 9 => 640
  | 10 => 789
  | 11 => 955
  | 12 => 1136
  | 13 => 1333
  | 14 => 1545
  | 15 => 1774
  | 16 => 2018
  | 17 => 2278
  | 18 => 2553
  | 19 => 2845
  | 20 => 3152
  | 21 => 3475
  | 22 => 3813
  | 23 => 4168
  | 24 => 4538
  | 25 => 4924
  | 26 => 5325
  | 27 => 5743
  | 28 => 6176
  | 29 => 6625
  | 30 => 7089
  | 31 => 7570
  | 32 => 8066
  | 33 => 8578
  | 34 => 9105
  | 35 => 9649
  | 36 => 10208
  | 37 => 10783
  | 38 => 11373
  | 39 => 11980
  | 40 => 12602
  | 41 => 13240
  | 42 => 13893
  | _ => 1
def claim : Prop := a 42 = 1
theorem allEntries : (List.range 43).map (fun i => a (i + 0)) = [1, 10, 33, 73, 128, 199, 285, 388, 506, 640, 789, 955, 1136, 1333, 1545, 1774, 2018, 2278, 2553, 2845, 3152, 3475, 3813, 4168, 4538, 4924, 5325, 5743, 6176, 6625, 7089, 7570, 8066, 8578, 9105, 9649, 10208, 10783, 11373, 11980, 12602, 13240, 13893] := by
  decide
#print axioms allEntries
theorem endpoint : a 42 = 13893 := by
  rfl
#print axioms endpoint
theorem refuted : ¬ claim := by
  intro h
  have bad := h
  exact (by decide : ¬ (a 42 = 1)) bad
#print axioms refuted
theorem newValue : a 42 = 13893 := by
  decide
#print axioms newValue
end Repaired
theorem changed : Received.a 42 ≠ Repaired.a 42 := by
  decide
#print axioms changed
theorem forwardFails : ¬ (Received.claim → Repaired.claim) := by
  exact fun h => Repaired.refuted (h Received.checked)
#print axioms forwardFails
theorem converse : Repaired.claim → Received.claim := by
  exact fun _ => Received.checked
#print axioms converse

def lookupV2 (n : ℕ) : Option ℤ :=
  if 0 ≤ n ∧ n ≤ 42 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 43).map (fun i => lookupV2 (i + 0)) =
    ([1, 10, 33, 73, 128, 199, 285, 388, 506, 640, 789, 955, 1136, 1333, 1545, 1774, 2018, 2278, 2553, 2845, 3152, 3475, 3813, 4168, 4538, 4924, 5325, 5743, 6176, 6625, 7089, 7570, 8066, 8578, 9105, 9649, 10208, 10783, 11373, 11980, 12602, 13240, 13893] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 0 ∨ 42 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2

theorem successorV2 : lookupV2 42 = some (13893 : ℤ) := by decide
#print axioms successorV2

theorem incompatible (f : ℕ → ℤ) (h : f 42 = 1) : f 42 ≠ 13893 := by
  rw [h]
  decide
#print axioms incompatible
end A299285
