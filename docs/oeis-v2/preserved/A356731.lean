import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A356731 · version 2 · finite data [1, 36]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A356/A356731.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A356731
namespace Received
def table : List ℕ := [144,1728,972,432,10800,15552,5292,576,3888,14400,13068,972,73008,84672,24300,432,41616,15552,12996,10800,190512,209088,57132,15552,10800,97344,36,1764,363312,388800,103788,1728,470448,499392,44100,388]


def a (n : ℕ) : ℕ := table.getD (n - 1) 0
def claim : Prop := (List.range 36).map (fun i => a (i + 1)) = table
theorem allEntries : (List.range 36).map (fun i => a (i + 1)) = [144, 1728, 972, 432, 10800, 15552, 5292, 576, 3888, 14400, 13068, 972, 73008, 84672, 24300, 432, 41616, 15552, 12996, 10800, 190512, 209088, 57132, 15552, 10800, 97344, 36, 1764, 363312, 388800, 103788, 1728, 470448, 499392, 44100, 388] := by
  decide
#print axioms allEntries
theorem endpoint : a 36 = 388 := by
  rfl
#print axioms endpoint
theorem checked : (List.range 36).map (fun i => a (i + 1)) = table := by

  decide
#print axioms checked
end Received
namespace Repaired
def table : List ℕ := [144,1728,972,432,10800,15552,5292,576,3888,14400,13068,972,73008,84672,24300,432,41616,15552,12996,10800,190512,209088,57132,15552,10800,97344,36,1764,363312,388800,103788,1728,470448,499392,44100,3888]


def a (n : ℕ) : ℕ := table.getD (n - 1) 0
def claim : Prop := (List.range 36).map (fun i => a (i + 1)) = table
theorem allEntries : (List.range 36).map (fun i => a (i + 1)) = [144, 1728, 972, 432, 10800, 15552, 5292, 576, 3888, 14400, 13068, 972, 73008, 84672, 24300, 432, 41616, 15552, 12996, 10800, 190512, 209088, 57132, 15552, 10800, 97344, 36, 1764, 363312, 388800, 103788, 1728, 470448, 499392, 44100, 3888] := by
  decide
#print axioms allEntries
theorem endpoint : a 36 = 3888 := by
  rfl
#print axioms endpoint
theorem checked : (List.range 36).map (fun i => a (i + 1)) = table := by

  decide
#print axioms checked
end Repaired
theorem changed : Received.a 36 ≠ Repaired.a 36 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 1 ≤ n ∧ n ≤ 36 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 36).map (fun i => lookupV2 (i + 1)) =
    ([144, 1728, 972, 432, 10800, 15552, 5292, 576, 3888, 14400, 13068, 972, 73008, 84672, 24300, 432, 41616, 15552, 12996, 10800, 190512, 209088, 57132, 15552, 10800, 97344, 36, 1764, 363312, 388800, 103788, 1728, 470448, 499392, 44100, 3888] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 1 ∨ 36 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A356731
