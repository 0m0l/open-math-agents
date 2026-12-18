import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A143105 · version 2 · finite data [0, 54]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A143/A143105.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A143105
namespace Received
def a (n : ℕ) : ℕ :=
  [1, 3, 5, 9, 17, 21, 33, 41, 45, 53, 69, 77, 81, 93, 105, 113, 117, 125, 129,
   141, 149, 153, 161, 165, 177, 185, 201, 213, 221, 225, 249, 261, 269, 273,
   285, 297, 305, 309, 333, 341, 345, 357, 365, 369, 381, 405, 413, 417, 429,
   437, 441, 453, 465, 473, 48].getD n 0
def claim : Prop := ∀ n : ℕ, n < 54 → a n % 2 = 1
theorem allEntries : (List.range 55).map (fun i => a (i + 0)) = [1, 3, 5, 9, 17, 21, 33, 41, 45, 53, 69, 77, 81, 93, 105, 113, 117, 125, 129, 141, 149, 153, 161, 165, 177, 185, 201, 213, 221, 225, 249, 261, 269, 273, 285, 297, 305, 309, 333, 341, 345, 357, 365, 369, 381, 405, 413, 417, 429, 437, 441, 453, 465, 473, 48] := by
  decide
#print axioms allEntries
theorem endpoint : a 54 = 48 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, n < 54 → a n % 2 = 1 := by
  intro n hn
  interval_cases n <;> decide
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℕ :=
  [1, 3, 5, 9, 17, 21, 33, 41, 45, 53, 69, 77, 81, 93, 105, 113, 117, 125, 129,
   141, 149, 153, 161, 165, 177, 185, 201, 213, 221, 225, 249, 261, 269, 273,
   285, 297, 305, 309, 333, 341, 345, 357, 365, 369, 381, 405, 413, 417, 429,
   437, 441, 453, 465, 473, 489].getD n 0
def claim : Prop := ∀ n : ℕ, n < 54 → a n % 2 = 1
theorem allEntries : (List.range 55).map (fun i => a (i + 0)) = [1, 3, 5, 9, 17, 21, 33, 41, 45, 53, 69, 77, 81, 93, 105, 113, 117, 125, 129, 141, 149, 153, 161, 165, 177, 185, 201, 213, 221, 225, 249, 261, 269, 273, 285, 297, 305, 309, 333, 341, 345, 357, 365, 369, 381, 405, 413, 417, 429, 437, 441, 453, 465, 473, 489] := by
  decide
#print axioms allEntries
theorem endpoint : a 54 = 489 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, n < 54 → a n % 2 = 1 := by
  intro n hn
  interval_cases n <;> decide
#print axioms checked
end Repaired
theorem changed : Received.a 54 ≠ Repaired.a 54 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 0 ≤ n ∧ n ≤ 54 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 55).map (fun i => lookupV2 (i + 0)) =
    ([1, 3, 5, 9, 17, 21, 33, 41, 45, 53, 69, 77, 81, 93, 105, 113, 117, 125, 129, 141, 149, 153, 161, 165, 177, 185, 201, 213, 221, 225, 249, 261, 269, 273, 285, 297, 305, 309, 333, 341, 345, 357, 365, 369, 381, 405, 413, 417, 429, 437, 441, 453, 465, 473, 489] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 0 ∨ 54 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A143105
