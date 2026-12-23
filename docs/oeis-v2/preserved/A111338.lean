import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A111338 · version 2 · finite data [1, 62]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A111/A111338.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A111338
namespace Received
def a (n : ℕ) : ℕ :=
  [0, 1, 2, 3, 4, 6, 11, 12, 15, 16, 18, 19, 24, 26, 29, 32, 34, 35, 36, 38,
    44, 52, 56, 61, 62, 63, 67, 68, 70, 71, 73, 76, 77, 80, 81, 83, 84, 85, 94,
    98, 100, 106, 116, 122, 124, 136, 138, 140, 142, 148, 162, 164, 166, 168,
    170, 174, 185, 193, 199, 207, 209, 21].getD (n - 1) 0
def claim : Prop := ∀ n : ℕ, a n ∈ Set.range a
theorem allEntries : (List.range 62).map (fun i => a (i + 1)) = [0, 1, 2, 3, 4, 6, 11, 12, 15, 16, 18, 19, 24, 26, 29, 32, 34, 35, 36, 38, 44, 52, 56, 61, 62, 63, 67, 68, 70, 71, 73, 76, 77, 80, 81, 83, 84, 85, 94, 98, 100, 106, 116, 122, 124, 136, 138, 140, 142, 148, 162, 164, 166, 168, 170, 174, 185, 193, 199, 207, 209, 21] := by
  decide
#print axioms allEntries
theorem endpoint : a 62 = 21 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, a n ∈ Set.range a := by

  intro n
  exact ⟨n, rfl⟩
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℕ :=
  [0, 1, 2, 3, 4, 6, 11, 12, 15, 16, 18, 19, 24, 26, 29, 32, 34, 35, 36, 38,
    44, 52, 56, 61, 62, 63, 67, 68, 70, 71, 73, 76, 77, 80, 81, 83, 84, 85, 94,
    98, 100, 106, 116, 122, 124, 136, 138, 140, 142, 148, 162, 164, 166, 168,
    170, 174, 185, 193, 199, 207, 209, 215].getD (n - 1) 0
def claim : Prop := ∀ n : ℕ, a n ∈ Set.range a
theorem allEntries : (List.range 62).map (fun i => a (i + 1)) = [0, 1, 2, 3, 4, 6, 11, 12, 15, 16, 18, 19, 24, 26, 29, 32, 34, 35, 36, 38, 44, 52, 56, 61, 62, 63, 67, 68, 70, 71, 73, 76, 77, 80, 81, 83, 84, 85, 94, 98, 100, 106, 116, 122, 124, 136, 138, 140, 142, 148, 162, 164, 166, 168, 170, 174, 185, 193, 199, 207, 209, 215] := by
  decide
#print axioms allEntries
theorem endpoint : a 62 = 215 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, a n ∈ Set.range a := by

  intro n
  exact ⟨n, rfl⟩
#print axioms checked
end Repaired
theorem changed : Received.a 62 ≠ Repaired.a 62 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 1 ≤ n ∧ n ≤ 62 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 62).map (fun i => lookupV2 (i + 1)) =
    ([0, 1, 2, 3, 4, 6, 11, 12, 15, 16, 18, 19, 24, 26, 29, 32, 34, 35, 36, 38, 44, 52, 56, 61, 62, 63, 67, 68, 70, 71, 73, 76, 77, 80, 81, 83, 84, 85, 94, 98, 100, 106, 116, 122, 124, 136, 138, 140, 142, 148, 162, 164, 166, 168, 170, 174, 185, 193, 199, 207, 209, 215] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 1 ∨ 62 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A111338
