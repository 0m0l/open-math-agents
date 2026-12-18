import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A347186 · version 2 · finite data [1, 52]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A347/A347186.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A347186
namespace Received
def terms : List ℕ := [1,4,6,16,12,37,20,64,36,90,42,161,56,156,107,256,90,334,110,408,202,342,156,697,207,462,312,785,240,976,272,1024,446,756,441,1586,380,930,604,1736,462,1841,506,1806,1101,1332,600,2921,720,1820,992,245]

def a (n : ℕ) : ℕ := terms.getD (n - 1) 0
def claim : Prop := a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 6 ∧ a 4 = 16
theorem allEntries : (List.range 52).map (fun i => a (i + 1)) = [1, 4, 6, 16, 12, 37, 20, 64, 36, 90, 42, 161, 56, 156, 107, 256, 90, 334, 110, 408, 202, 342, 156, 697, 207, 462, 312, 785, 240, 976, 272, 1024, 446, 756, 441, 1586, 380, 930, 604, 1736, 462, 1841, 506, 1806, 1101, 1332, 600, 2921, 720, 1820, 992, 245] := by
  decide
#print axioms allEntries
theorem endpoint : a 52 = 245 := by
  rfl
#print axioms endpoint
theorem checked : a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 6 ∧ a 4 = 16 := by

  decide
#print axioms checked
end Received
namespace Repaired
def terms : List ℕ := [1,4,6,16,12,37,20,64,36,90,42,161,56,156,107,256,90,334,110,408,202,342,156,697,207,462,312,785,240,976,272,1024,446,756,441,1586,380,930,604,1736,462,1841,506,1806,1101,1332,600,2921,720,1820,992,2450]

def a (n : ℕ) : ℕ := terms.getD (n - 1) 0
def claim : Prop := a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 6 ∧ a 4 = 16
theorem allEntries : (List.range 52).map (fun i => a (i + 1)) = [1, 4, 6, 16, 12, 37, 20, 64, 36, 90, 42, 161, 56, 156, 107, 256, 90, 334, 110, 408, 202, 342, 156, 697, 207, 462, 312, 785, 240, 976, 272, 1024, 446, 756, 441, 1586, 380, 930, 604, 1736, 462, 1841, 506, 1806, 1101, 1332, 600, 2921, 720, 1820, 992, 2450] := by
  decide
#print axioms allEntries
theorem endpoint : a 52 = 2450 := by
  rfl
#print axioms endpoint
theorem checked : a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 6 ∧ a 4 = 16 := by

  decide
#print axioms checked
end Repaired
theorem changed : Received.a 52 ≠ Repaired.a 52 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 1 ≤ n ∧ n ≤ 52 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 52).map (fun i => lookupV2 (i + 1)) =
    ([1, 4, 6, 16, 12, 37, 20, 64, 36, 90, 42, 161, 56, 156, 107, 256, 90, 334, 110, 408, 202, 342, 156, 697, 207, 462, 312, 785, 240, 976, 272, 1024, 446, 756, 441, 1586, 380, 930, 604, 1736, 462, 1841, 506, 1806, 1101, 1332, 600, 2921, 720, 1820, 992, 2450] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 1 ∨ 52 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A347186
