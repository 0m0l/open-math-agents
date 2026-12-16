import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A316984 · version 2 · finite data [0, 44]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A316/A316984.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A316984
namespace Received
def a (n : ℕ) : ℤ := ([0,1,6,16,55,488,314,367,279,562,519,799,500,694,792,876,1322,1598,5826,1814,6102,5345,2042,5105,2949,3288,5260,4971,6353,5172,8596,3193,6528,8065,8194,6538,6881,6966,7963,5993,8114,9090,8457,8948,1270] : List ℤ).getD n 0
def claim : Prop := a 5 = 488 ∧ a 18 = 5826
theorem allEntries : (List.range 45).map (fun i => a (i + 0)) = [0, 1, 6, 16, 55, 488, 314, 367, 279, 562, 519, 799, 500, 694, 792, 876, 1322, 1598, 5826, 1814, 6102, 5345, 2042, 5105, 2949, 3288, 5260, 4971, 6353, 5172, 8596, 3193, 6528, 8065, 8194, 6538, 6881, 6966, 7963, 5993, 8114, 9090, 8457, 8948, 1270] := by
  decide
#print axioms allEntries
theorem endpoint : a 44 = 1270 := by
  rfl
#print axioms endpoint
theorem checked : a 5 = 488 ∧ a 18 = 5826 := by

  decide
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℤ := ([0,1,6,16,55,488,314,367,279,562,519,799,500,694,792,876,1322,1598,5826,1814,6102,5345,2042,5105,2949,3288,5260,4971,6353,5172,8596,3193,6528,8065,8194,6538,6881,6966,7963,5993,8114,9090,8457,8948,12703] : List ℤ).getD n 0
def claim : Prop := a 5 = 488 ∧ a 18 = 5826
theorem allEntries : (List.range 45).map (fun i => a (i + 0)) = [0, 1, 6, 16, 55, 488, 314, 367, 279, 562, 519, 799, 500, 694, 792, 876, 1322, 1598, 5826, 1814, 6102, 5345, 2042, 5105, 2949, 3288, 5260, 4971, 6353, 5172, 8596, 3193, 6528, 8065, 8194, 6538, 6881, 6966, 7963, 5993, 8114, 9090, 8457, 8948, 12703] := by
  decide
#print axioms allEntries
theorem endpoint : a 44 = 12703 := by
  rfl
#print axioms endpoint
theorem checked : a 5 = 488 ∧ a 18 = 5826 := by

  decide
#print axioms checked
end Repaired
theorem changed : Received.a 44 ≠ Repaired.a 44 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 0 ≤ n ∧ n ≤ 44 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 45).map (fun i => lookupV2 (i + 0)) =
    ([0, 1, 6, 16, 55, 488, 314, 367, 279, 562, 519, 799, 500, 694, 792, 876, 1322, 1598, 5826, 1814, 6102, 5345, 2042, 5105, 2949, 3288, 5260, 4971, 6353, 5172, 8596, 3193, 6528, 8065, 8194, 6538, 6881, 6966, 7963, 5993, 8114, 9090, 8457, 8948, 12703] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 0 ∨ 44 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A316984
