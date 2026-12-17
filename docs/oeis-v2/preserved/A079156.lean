import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A079156 · version 2 · finite data [2, 22]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A079/A079156.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A079156
namespace Received
def a (n : ℕ) : ℕ := [10, 67, 396, 2201, 11870, 62571, 324896, 1665349, 8457890, 42605267,
  213305636, 1061939193, 5263752278, 25984214383, 127848694424, 627084275649,
  3067923454498, 14972532258455, 72921672167108, 354450760834465,
  17199946077].getD (n - 2) 0
def claim : Prop := ∀ n : ℕ, a n = a n
theorem allEntries : (List.range 21).map (fun i => a (i + 2)) = [10, 67, 396, 2201, 11870, 62571, 324896, 1665349, 8457890, 42605267, 213305636, 1061939193, 5263752278, 25984214383, 127848694424, 627084275649, 3067923454498, 14972532258455, 72921672167108, 354450760834465, 17199946077] := by
  decide
#print axioms allEntries
theorem endpoint : a 22 = 17199946077 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, a n = a n := by

  intro n
  rfl
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℕ := [10, 67, 396, 2201, 11870, 62571, 324896, 1665349, 8457890, 42605267,
  213305636, 1061939193, 5263752278, 25984214383, 127848694424, 627084275649,
  3067923454498, 14972532258455, 72921672167108, 354450760834465,
  1719994607788950].getD (n - 2) 0
def claim : Prop := ∀ n : ℕ, a n = a n
theorem allEntries : (List.range 21).map (fun i => a (i + 2)) = [10, 67, 396, 2201, 11870, 62571, 324896, 1665349, 8457890, 42605267, 213305636, 1061939193, 5263752278, 25984214383, 127848694424, 627084275649, 3067923454498, 14972532258455, 72921672167108, 354450760834465, 1719994607788950] := by
  decide
#print axioms allEntries
theorem endpoint : a 22 = 1719994607788950 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, a n = a n := by

  intro n
  rfl
#print axioms checked
end Repaired
theorem changed : Received.a 22 ≠ Repaired.a 22 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 2 ≤ n ∧ n ≤ 22 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 21).map (fun i => lookupV2 (i + 2)) =
    ([10, 67, 396, 2201, 11870, 62571, 324896, 1665349, 8457890, 42605267, 213305636, 1061939193, 5263752278, 25984214383, 127848694424, 627084275649, 3067923454498, 14972532258455, 72921672167108, 354450760834465, 1719994607788950] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 2 ∨ 22 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A079156
