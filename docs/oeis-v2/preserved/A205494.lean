import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A205494 · version 2 · finite data [0, 20]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A205/A205494.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A205494
namespace Received
def terms : List ℕ :=
  [1, 26, 334, 2951, 20641, 123216, 656683, 3217526, 14786816, 64657546,
   271838823, 1107586989, 4399926007, 17122243560, 65514790830, 247212893755,
   922136438698, 3406871213836, 12486569116765, 45459575562313, 16457810085983]


def a (n : ℕ) : ℕ := terms.getD n 0
def claim : Prop := (List.range 21).map a = terms
theorem allEntries : (List.range 21).map (fun i => a (i + 0)) = [1, 26, 334, 2951, 20641, 123216, 656683, 3217526, 14786816, 64657546, 271838823, 1107586989, 4399926007, 17122243560, 65514790830, 247212893755, 922136438698, 3406871213836, 12486569116765, 45459575562313, 16457810085983] := by
  decide
#print axioms allEntries
theorem endpoint : a 20 = 16457810085983 := by
  rfl
#print axioms endpoint
theorem checked : (List.range 21).map a = terms := by

  rfl
#print axioms checked
end Received
namespace Repaired
def terms : List ℕ :=
  [1, 26, 334, 2951, 20641, 123216, 656683, 3217526, 14786816, 64657546,
   271838823, 1107586989, 4399926007, 17122243560, 65514790830, 247212893755,
   922136438698, 3406871213836, 12486569116765, 45459575562313, 164578100859837]


def a (n : ℕ) : ℕ := terms.getD n 0
def claim : Prop := (List.range 21).map a = terms
theorem allEntries : (List.range 21).map (fun i => a (i + 0)) = [1, 26, 334, 2951, 20641, 123216, 656683, 3217526, 14786816, 64657546, 271838823, 1107586989, 4399926007, 17122243560, 65514790830, 247212893755, 922136438698, 3406871213836, 12486569116765, 45459575562313, 164578100859837] := by
  decide
#print axioms allEntries
theorem endpoint : a 20 = 164578100859837 := by
  rfl
#print axioms endpoint
theorem checked : (List.range 21).map a = terms := by

  rfl
#print axioms checked
end Repaired
theorem changed : Received.a 20 ≠ Repaired.a 20 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 0 ≤ n ∧ n ≤ 20 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 21).map (fun i => lookupV2 (i + 0)) =
    ([1, 26, 334, 2951, 20641, 123216, 656683, 3217526, 14786816, 64657546, 271838823, 1107586989, 4399926007, 17122243560, 65514790830, 247212893755, 922136438698, 3406871213836, 12486569116765, 45459575562313, 164578100859837] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 0 ∨ 20 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A205494
