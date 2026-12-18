import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A276817 · version 2 · finite data [0, 49]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A276/A276817.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A276817
namespace Received
def a (n : ℕ) : ℤ :=
  [-1,2,6,-3,-16,8,-48,4,30,-20,140,10,-140,420,-5,-48,36,-288,-24,384,-1280,12,-192,-96,
   1920,-3840,6,70,-56,504,42,-756,2772,-28,504,252,-5544,12012,14,-252,-252,2772,2772,
   -24024,36036,-7,-96,80,-800,-6].getD n 0
def claim : Prop := a 25 = -3840 ∧ a 37 = 12012 ∧ a 44 = 36036 ∧ a 43 = -24024
theorem allEntries : (List.range 50).map (fun i => a (i + 0)) = [-1, 2, 6, -3, -16, 8, -48, 4, 30, -20, 140, 10, -140, 420, -5, -48, 36, -288, -24, 384, -1280, 12, -192, -96, 1920, -3840, 6, 70, -56, 504, 42, -756, 2772, -28, 504, 252, -5544, 12012, 14, -252, -252, 2772, 2772, -24024, 36036, -7, -96, 80, -800, -6] := by
  decide
#print axioms allEntries
theorem endpoint : a 49 = -6 := by
  rfl
#print axioms endpoint
theorem checked : a 25 = -3840 ∧ a 37 = 12012 ∧ a 44 = 36036 ∧ a 43 = -24024 := by

  decide
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℤ :=
  [-1,2,6,-3,-16,8,-48,4,30,-20,140,10,-140,420,-5,-48,36,-288,-24,384,-1280,12,-192,-96,
   1920,-3840,6,70,-56,504,42,-756,2772,-28,504,252,-5544,12012,14,-252,-252,2772,2772,
   -24024,36036,-7,-96,80,-800,-64].getD n 0
def claim : Prop := a 25 = -3840 ∧ a 37 = 12012 ∧ a 44 = 36036 ∧ a 43 = -24024
theorem allEntries : (List.range 50).map (fun i => a (i + 0)) = [-1, 2, 6, -3, -16, 8, -48, 4, 30, -20, 140, 10, -140, 420, -5, -48, 36, -288, -24, 384, -1280, 12, -192, -96, 1920, -3840, 6, 70, -56, 504, 42, -756, 2772, -28, 504, 252, -5544, 12012, 14, -252, -252, 2772, 2772, -24024, 36036, -7, -96, 80, -800, -64] := by
  decide
#print axioms allEntries
theorem endpoint : a 49 = -64 := by
  rfl
#print axioms endpoint
theorem checked : a 25 = -3840 ∧ a 37 = 12012 ∧ a 44 = 36036 ∧ a 43 = -24024 := by

  decide
#print axioms checked
end Repaired
theorem changed : Received.a 49 ≠ Repaired.a 49 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 0 ≤ n ∧ n ≤ 49 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 50).map (fun i => lookupV2 (i + 0)) =
    ([-1, 2, 6, -3, -16, 8, -48, 4, 30, -20, 140, 10, -140, 420, -5, -48, 36, -288, -24, 384, -1280, 12, -192, -96, 1920, -3840, 6, 70, -56, 504, 42, -756, 2772, -28, 504, 252, -5544, 12012, 14, -252, -252, 2772, 2772, -24024, 36036, -7, -96, 80, -800, -64] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 0 ∨ 49 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A276817
