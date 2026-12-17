import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A331940 · version 2 · finite data [1, 26]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A331/A331940.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A331940
namespace Received
def a (n : ℕ) : ℕ :=
  [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621, 247757,
    49840601, 80144501, 87759167, 94014647, 138337217, 160834691,
    246576371, 390033857, 398878547, 482535941, 606622397, 640552931,
    757566701, 854032997, 16164204].getD (n - 1) 0
def claim : Prop := ∀ n : ℕ,
      a (n + 1) =
        [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621,
          247757, 49840601, 80144501, 87759167, 94014647, 138337217,
          160834691, 246576371, 390033857, 398878547, 482535941,
          606622397, 640552931, 757566701, 854032997, 16164204].getD n 0
theorem allEntries : (List.range 26).map (fun i => a (i + 1)) = [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621, 247757, 49840601, 80144501, 87759167, 94014647, 138337217, 160834691, 246576371, 390033857, 398878547, 482535941, 606622397, 640552931, 757566701, 854032997, 16164204] := by
  decide
#print axioms allEntries
theorem endpoint : a 26 = 16164204 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ,
      a (n + 1) =
        [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621,
          247757, 49840601, 80144501, 87759167, 94014647, 138337217,
          160834691, 246576371, 390033857, 398878547, 482535941,
          606622397, 640552931, 757566701, 854032997, 16164204].getD n 0 := by

  aesop
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℕ :=
  [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621, 247757,
    49840601, 80144501, 87759167, 94014647, 138337217, 160834691,
    246576371, 390033857, 398878547, 482535941, 606622397, 640552931,
    757566701, 854032997, 1616420411].getD (n - 1) 0
def claim : Prop := ∀ n : ℕ,
      a (n + 1) =
        [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621,
          247757, 49840601, 80144501, 87759167, 94014647, 138337217,
          160834691, 246576371, 390033857, 398878547, 482535941,
          606622397, 640552931, 757566701, 854032997, 16164204].getD n 0
theorem allEntries : (List.range 26).map (fun i => a (i + 1)) = [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621, 247757, 49840601, 80144501, 87759167, 94014647, 138337217, 160834691, 246576371, 390033857, 398878547, 482535941, 606622397, 640552931, 757566701, 854032997, 1616420411] := by
  decide
#print axioms allEntries
theorem endpoint : a 26 = 1616420411 := by
  rfl
#print axioms endpoint
theorem refuted : ¬ claim := by
  intro h
  have bad := h 25
  exact (by decide : ¬ (a (25 + 1) = [1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621, 247757, 49840601, 80144501, 87759167, 94014647, 138337217, 160834691, 246576371, 390033857, 398878547, 482535941, 606622397, 640552931, 757566701, 854032997, 16164204].getD 25 0)) bad
#print axioms refuted
theorem newValue : a 26 = 1616420411 := by
  decide
#print axioms newValue
end Repaired
theorem changed : Received.a 26 ≠ Repaired.a 26 := by
  decide
#print axioms changed
theorem forwardFails : ¬ (Received.claim → Repaired.claim) := by
  exact fun h => Repaired.refuted (h Received.checked)
#print axioms forwardFails
theorem converse : Repaired.claim → Received.claim := by
  exact fun _ => Received.checked
#print axioms converse

def lookupV2 (n : ℕ) : Option ℤ :=
  if 1 ≤ n ∧ n ≤ 26 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 26).map (fun i => lookupV2 (i + 1)) =
    ([1, 11, 17, 41, 21377, 27941, 41537, 55661, 115721, 239621, 247757, 49840601, 80144501, 87759167, 94014647, 138337217, 160834691, 246576371, 390033857, 398878547, 482535941, 606622397, 640552931, 757566701, 854032997, 1616420411] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 1 ∨ 26 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2

theorem successorV2 : lookupV2 26 = some (1616420411 : ℤ) := by decide
#print axioms successorV2

theorem incompatible (f : ℕ → ℤ) (h : f 26 = 16164204) : f 26 ≠ 1616420411 := by
  rw [h]
  decide
#print axioms incompatible
end A331940
