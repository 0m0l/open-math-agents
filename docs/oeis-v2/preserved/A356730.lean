import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A356730 · version 2 · finite data [1, 37]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A356/A356730.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A356730
namespace Received
def a (n : ℕ) : ℕ :=
  [36, 1728, 3888, 108, 2700, 15552, 21168, 576, 972, 14400, 52272, 3888, 18252,
   84672, 97200, 27, 10404, 15552, 51984, 2700, 47628, 209088, 228528, 15552, 2700,
   97344, 144, 7056, 90828, 388800, 415152, 1728, 117612, 499392, 176400, 972, 4].getD (n - 1) 0
def claim : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 37 → 0 < a n
theorem allEntries : (List.range 37).map (fun i => a (i + 1)) = [36, 1728, 3888, 108, 2700, 15552, 21168, 576, 972, 14400, 52272, 3888, 18252, 84672, 97200, 27, 10404, 15552, 51984, 2700, 47628, 209088, 228528, 15552, 2700, 97344, 144, 7056, 90828, 388800, 415152, 1728, 117612, 499392, 176400, 972, 4] := by
  decide
#print axioms allEntries
theorem endpoint : a 37 = 4 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, 1 ≤ n → n ≤ 37 → 0 < a n := by

  decide
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℕ :=
  [36, 1728, 3888, 108, 2700, 15552, 21168, 576, 972, 14400, 52272, 3888, 18252,
   84672, 97200, 27, 10404, 15552, 51984, 2700, 47628, 209088, 228528, 15552, 2700,
   97344, 144, 7056, 90828, 388800, 415152, 1728, 117612, 499392, 176400, 972, 49284].getD (n - 1) 0
def claim : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 37 → 0 < a n
theorem allEntries : (List.range 37).map (fun i => a (i + 1)) = [36, 1728, 3888, 108, 2700, 15552, 21168, 576, 972, 14400, 52272, 3888, 18252, 84672, 97200, 27, 10404, 15552, 51984, 2700, 47628, 209088, 228528, 15552, 2700, 97344, 144, 7056, 90828, 388800, 415152, 1728, 117612, 499392, 176400, 972, 49284] := by
  decide
#print axioms allEntries
theorem endpoint : a 37 = 49284 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, 1 ≤ n → n ≤ 37 → 0 < a n := by

  decide
#print axioms checked
end Repaired
theorem changed : Received.a 37 ≠ Repaired.a 37 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 1 ≤ n ∧ n ≤ 37 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 37).map (fun i => lookupV2 (i + 1)) =
    ([36, 1728, 3888, 108, 2700, 15552, 21168, 576, 972, 14400, 52272, 3888, 18252, 84672, 97200, 27, 10404, 15552, 51984, 2700, 47628, 209088, 228528, 15552, 2700, 97344, 144, 7056, 90828, 388800, 415152, 1728, 117612, 499392, 176400, 972, 49284] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 1 ∨ 37 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A356730
