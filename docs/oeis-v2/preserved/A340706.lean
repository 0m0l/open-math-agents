import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A340706 · version 2 · finite data [1, 40]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A340/A340706.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A340706
namespace Received
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 5 | 2 => 17 | 3 => 3 | 4 => 13 | 5 => 24 | 6 => 35 | 7 => 10 | 8 => 28
  | 9 => 270 | 10 => 631 | 11 => 95 | 12 => 443 | 13 => 531 | 14 => 440
  | 15 => 1487 | 16 => 1934 | 17 => 503 | 18 => 8138 | 19 => 6276 | 20 => 12311
  | 21 => 16911 | 22 => 33892 | 23 => 11573 | 24 => 17000 | 25 => 3807 | 26 => 45197
  | 27 => 30753 | 28 => 31457 | 29 => 65170 | 30 => 105597 | 31 => 127209 | 32 => 206808
  | 33 => 109516 | 34 => 139456 | 35 => 377711 | 36 => 530040 | 37 => 561600
  | 38 => 690742 | 39 => 952332 | 40 => 45
  | _ => 0
def claim : Prop := ∀ n : ℕ, 0 ≤ a n
theorem allEntries : (List.range 40).map (fun i => a (i + 1)) = [5, 17, 3, 13, 24, 35, 10, 28, 270, 631, 95, 443, 531, 440, 1487, 1934, 503, 8138, 6276, 12311, 16911, 33892, 11573, 17000, 3807, 45197, 30753, 31457, 65170, 105597, 127209, 206808, 109516, 139456, 377711, 530040, 561600, 690742, 952332, 45] := by
  decide
#print axioms allEntries
theorem endpoint : a 40 = 45 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, 0 ≤ a n := by

  grind
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 5 | 2 => 17 | 3 => 3 | 4 => 13 | 5 => 24 | 6 => 35 | 7 => 10 | 8 => 28
  | 9 => 270 | 10 => 631 | 11 => 95 | 12 => 443 | 13 => 531 | 14 => 440
  | 15 => 1487 | 16 => 1934 | 17 => 503 | 18 => 8138 | 19 => 6276 | 20 => 12311
  | 21 => 16911 | 22 => 33892 | 23 => 11573 | 24 => 17000 | 25 => 3807 | 26 => 45197
  | 27 => 30753 | 28 => 31457 | 29 => 65170 | 30 => 105597 | 31 => 127209 | 32 => 206808
  | 33 => 109516 | 34 => 139456 | 35 => 377711 | 36 => 530040 | 37 => 561600
  | 38 => 690742 | 39 => 952332 | 40 => 457704
  | _ => 0
def claim : Prop := ∀ n : ℕ, 0 ≤ a n
theorem allEntries : (List.range 40).map (fun i => a (i + 1)) = [5, 17, 3, 13, 24, 35, 10, 28, 270, 631, 95, 443, 531, 440, 1487, 1934, 503, 8138, 6276, 12311, 16911, 33892, 11573, 17000, 3807, 45197, 30753, 31457, 65170, 105597, 127209, 206808, 109516, 139456, 377711, 530040, 561600, 690742, 952332, 457704] := by
  decide
#print axioms allEntries
theorem endpoint : a 40 = 457704 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, 0 ≤ a n := by

  grind
#print axioms checked
end Repaired
theorem changed : Received.a 40 ≠ Repaired.a 40 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 1 ≤ n ∧ n ≤ 40 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 40).map (fun i => lookupV2 (i + 1)) =
    ([5, 17, 3, 13, 24, 35, 10, 28, 270, 631, 95, 443, 531, 440, 1487, 1934, 503, 8138, 6276, 12311, 16911, 33892, 11573, 17000, 3807, 45197, 30753, 31457, 65170, 105597, 127209, 206808, 109516, 139456, 377711, 530040, 561600, 690742, 952332, 457704] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 1 ∨ 40 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A340706
