import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A006848 · version 2 · finite data [0, 20]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A006/A006848.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A006848
namespace Received
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 18
  | 4 => 75
  | 5 => 414
  | 6 => 2643
  | 7 => 20550
  | 8 => 180057
  | 9 => 1803330
  | 10 => 19925541
  | 11 => 242749602
  | 12 => 3218286195
  | 13 => 46082917278
  | 14 => 710817377715
  | 15 => 11689297807734
  | 16 => 205359276208113
  | 17 => 3812653265319810
  | 18 => 75092750890627077
  | 19 => 1553136587207991090
  | 20 => 33876594618751675
  | _ => 0
def claim : Prop := ∀ n : ℕ, n = 20 → a n = 33876594618751675
theorem allEntries : (List.range 21).map (fun i => a (i + 0)) = [1, 2, 5, 18, 75, 414, 2643, 20550, 180057, 1803330, 19925541, 242749602, 3218286195, 46082917278, 710817377715, 11689297807734, 205359276208113, 3812653265319810, 75092750890627077, 1553136587207991090, 33876594618751675] := by
  decide
#print axioms allEntries
theorem endpoint : a 20 = 33876594618751675 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, n = 20 → a n = 33876594618751675 := by

  intro n hn
  subst n
  rfl
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 18
  | 4 => 75
  | 5 => 414
  | 6 => 2643
  | 7 => 20550
  | 8 => 180057
  | 9 => 1803330
  | 10 => 19925541
  | 11 => 242749602
  | 12 => 3218286195
  | 13 => 46082917278
  | 14 => 710817377715
  | 15 => 11689297807734
  | 16 => 205359276208113
  | 17 => 3812653265319810
  | 18 => 75092750890627077
  | 19 => 1553136587207991090
  | 20 => 33876594618751675611
  | _ => 0
def claim : Prop := ∀ n : ℕ, n = 20 → a n = 33876594618751675
theorem allEntries : (List.range 21).map (fun i => a (i + 0)) = [1, 2, 5, 18, 75, 414, 2643, 20550, 180057, 1803330, 19925541, 242749602, 3218286195, 46082917278, 710817377715, 11689297807734, 205359276208113, 3812653265319810, 75092750890627077, 1553136587207991090, 33876594618751675611] := by
  decide
#print axioms allEntries
theorem endpoint : a 20 = 33876594618751675611 := by
  rfl
#print axioms endpoint
theorem refuted : ¬ claim := by
  intro h
  have bad := h 20 rfl
  exact (by decide : ¬ (a 20 = 33876594618751675)) bad
#print axioms refuted
theorem newValue : a 20 = 33876594618751675611 := by
  decide
#print axioms newValue
end Repaired
theorem changed : Received.a 20 ≠ Repaired.a 20 := by
  decide
#print axioms changed
theorem forwardFails : ¬ (Received.claim → Repaired.claim) := by
  exact fun h => Repaired.refuted (h Received.checked)
#print axioms forwardFails
theorem converse : Repaired.claim → Received.claim := by
  exact fun _ => Received.checked
#print axioms converse

def lookupV2 (n : ℕ) : Option ℤ :=
  if 0 ≤ n ∧ n ≤ 20 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 21).map (fun i => lookupV2 (i + 0)) =
    ([1, 2, 5, 18, 75, 414, 2643, 20550, 180057, 1803330, 19925541, 242749602, 3218286195, 46082917278, 710817377715, 11689297807734, 205359276208113, 3812653265319810, 75092750890627077, 1553136587207991090, 33876594618751675611] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 0 ∨ 20 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2

theorem successorV2 : lookupV2 20 = some (33876594618751675611 : ℤ) := by decide
#print axioms successorV2

theorem incompatible (f : ℕ → ℤ) (h : f 20 = 33876594618751675) : f 20 ≠ 33876594618751675611 := by
  rw [h]
  decide
#print axioms incompatible
end A006848
