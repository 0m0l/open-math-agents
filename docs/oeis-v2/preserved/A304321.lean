import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A304321 · version 2 · finite data [1, 39]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A304/A304321.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A304321
namespace Received
def rowTable : List ℕ :=
  [1, 1, 1, 1, 9, 1, 1, 49, 148, 1, 1, 225, 6877, 3493, 1,
   1, 961, 229000, 1854545, 106431, 1, 1, 3969, 6737401, 612243125, 807478656, 3950832, 1,
   1, 16129, 188580028, 172342090401, 3367384031526, 514798204147, 172325014, 1,
   1, 65025, 517011]


def a (n : ℕ) : ℕ := rowTable.getD (n - 1) 1
def claim : Prop := ∀ n : ℕ, 0 < a n
theorem allEntries : (List.range 39).map (fun i => a (i + 1)) = [1, 1, 1, 1, 9, 1, 1, 49, 148, 1, 1, 225, 6877, 3493, 1, 1, 961, 229000, 1854545, 106431, 1, 1, 3969, 6737401, 612243125, 807478656, 3950832, 1, 1, 16129, 188580028, 172342090401, 3367384031526, 514798204147, 172325014, 1, 1, 65025, 517011] := by
  decide
#print axioms allEntries
theorem endpoint : a 39 = 517011 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, 0 < a n := by

  have h : ∀ x ∈ rowTable, 0 < x := by decide
  intro n
  unfold a List.getD Option.getD
  split
  · exact h _ (List.mem_of_getElem? ‹_›)
  · decide
#print axioms checked
end Received
namespace Repaired
def rowTable : List ℕ :=
  [1, 1, 1, 1, 9, 1, 1, 49, 148, 1, 1, 225, 6877, 3493, 1,
   1, 961, 229000, 1854545, 106431, 1, 1, 3969, 6737401, 612243125, 807478656, 3950832, 1,
   1, 16129, 188580028, 172342090401, 3367384031526, 514798204147, 172325014, 1,
   1, 65025, 5170118437]


def a (n : ℕ) : ℕ := rowTable.getD (n - 1) 1
def claim : Prop := ∀ n : ℕ, 0 < a n
theorem allEntries : (List.range 39).map (fun i => a (i + 1)) = [1, 1, 1, 1, 9, 1, 1, 49, 148, 1, 1, 225, 6877, 3493, 1, 1, 961, 229000, 1854545, 106431, 1, 1, 3969, 6737401, 612243125, 807478656, 3950832, 1, 1, 16129, 188580028, 172342090401, 3367384031526, 514798204147, 172325014, 1, 1, 65025, 5170118437] := by
  decide
#print axioms allEntries
theorem endpoint : a 39 = 5170118437 := by
  rfl
#print axioms endpoint
theorem checked : ∀ n : ℕ, 0 < a n := by

  have h : ∀ x ∈ rowTable, 0 < x := by decide
  intro n
  unfold a List.getD Option.getD
  split
  · exact h _ (List.mem_of_getElem? ‹_›)
  · decide
#print axioms checked
end Repaired
theorem changed : Received.a 39 ≠ Repaired.a 39 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 1 ≤ n ∧ n ≤ 39 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 39).map (fun i => lookupV2 (i + 1)) =
    ([1, 1, 1, 1, 9, 1, 1, 49, 148, 1, 1, 225, 6877, 3493, 1, 1, 961, 229000, 1854545, 106431, 1, 1, 3969, 6737401, 612243125, 807478656, 3950832, 1, 1, 16129, 188580028, 172342090401, 3367384031526, 514798204147, 172325014, 1, 1, 65025, 5170118437] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 1 ∨ 39 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A304321
