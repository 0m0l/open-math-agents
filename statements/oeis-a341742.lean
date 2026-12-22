import Mathlib

/-!
# A341742: The inverse tree of the map in A340801

Source: https://oeis.org/A341742
The entry states that if Conjectures 1 and 2 in A340801 hold, the tree read by depth
contains every positive integer exactly once.

Formalization notes:
* The map halves an even integer, sends an odd prime p to p² - 2, and subtracts one
  from other odd integers. Both conjectures are assumptions of the implication.
* The root occupies level 0. Each list of children gives the left child, when
  defined, followed by the right child. For an odd node, the square root test
  requires an exact square with prime root.
* A positive integer appears once precisely when it occurs at a unique level
  and the list at that level has no duplicate entries.

Credit: @harryxo
-/

namespace OMA.S_oeis_a341742

/-- The map whose iterates are studied in A340801. -/
def parent (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else if n.Prime then n ^ 2 - 2 else n - 1

/-- The children of a node, in left-to-right order. -/
def children (n : ℕ) : List ℕ :=
  (if n % 2 = 0 then
     if (n + 1).Prime then [] else [n + 1]
   else
     let p := (n + 2).sqrt
     if p.Prime ∧ p ^ 2 = n + 2 then [p] else []) ++ [2 * n]

/-- The nodes at a given depth, ordered from left to right. -/
def level : ℕ → List ℕ
  | 0 => [1]
  | d + 1 => (level d).flatMap children

theorem main :
    (∀ n : ℕ, 1 < n → ∀ i j : ℕ, i ≠ j → (parent^[i]) n ≠ (parent^[j]) n) →
    (∀ n : ℕ, 0 < n → ∃ d : ℕ, (parent^[d]) n = 1) →
    (∀ d : ℕ, (level d).Nodup) ∧
      (∀ n : ℕ, 0 < n → ∃! d : ℕ, n ∈ level d) := by
  sorry

end OMA.S_oeis_a341742
