import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.Count

/-!
# A reduced expression for the highest-root reflection in type A

Source: https://mathoverflow.net/questions/194510
Question author: Matteo.

This answers the reduced-word and occurrence-count questions in type
A_(n+1). We number the n+2 letters from 0 to n+1 and use permutations of
the natural numbers fixing all letters outside that interval. The simple
reflection indexed by i swaps i and i+1. The highest root is e₀ − e_(n+1),
so its reflection swaps the endpoints. For positive n the simple roots
not orthogonal to the highest root have indices 0 and n.
-/

namespace OMA.S_mo_194510

def simple (i : ℕ) : Equiv.Perm ℕ := Equiv.swap i (i + 1)

def evaluate (w : List ℕ) : Equiv.Perm ℕ := (w.map simple).prod

def word : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => (n + 1) :: (word n ++ [n + 1])

theorem main : ∀ n : ℕ,
    (∀ i ∈ word n, i ≤ n) ∧
    evaluate (word n) = Equiv.swap 0 (n + 1) ∧
    (word n).length = 2 * n + 1 ∧
    (∀ w : List ℕ, (∀ i ∈ w, i ≤ n) →
      evaluate w = Equiv.swap 0 (n + 1) → (word n).length ≤ w.length) ∧
    (0 < n → (word n).count 0 = 1 ∧ (word n).count n = 2) := by
  sorry

end OMA.S_mo_194510
