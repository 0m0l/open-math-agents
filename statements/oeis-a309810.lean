import Mathlib

/-!
# A309810: Orders of Parker rings
Source: https://oeis.org/A309810

The conjecture says that the displayed list of Parker orders is complete. A residue
ring is Parker if it has no 3-by-3 magic square of nine distinct squares. The list
is incomplete because `ZMod 120` also has no such square. The rings are the rings
`ZMod n` searched in §8 of the article linked in the entry. The author treats finite
fields of nonprime order separately.

`MagicSquareOfSquares n` requires identical sums in all three rows, all three
columns, and both diagonals, with every entry a square and the nine entries
pairwise distinct. `listedOrders` is the list of all 70 terms shown in the entry.
The theorem refutes completeness by exhibiting an omitted Parker order.
-/

namespace OMA.S_oeis_a309810

open scoped BigOperators

def listedOrders : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
   23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 36, 38, 39, 40, 42, 43, 44, 46, 47,
   48, 49, 51, 52, 56, 57, 60, 62, 64, 66, 67, 68, 69, 72, 75, 76, 78, 80, 84, 86,
   88, 92, 93, 94, 96, 100, 102, 104, 112, 114]

def MagicSquareOfSquares (n : ℕ) : Prop :=
  ∃ (x : Fin 3 × Fin 3 → ZMod n) (s : ZMod n),
    Function.Injective x ∧ (∀ ij, IsSquare (x ij)) ∧
      (∀ i, (∑ j, x (i, j)) = s) ∧ (∀ j, (∑ i, x (i, j)) = s) ∧
      (∑ i, x (i, i)) = s ∧ (∑ i, x (i, 2 - i)) = s

theorem main : ∃ n : ℕ, 2 ≤ n ∧ n ∉ listedOrders ∧ ¬MagicSquareOfSquares n := by
  sorry

end OMA.S_oeis_a309810
