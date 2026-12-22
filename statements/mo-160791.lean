import Mathlib

/-!
# A recurrence for standard Young tableaux with a fixed corner entry

Source: https://mathoverflow.net/questions/160791
Credit: @harryxo

For a partition diagram λ, a corner cell c, and an entry k, the question asks for
a recurrence for the number of standard tableaux of shape λ with entry k at c.
The recurrence removes the cell carrying the largest entry n. When k = n,
that cell is c. For k < n, sum over all corners other than c.

Formalization notes:
* A shape is a Mathlib `YoungDiagram`. Its maximal cells in the product order are
  the cells with no cell directly below or directly to their right.
* A tableau is represented by the list of cells in decreasing order of entry, from
  n down to 1. It is a permutation of the diagram cells. No earlier cell can lie
  weakly above and to the left of a later cell. In a Young diagram, this is equivalent
  to the entries increasing along each row and column.
* Entry k, with 1 ≤ k ≤ n, is therefore at index n - k in the list. Erasing a corner
  retains the cells of a Young diagram with one fewer box.
-/

namespace OMA.S_mo_160791

abbrev Cell := ℕ × ℕ

noncomputable def tableaux (cells : Finset Cell) : Finset (List Cell) :=
  cells.toList.permutations.toFinset.filter (List.Pairwise fun a b : Cell ↦ ¬ a ≤ b)

def corners (cells : Finset Cell) : Finset Cell :=
  cells.filter fun d ↦ ∀ e ∈ cells, d ≤ e → e = d

noncomputable def withEntry (cells : Finset Cell) (c : Cell) (k : ℕ) : Finset (List Cell) :=
  (tableaux cells).filter fun t ↦ t[cells.card - k]? = some c

theorem main : ∀ (shape : YoungDiagram) (c : Cell), c ∈ corners shape.cells →
    ∀ k : ℕ, 0 < k → k ≤ shape.cells.card →
    (withEntry shape.cells c k).card =
      if k = shape.cells.card then (tableaux (shape.cells.erase c)).card
      else ∑ d ∈ (corners shape.cells).erase c, (withEntry (shape.cells.erase d) c k).card := by
  sorry

end OMA.S_mo_160791
