import Mathlib

/-!
A216196: A diagonalized Sudoku torus

Source: https://oeis.org/A216196
Credit: @harryxo

The entry gives a 9 by 9 Sudoku grid with 27 internal and external diagonals and
conjectures that 27 is the maximum among Xoox-free grids. A disproof can exhibit
a Xoox-free Sudoku grid with more than 27 diagonals.

Formalization notes:
* Rows, columns and digits use `Fin 9`. In each row, column and box, injectivity
  on nine cells forces all nine digits to occur. The boxes are indexed by their
  band and stack, with the cells in each box numbered in row-major order.
* A Xoox consists of two distinct rows and two distinct columns whose two
  pairs of opposite corners match. This includes rectangles of any size.
* Following the source and the author's explanation at
  https://math.stackexchange.com/questions/1286014/diagonal-free-sudoku-grid,
  a diagonal is a pair of equal digits in diagonally adjacent cells. The
  coordinates are taken modulo nine to include the external adjacencies.
  Counting from each cell to both neighbors in the next row counts each
  unordered pair once.
* `IsGreatest` states both that 27 occurs and that all such counts are at most 27.
-/

namespace OMA.S_oeis_a216196

abbrev Grid := Fin 9 → Fin 9 → Fin 9

def boxEntry (g : Grid) (band stack : Fin 3) (i : Fin 9) : Fin 9 :=
  g ⟨3 * band.val + i.val / 3, by omega⟩
    ⟨3 * stack.val + i.val % 3, by omega⟩

def IsSudoku (g : Grid) : Prop :=
  (∀ r c d, g r c = g r d → c = d) ∧
  (∀ c r s, g r c = g s c → r = s) ∧
  (∀ band stack i j, boxEntry g band stack i = boxEntry g band stack j → i = j)

def XooxFree (g : Grid) : Prop :=
  ∀ r s c d, r ≠ s → c ≠ d → ¬ (g r c = g s d ∧ g r d = g s c)

def diagonalCount (g : Grid) : ℕ :=
  ∑ r : Fin 9, ∑ c : Fin 9,
    ((if g r c = g (r + 1) (c + 1) then 1 else 0) +
     (if g r c = g (r + 1) (c - 1) then 1 else 0))

theorem main :
    IsGreatest {k : ℕ | ∃ g : Grid, IsSudoku g ∧ XooxFree g ∧ diagonalCount g = k} 27 := by
  sorry

end OMA.S_oeis_a216196
