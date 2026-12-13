import Mathlib

/-!
# Counting the positions of the extended English peg solitaire board

Source: https://mathoverflow.net/questions/334113, question body (the question has no answer).
The asker describes the English board as a center hole together with four 3 × 3 grids, to the
right, left, up and down, each adjacent to the center through the middle cell of its near side,
and proposes the variation with four (2n + 1) × (2n + 1) grids. The body states: "Obviously there
are 4(2n+1)^2 - 4 + 1 = 16n^2 + 16n + 1 pegs in this variation." That count is stated here.

Conventions: cells are points of ℤ × ℤ with the center at (0, 0). The right grid is
[1, 2n+1] × [-n, n] (its near side x = 1 has middle cell (1, 0), adjacent to the center); the
left, upper and lower grids are its images under the symmetries of the square. The board is
the union of the center and the four grids, and the claim is that it has 16n² + 16n + 1 cells
(a full board holds one peg per cell). For n = 1 this is the 33-hole English board.

Credit: @yhay81

Not stated: the solitaire questions (whether one peg can remain, the number of winning games).
-/

namespace OMA.S_mo_334113

/-- The center cell and the four (2n+1) × (2n+1) grids. -/
noncomputable def board (n : ℕ) : Finset (ℤ × ℤ) :=
  {(0, 0)} ∪ (Finset.Icc (1 : ℤ) (2 * n + 1) ×ˢ Finset.Icc (-(n : ℤ)) n) ∪
    (Finset.Icc (-(2 * (n : ℤ) + 1)) (-1) ×ˢ Finset.Icc (-(n : ℤ)) n) ∪
    (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (1 : ℤ) (2 * n + 1)) ∪
    (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(2 * (n : ℤ) + 1)) (-1))

theorem main : ∀ n : ℕ, (board n).card = 16 * n ^ 2 + 16 * n + 1 := by
  sorry

end OMA.S_mo_334113
