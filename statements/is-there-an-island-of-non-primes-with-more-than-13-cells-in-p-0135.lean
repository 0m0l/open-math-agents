import Mathlib

/-!
# Islands of more than 13 non-prime cells in the Ulam spiral

Source: https://lefttosolve.com/p/is-there-an-island-of-non-primes-with-more-than-13-cells-in-p-0135
(the question, a community proposal posed by Valentin Strach), which extends the conjecture of
Ya-Ping Lu in https://oeis.org/A341541 (comments).

Write the positive integers in the Ulam square spiral (1 at the centre, 2 to its right, then
counterclockwise). An island is a finite set S of cells, connected through common sides, such
that no cell of S holds 1 or a prime and every cell outside S that shares a side with a cell of S
holds a prime. Does there exist an island with more than 13 cells?

Background from the proposer: Lu conjectured that no island of two or more cells exists;
13-cell islands (diamonds) were later found, centred at the cells holding 1017680554182029066 and
17758354335566, and the proposer proved that every island of at least two cells has at least
13 cells.

Conventions:
- Cells are the points (x, y) of ℤ × ℤ, x pointing right and y pointing up. `label c` is the
  number written in cell c: 1 at (0, 0), 2 at (1, 0), 3 at (1, 1), 4 at (0, 1), 5 at (-1, 1),
  and so on counterclockwise, given in closed form ring by ring (see `label`). Every positive
  integer is written in exactly one cell. For instance label (-2107033, 23824) = 17758354335566,
  the centre of the second 13-cell island above.
- Two cells share a side when |x - x'| + |y - y'| = 1; `grid` is the graph on ℤ × ℤ with these
  adjacencies (`SimpleGraph.fromRel`).
- Connected through common sides: the subgraph of `grid` induced on S is
  `SimpleGraph.Connected` (this includes S nonempty, which 13 < card forces anyway).
- No cell of S holds 1 or a prime: `label p ≠ 1` and `¬ (label p).Prime` (`Nat.Prime`); as
  every label is at least 1, the cells of S hold composite numbers.
- Every cell outside S sharing a side with a cell of S holds a prime: `Nat.Prime`.
- Finite set of cells: `Finset (ℤ × ℤ)`; more than 13 cells: `13 < S.card` (strict).
- The question is yes or no; main states the positive answer, that an island with more than
  13 cells exists. The source does not conjecture an answer (Lu's original conjecture, no island
  of two or more cells, is refuted by the 13-cell islands; the proposer only says that
  heuristically a larger island should exist only much further out). A disproof of main shows
  that every island has at most 13 cells.

Not stated here: the background results (the lower bound of 13 cells for islands of at least two
cells, the known 13-cell islands, the classification of shapes up to 24 cells, the searches).

Credit: @cenyejinxi
-/

namespace OMA.S_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135

/-- The number written in cell `p = (x, y)` of the Ulam spiral. With `r = max |x| |y|`, the
ring `r ≥ 1` holds `(2r-1)^2 + 1, …, (2r+1)^2`: it starts at `(r, 1 - r)`, goes up the right
side, left along the top, down the left side and right along the bottom, and ends at the
corner `(r, -r)`, which holds `(2r+1)^2`. Here `back` is the number of steps from `p` forward
along the ring to that corner (for `r = 0`, the centre holds `1`). The centre reads, with
`y = 2` on top and `x = -2` on the left:

    17 16 15 14 13
    18  5  4  3 12
    19  6  1  2 11
    20  7  8  9 10
    21 22 23 24 25
-/
def label (p : ℤ × ℤ) : ℕ :=
  let x := p.1
  let y := p.2
  let r : ℤ := max |x| |y|
  let back : ℤ :=
    if y = -r then r - x
    else if x = -r then 3 * r + y
    else if y = r then 5 * r + x
    else 7 * r - y
  ((2 * r + 1) ^ 2 - back).toNat

/-- The square grid: two cells are adjacent when they share a side. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun p q => |p.1 - q.1| + |p.2 - q.2| = 1

/-- An island: a finite set `S` of cells, connected through common sides, such that no cell of
`S` holds 1 or a prime, and every cell outside `S` that shares a side with a cell of `S` holds a
prime. -/
def IsIsland (S : Finset (ℤ × ℤ)) : Prop :=
  (grid.induce (S : Set (ℤ × ℤ))).Connected ∧
  (∀ p ∈ S, label p ≠ 1 ∧ ¬ (label p).Prime) ∧
  (∀ q, q ∉ S → (∃ p ∈ S, grid.Adj p q) → (label q).Prime)

theorem main : ∃ S : Finset (ℤ × ℤ), 13 < S.card ∧ IsIsland S := by
  sorry

end OMA.S_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135
