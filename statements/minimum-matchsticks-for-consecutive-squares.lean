import Mathlib

/-!
# Minimum matchsticks for squares of sizes 1 to n: is a(47) = 939? (OEIS A294249)

Source: https://oeis.org/A294249 (the entry, with the comment of Benjamin Chaffin, Aug 03 2018,
giving the upper bound a(47) ≤ 939), as posed at
https://lefttosolve.com/p/minimum-matchsticks-for-consecutive-squares

OEIS A294249 is the minimum number of matchsticks required to make squares of size 1 × 1,
2 × 2, …, n × n simultaneously. The problem makes the model precise: for a positive integer n,
choose for each k ∈ {1, 2, …, n} an axis-parallel lattice square
S_k = [x_k, x_k + k] × [y_k, y_k + k] with integer corner (x_k, y_k) ∈ ℤ². Each perimeter ∂S_k
is a union of 4k unit edges of the integer grid ℤ². Let a(n) be the minimum number of distinct
unit grid edges in the union ∂S_1 ∪ … ∪ ∂S_n over all choices of (x_1, y_1), …, (x_n, y_n) ∈ ℤ²
(an edge used by several squares is a single matchstick). The terms listed for n ≤ 46 come from
computer searches; for n = 47 a configuration with 939 edges is known. The question: is
a(47) = 939, that is, does every choice of the 47 squares use at least 939 distinct unit edges?

Conventions:
- A unit edge of the grid is recorded as the unordered pair (`Sym2 (ℤ × ℤ)`) of its two
  endpoints, so two squares share a matchstick exactly when they contain the same unit segment.
- `perimeter k x y` is the set of the 4k unit edges on the boundary of [x, x + k] × [y, y + k]:
  the bottom and top sides at heights y and y + k, the left and right sides at abscissae x and
  x + k, each made of the k edges starting at offsets i ∈ `Finset.range k` = {0, 1, …, k - 1}.
- A choice of squares is a pair of functions `x y : ℕ → ℤ`: the square of side k has lower-left
  corner (x k, y k), and only the values at k = 1, …, n (`Finset.Icc 1 n`) are used.
- `a n` is the `sInf` of the set of edge counts of all choices; this set of naturals is nonempty,
  so `sInf` is its least element (no junk value). Also a 0 = 0 (empty union), as in the OEIS.
- The yes/no question is stated positively, as a 47 = 939. A configuration with 939 edges is
  known, so this is equivalent to the lower bound that the question spells out.

Not stated here: the other terms of A294249 and the upper bounds for a(48), …, a(63).

Credit: @cenyejinxi
-/

namespace OMA.S_minimum_matchsticks_for_consecutive_squares

/-- The horizontal unit edge of the integer grid from `(i, j)` to `(i + 1, j)`. -/
def hEdge (i j : ℤ) : Sym2 (ℤ × ℤ) := s((i, j), (i + 1, j))

/-- The vertical unit edge of the integer grid from `(i, j)` to `(i, j + 1)`. -/
def vEdge (i j : ℤ) : Sym2 (ℤ × ℤ) := s((i, j), (i, j + 1))

/-- The perimeter of the lattice square `[x, x + k] × [y, y + k]`: its `4k` unit edges
(bottom side, top side, left side, right side). -/
def perimeter (k : ℕ) (x y : ℤ) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.range k).image (fun i : ℕ => hEdge (x + i) y) ∪
  (Finset.range k).image (fun i : ℕ => hEdge (x + i) (y + k)) ∪
  (Finset.range k).image (fun i : ℕ => vEdge x (y + i)) ∪
  (Finset.range k).image (fun i : ℕ => vEdge (x + k) (y + i))

/-- The distinct unit edges in the union of the perimeters of the squares of sides `1, …, n`,
the square of side `k` having lower-left corner `(x k, y k)`. -/
def edgesUsed (n : ℕ) (x y : ℕ → ℤ) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.Icc 1 n).biUnion (fun k => perimeter k (x k) (y k))

/-- OEIS A294249: the least number of distinct unit edges (matchsticks) over all choices of the
lower-left corners of the squares of sides `1, …, n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ x y : ℕ → ℤ, (edgesUsed n x y).card = m}

/-- The question, stated positively: a(47) = 939. -/
theorem main : a 47 = 939 := by
  sorry

end OMA.S_minimum_matchsticks_for_consecutive_squares
