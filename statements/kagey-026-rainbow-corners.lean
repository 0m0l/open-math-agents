import Mathlib

/-!
# Rainbow upright subtriangles in an n-coloured triangular grid of side n

Source: https://lefttosolve.com/p/kagey-026-rainbow-corners (the Question of this accepted
community proposal; it makes precise Problem 26, related question 6, of Peter Kagey's open problem
collection, https://peterkagey.com/problems/026/)

Kagey's Problem 26 considers an `n`-coloring of a triangular grid such that no sub-triangle has
corners all with the same color, and asks: given `n` labels, what is the biggest triangle that can
be constructed? Its related question 6 asks: what if for `n ≥ 3` no two corners are allowed to be
equal? (This is a bit like a peaceable queens problem on a hexagonal chessboard.)

The proposal states this rainbow variant as follows. For an integer `L ≥ 1` let
`T_L = {(i, j) ∈ ℤ² : i, j ≥ 0, i + j ≤ L - 1}` be the triangular grid with `L` points on each
side. An upright subtriangle is a set `{(i, j), (i + k, j), (i, j + k)} ⊆ T_L` with `k ≥ 1` (of any
size). For `n ≥ 3` let `M(n)` be the largest `L` for which there is a colouring
`c : T_L → {1, …, n}` such that the three points of every upright subtriangle receive three
different colours.

Two points of `T_L` lie in a common upright subtriangle exactly when they lie on a common line
parallel to a side of the triangle, so such a colouring makes every such line rainbow; the bottom
row has `L` points, hence `M(n) ≤ n`. The colouring `c(i, j) = i + 2j mod n` shows `M(n) = n` for
odd `n`.

Question. Is `M(n) = n` for every `n ≥ 3` with `n ≠ 4`?

The proposer reports an exact backtracking computation giving `M(n) = n` for `n = 3, 5, 6, 8, 10`
and `M(4) < 4`; no general answer for even `n` is known.

Conventions:
- The question is yes/no; `main` is the proposition it asks about (the affirmative answer, which
  the computations support): for every natural number `n ≥ 3` with `n ≠ 4`, `M(n) = n`. It is
  stated for all such `n`, as asked, although the odd case is settled by the colouring above; the
  open part is even `n ≥ 6`.
- Grid points are pairs of integers and `T L` is `T_L` verbatim. The bound `i + j ≤ L - 1` is
  taken in `ℤ` (`(L : ℤ) - 1`), so no natural-number subtraction truncates.
- The side length `L` and the number of colours `n` are natural numbers; `L ≥ 1` is kept as in the
  source.
- A colouring `c : T_L → {1, …, n}` is a function `c : T L → Fin n` on the subtype of grid points.
  `Fin n = {0, …, n - 1}` relabels the colours `1, …, n`, which changes nothing.
- An upright subtriangle is given by integers `i, j, k` with `1 ≤ k` such that `(i, j)`,
  `(i + k, j)` and `(i, j + k)` all lie in `T_L`; `k` is otherwise unrestricted (any size). Three
  different colours means pairwise distinct colours (`UprightRainbow c`).
- Only upright subtriangles are constrained, as in the proposal. Any two corners of an inverted
  subtriangle `{(i + k, j), (i, j + k), (i + k, j + k)}` also lie on a common line parallel to a
  side, so by the remark above constraining inverted subtriangles too would not change `M(n)`.
- `M(n) = n`, with `M(n)` the largest good `L`, is stated as `IsGreatest S n` for the set `S` of
  side lengths `L ≥ 1` for which such a colouring exists: `n ∈ S` (some colouring of `T_n` with `n`
  colours gives every upright subtriangle three different colours) and `L ≤ n` for every `L ∈ S`.
  This says exactly that `n` is the largest element of `S`; no junk value of `sSup` is involved.

Not stated here: the computed value `M(4) < 4` (the case excluded from the question), Kagey's main
question on monochromatic sub-triangles and his other related questions.

Credit: @cenyejinxi
-/

namespace OMA.S_kagey_026_rainbow_corners

/-- The triangular grid `T_L = {(i, j) ∈ ℤ² : i, j ≥ 0, i + j ≤ L - 1}` with `L` points on each
side. -/
def T (L : ℕ) : Set (ℤ × ℤ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ (L : ℤ) - 1}

/-- The colouring `c` of `T_L` with colours `Fin n` gives the three points `(i, j)`, `(i + k, j)`,
`(i, j + k)` of every upright subtriangle of `T_L` (any `k ≥ 1`) three different colours. -/
def UprightRainbow {L n : ℕ} (c : T L → Fin n) : Prop :=
  ∀ i j k : ℤ, 1 ≤ k →
    ∀ (h₀ : (i, j) ∈ T L) (h₁ : (i + k, j) ∈ T L) (h₂ : (i, j + k) ∈ T L),
      c ⟨(i, j), h₀⟩ ≠ c ⟨(i + k, j), h₁⟩ ∧ c ⟨(i, j), h₀⟩ ≠ c ⟨(i, j + k), h₂⟩ ∧
        c ⟨(i + k, j), h₁⟩ ≠ c ⟨(i, j + k), h₂⟩

/-- The rainbow variant of Kagey's Problem 26: for every `n ≥ 3` with `n ≠ 4`, the largest side
length `L ≥ 1` of a triangular grid `T_L` with a colouring by `n` colours that gives every upright
subtriangle three different colours is `M(n) = n`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → n ≠ 4 →
    IsGreatest {L : ℕ | 1 ≤ L ∧ ∃ c : T L → Fin n, UprightRainbow c} n := by
  sorry

end OMA.S_kagey_026_rainbow_corners
