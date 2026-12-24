import Mathlib

/-!
# The least column maximum of a positive integer frieze

Source: https://math.stackexchange.com/questions/2253197/a-conjecture-about-special-linear-group-and-fibonacci-number (the question, its Conjecture)

For a positive integer `m` the source defines `T_m` as the set of integer matrices `A = (a_ij)`
with rows `1, …, m` and columns `1, 2, …` such that
`a_ij a_i(j+1) - a_(i-1)(j+1) a_(i+1)j = 1` for all `i ≥ 2` and `j ≥ 1` (all four entries lying in
`A`, so `i ≤ m - 1`), and `a_1j = 1 = a_mj` for all `j`. Drawn with each row shifted half a step,
these are frieze patterns: `a_ij` and `a_i(j+1)` are the left and right corners of a diamond with
top `a_(i-1)(j+1)` and bottom `a_(i+1)j`, and left times right minus top times bottom is `1`.
The source claims that `T_m` is nonempty and finite and that the columns of each `A ∈ T_m` are
periodic, with period `p(A)`, and conjectures that
`g(m) = max_{A ∈ T_m} min {max A c_1, max A c_2, …, max A c_p(A)}`
is `1, 1, 2, 2, 3, 3, 5, 5, 8, 8, 13, 13, …`, where `c_j` is the column vector with `1` in position
`j` and `0` elsewhere, so `max A c_j` is the largest entry of column `j` of `A`. Its examples are
`T_3` (middle row `1, 2, 1, 2, …`, so `g(3) = 1`) and `T_4` (`g(4) = 1`), so the list starts at
`m = 3`. In closed form, as on the problem page: `g(m) = F_⌊(m+1)/2⌋`, with `F_0 = 0`, `F_1 = 1`.
The source reports a computer check for `m ≤ 10`.

Conventions:
- Entries are strictly positive integers, as on the problem page: the source claims that `T_m` is
  finite and all its examples are positive, while over all of `ℤ` already `T_4` is infinite
  (middle rows `t, 0, 0, …` and `-1, -1, …` for any integer `t`). The positive arrays are the
  Conway–Coxeter frieze patterns.
- An array is a function `a : ℕ → ℕ → ℤ`, `a i j` being the entry in row `i` (`1 ≤ i ≤ m`) and
  column `j` (`1 ≤ j`), the source's indexing; values of `a` outside these ranges are never used.
  The range `2 ≤ i ≤ m - 1` of the rule is written `2 ≤ i` and `i + 1 ≤ m`.
- The minimum is over all columns `j ≥ 1`; by the source's periodicity claim it equals the minimum
  over one period `c_1, …, c_p(A)`.
- The nested extrema (max over arrays, min over columns, max over the rows of a column) are
  `IsGreatest`, `IsLeast` and `IsGreatest`; `F_k` is `Nat.fib k` (`Nat.fib 0 = 0`,
  `Nat.fib 1 = 1`), and `⌊(m+1)/2⌋` is the natural number division `(m + 1) / 2`.
- `m ≥ 2` as on the problem page. The source's list starts at `m = 3`; for `m = 2` the only array is
  all ones and both sides are `1 = F_1`.

Not stated here: the source's claims that `T_m` is nonempty and finite and that the columns are
periodic (main does not need them), and the triangulation reformulation on the problem page.

Credit: @cenyejinxi
-/

namespace OMA.S_mse2253197_frieze_column_minimax

/-- `a` is an element of the source's set `T_m` with all entries strictly positive: `a i j` is the
entry in row `i` (`1 ≤ i ≤ m`) and column `j` (`1 ≤ j`); values of `a` outside these ranges are
never used. -/
def IsPosFrieze (m : ℕ) (a : ℕ → ℕ → ℤ) : Prop :=
  (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → 0 < a i j) ∧
  (∀ j, 1 ≤ j → a 1 j = 1 ∧ a m j = 1) ∧
  (∀ i j, 2 ≤ i → i + 1 ≤ m → 1 ≤ j →
    a i j * a i (j + 1) - a (i - 1) (j + 1) * a (i + 1) j = 1)

/-- The set of column maxima of `a`: for each column `j ≥ 1`, the greatest of the entries
`a 1 j, …, a m j`. -/
def colMaxima (m : ℕ) (a : ℕ → ℕ → ℤ) : Set ℤ :=
  {x | ∃ j, 1 ≤ j ∧ IsGreatest {y | ∃ i, 1 ≤ i ∧ i ≤ m ∧ y = a i j} x}

theorem main : ∀ m : ℕ, 2 ≤ m →
    IsGreatest {v : ℤ | ∃ a : ℕ → ℕ → ℤ, IsPosFrieze m a ∧ IsLeast (colMaxima m a) v}
      (Nat.fib ((m + 1) / 2) : ℤ) := by
  sorry

end OMA.S_mse2253197_frieze_column_minimax
