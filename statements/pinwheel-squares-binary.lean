import Mathlib

/-!
# Pinwheel squares: a perfect square whose binary digits fill a square grid with quarter-turn symmetry

Source: https://mathoverflow.net/questions/515784 (the question)

The question (Philip Weiss): call `m > 1` a pinwheel square if it is a perfect square and its binary digits,
written row by row in a square grid, form a quarter-turn-symmetric matrix. Do pinwheel squares exist?

The precise reading (the problem page): call an integer `m > 1` a pinwheel square if `m` is a perfect square,
the binary expansion of `m` has exactly `n ^ 2` digits for some `n ≥ 2`, and the `n × n` matrix obtained by
writing these digits row by row (most significant digit at the top left) is invariant under rotation by a quarter
turn. Question: does a pinwheel square exist?

The asker reports that an exhaustive search over all quarter-turn-symmetric binary matrices of size up to
`10 × 10` found none, and gives the pinwheel prime `18153809`, whose `5 × 5` matrix has the rows
`10001`, `01010`, `00000`, `01010`, `10001`. A commenter on the question reports an exhaustive search that found
none up to `15 × 15`, that is below `2 ^ 225`.

Conventions:
- The question is a yes/no question and the source conjectures neither answer. `main` states the proposition it
  asks about: a pinwheel square exists. A negative answer is a proof of the negation of `main`.
- `m` ranges over `ℕ`; the source's `m` is an integer with `m > 1`, so nothing is lost. A perfect square is
  Mathlib's `IsSquare m`, that is `m = r * r` for some `r : ℕ`.
- The binary expansion of `m` is `Nat.digits 2 m` (least significant digit first, no leading zeros): its length
  is the number of binary digits of `m`, and its reverse lists the digits starting from the most significant one.
  The grid is never padded with leading zeros, so its top left digit is `1`, as on the problem page (exactly
  `n ^ 2` digits). A commenter asks whether padding is allowed and the asker has not replied, but padding would
  make `16` an example (`000010000` gives a `3 × 3` matrix whose only `1` is at the centre), which the asker's
  search (and the commenter's search up to `15 × 15`) rules out.
- `binaryGrid n m` has in row `i`, column `j` (both in `Fin n`, row `0` at the top, column `0` at the left) the
  digit in reading position `i * n + j`, counted from `0` at the most significant digit: the rows are filled from
  top to bottom, each from left to right. When `m` has exactly `n ^ 2` binary digits every position holds a digit
  of `m`, so the fallback value `0` of `List.getD` never occurs.
- `quarterTurn M` is the clockwise quarter turn: its entry in row `i`, column `j` is the entry of `M` in row
  `n - 1 - j` (that is `Fin.rev j`), column `i`. A matrix is invariant under the clockwise quarter turn exactly
  when it is invariant under the counterclockwise one (the inverse rotation). The property also does not change
  if the digits are placed from the least significant end or column by column, since that replaces the matrix by
  a rotation or a reflection of it.
- The bound `n ≥ 2` is the problem page's; it also follows from `m > 1`, which gives at least two binary digits.
  The condition `m > 1` excludes `m = 1`, whose `1 × 1` matrix is trivially invariant.

Not stated here: pinwheel primes (the asker's example) and the analogous questions in other bases raised in the
comments and on the problem page; only the source's question, for base `2`, is stated.

Credit: @cenyejinxi
-/

namespace OMA.S_pinwheel_squares_binary

/-- The `n × n` grid of the binary digits of `m`, written row by row with the most significant digit at the top
left: the entry in row `i`, column `j` is the digit in reading position `i * n + j`, counted from `0` at the most
significant digit. -/
def binaryGrid (n m : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => (Nat.digits 2 m).reverse.getD (i.val * n + j.val) 0

/-- The rotation of a square matrix by a quarter turn (clockwise): the entry in row `i`, column `j` of the result
is the entry of `M` in row `n - 1 - j`, column `i`. -/
def quarterTurn {α : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => M (Fin.rev j) i

/-- `m` is a pinwheel square: `m > 1`, `m` is a perfect square, and for some `n ≥ 2` the binary expansion of `m`
has exactly `n ^ 2` digits and the `n × n` matrix of these digits, written row by row with the most significant
digit at the top left, is invariant under a quarter turn. -/
def IsPinwheelSquare (m : ℕ) : Prop :=
  1 < m ∧ IsSquare m ∧
    ∃ n : ℕ, 2 ≤ n ∧ (Nat.digits 2 m).length = n ^ 2 ∧ quarterTurn (binaryGrid n m) = binaryGrid n m

theorem main : ∃ m : ℕ, IsPinwheelSquare m := by
  sorry

end OMA.S_pinwheel_squares_binary
