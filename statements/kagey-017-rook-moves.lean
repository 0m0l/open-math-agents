import Mathlib

/-!
# Maximum number of legal moves for same-color rooks

Source: https://peterkagey.com/problems/017/
Credit: @isturiz

Problem (Peter Kagey's Problem 17, first related question; OEIS A278211). Place any number of
same-color rooks on an `n` by `n` board, with at most one rook per square. Count each legal move
from a rook to a vacant square on its row or column with no intervening rook. Is the maximum
`0, 4, 12, 28, 48, 76` for `n = 1, 2, 3, 4, 5, 6` respectively, and `4 (n - 2)^2 + 8` for every
`n ≥ 7`?

`main` asserts the positive answer; a proof of its negation answers the question as well.

Conventions.
* The squares are `Fin n × Fin n` (row, column) and a placement of rooks is a finite set `S` of
  squares (at most one rook per square; `S` may be empty).
* A legal move goes from a square `a ∈ S` to a square `b ∉ S` in the same row or the same column
  such that no square strictly between `a` and `b` on that line is in `S`. Moves are counted as
  ordered pairs `(a, b)`.
* "The maximum is `M`" is `IsGreatest`: some placement has exactly `M` legal moves and no
  placement has more.
-/

namespace OMA.S_kagey_017_rook_moves

/-- `k` lies strictly between `i` and `j`. -/
def StrictlyBetween {n : ℕ} (i j k : Fin n) : Prop :=
  (i < k ∧ k < j) ∨ (j < k ∧ k < i)

/-- A legal move of the placement `S` from the square `a` (occupied) to the square `b` (vacant):
same row or same column, and no rook strictly between them. -/
def IsMove {n : ℕ} (S : Finset (Fin n × Fin n)) (a b : Fin n × Fin n) : Prop :=
  a ∈ S ∧ b ∉ S ∧
    ((a.1 = b.1 ∧ ∀ k : Fin n, StrictlyBetween a.2 b.2 k → (a.1, k) ∉ S) ∨
      (a.2 = b.2 ∧ ∀ k : Fin n, StrictlyBetween a.1 b.1 k → (k, a.2) ∉ S))

/-- The number of legal moves of the placement `S`. -/
noncomputable def moveCount {n : ℕ} (S : Finset (Fin n × Fin n)) : ℕ :=
  {p : (Fin n × Fin n) × (Fin n × Fin n) | IsMove S p.1 p.2}.ncard

/-- The conjectured maximum: `0, 4, 12, 28, 48, 76` for `n = 1, …, 6` and `4 (n - 2)^2 + 8`
for `n ≥ 7` (the value at `n = 0` is irrelevant). -/
def conjecturedMax : ℕ → ℕ
  | 1 => 0
  | 2 => 4
  | 3 => 12
  | 4 => 28
  | 5 => 48
  | 6 => 76
  | n => 4 * (n - 2) ^ 2 + 8

/-- For every board size `n ≥ 1`, the maximum number of legal moves of a placement of
same-color rooks on the `n × n` board is `conjecturedMax n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    IsGreatest (Set.range (moveCount (n := n))) (conjecturedMax n) := by
  sorry

end OMA.S_kagey_017_rook_moves
