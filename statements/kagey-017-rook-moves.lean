import Mathlib

/-!
# Maximum number of legal moves for same-color rooks

Source: https://peterkagey.com/problems/017/
Reference: https://oeis.org/A278211
Credit: @eltociear

Place any number of same-color rooks on an `n × n` board, at most one rook per square. Count each
legal move from a rook to a vacant square on its row or column with no intervening rook. Is the
maximum `0, 4, 12, 28, 48, 76` for `n = 1, …, 6`, and `4 (n - 2)^2 + 8` for every `n ≥ 7`?

Conventions:
* Squares are `Fin n × Fin n` (row, column); a placement is any `Finset` `S` of occupied squares
  (possibly empty).
* `between a b c` means `b` lies strictly between `a` and `c`.
* A legal move is a pair `(p, q)` with a rook on `p`, `q` vacant, `q` on the same row (resp. column)
  as `p`, and no rook on any square of that row (resp. column) strictly between them. Distinct
  pairs are distinct moves, so a rook moving to two different squares counts twice.
* `moveCount n S` is the number of legal moves of placement `S`; `main` states that for every
  `n ≥ 1` the maximum of `moveCount n S` over all placements is `answer n`. A proof of `main` or
  of its negation resolves the question.
-/

namespace OMA.S_kagey_017_rook_moves

/-- `b` lies strictly between `a` and `c`. -/
def between {n : ℕ} (a b c : Fin n) : Prop :=
  (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- A legal rook move from `p` to `q` for the placement `S`. -/
def LegalMove {n : ℕ} (S : Finset (Fin n × Fin n)) (p q : Fin n × Fin n) : Prop :=
  p ∈ S ∧ q ∉ S ∧
    ((p.1 = q.1 ∧ ∀ c : Fin n, between p.2 c q.2 → (p.1, c) ∉ S) ∨
     (p.2 = q.2 ∧ ∀ r : Fin n, between p.1 r q.1 → (r, p.2) ∉ S))

open Classical in
/-- Total number of legal moves of the placement `S` on the `n × n` board. -/
noncomputable def moveCount (n : ℕ) (S : Finset (Fin n × Fin n)) : ℕ :=
  (Finset.univ.filter (fun pq : (Fin n × Fin n) × (Fin n × Fin n) => LegalMove S pq.1 pq.2)).card

/-- The conjectured maximum. -/
def answer (n : ℕ) : ℕ :=
  if n = 1 then 0 else if n = 2 then 4 else if n = 3 then 12 else if n = 4 then 28
  else if n = 5 then 48 else if n = 6 then 76 else 4 * (n - 2) ^ 2 + 8

/-- For every `n ≥ 1`, the maximum number of legal moves over all placements of same-color rooks on
an `n × n` board is `answer n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    IsGreatest (Set.range (moveCount n)) (answer n) := by
  sorry

end OMA.S_kagey_017_rook_moves
