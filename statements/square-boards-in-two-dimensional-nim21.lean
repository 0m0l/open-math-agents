import Mathlib

/-!
# Square boards in two-dimensional Nim (Nim21)

Source: https://mathoverflow.net/questions/186096/removing-pawns-the-game (the motivating
question and its accepted answer https://mathoverflow.net/a/186101; the conjecture itself is the
Left to Solve community proposal posed by Cedric,
https://lefttosolve.com/p/square-boards-in-two-dimensional-nim21)

Let `[n] = {1, …, n}`. Consider the finite impartial normal-play game whose positions are
subsets `S ⊆ [n] × [n]`. A legal move replaces `S` by `S \ T`, where `T` is any nonempty subset
of `S` contained in a single row or a single column. The player making the last move wins.

Write `g(S)` for the Sprague–Grundy value, defined by `g(∅) = 0` and
`g(S) = mex {g(S \ T) : T is a legal removal}`, where mex denotes the least nonnegative integer
absent from the set.

Conjecture. For every integer `n ≥ 2`, `g([n] × [n]) = 0`. Equivalently, every complete square
board of order greater than one is a second-player winning position.

The even case is known: the second player answers each move by its image under the 180-degree
rotation of the board, which sends every row and every column to a different one, so the image is
disjoint from the move. The open part is odd `n ≥ 3`. The proposer reports `g([n] × [n]) = 0`
for `n = 3, 5, 7`, while the complete `3 × 5` board is a first-player win.

Conventions:
- A cell is a pair `(i, j) : ℕ × ℕ` with row `i` and column `j`; `[n]` is `Finset.Icc 1 n`, so
  the complete board `[n] × [n]` is `Finset.Icc 1 n ×ˢ Finset.Icc 1 n`.
- A position is a finite set of cells, `S : Finset (ℕ × ℕ)`. Every position reachable from `S`
  is a subset of `S`, so the value of `S` depends on `S` alone: `grundy` is defined on all finite
  sets of cells and agrees with the source's `g` on subsets of `[n] × [n]`.
- `T` lies in a single row if all its cells have the same first coordinate, in a single column
  if all its cells have the same second coordinate (`IsLegalRemoval`).
- `mex A` is `sInf Aᶜ` in `ℕ`, the least natural number not in `A`. It is only applied to finite
  sets (`S` has finitely many subsets `T`), so `Aᶜ` is nonempty and the value `sInf ∅ = 0` never
  arises. For `S = ∅` there is no legal removal, so `grundy ∅ = mex ∅ = 0`, as in the source.
- `grundy` is defined by well-founded recursion on the number of cells of the position (a legal
  removal deletes at least one cell). Mathlib has no Sprague–Grundy values or mex (its
  combinatorial game theory is no longer part of it), so both are defined here exactly as the
  source defines them.
- `main` is the conjecture as written, for every `n ≥ 2`, even and odd. The bound `2 ≤ n` is the
  source's and is needed: the `1 × 1` board has value `1`.

Not stated here: the broader MathOverflow question (for which `m × n` grids the first player
wins), which has no conjectured answer, and the equivalent second-player-win and bipartite-graph
formulations of the conjecture.

Credit: @cenyejinxi
-/

namespace OMA.S_square_boards_in_two_dimensional_nim21

/-- `T` is a legal removal from the position `S`: a nonempty subset of `S` all of whose cells lie
in a single row (same first coordinate) or in a single column (same second coordinate). -/
def IsLegalRemoval (S T : Finset (ℕ × ℕ)) : Prop :=
  T.Nonempty ∧ T ⊆ S ∧ ((∃ i, ∀ p ∈ T, p.1 = i) ∨ (∃ j, ∀ p ∈ T, p.2 = j))

/-- The minimum excluded value of a set `A` of natural numbers: the least natural number that is
not in `A`. -/
noncomputable def mex (A : Set ℕ) : ℕ :=
  sInf Aᶜ

/-- The Sprague–Grundy value `g(S)` of the position `S`: the mex of the values `g(S \ T)` over all
legal removals `T` from `S`. -/
noncomputable def grundy (S : Finset (ℕ × ℕ)) : ℕ :=
  mex {k | ∃ T, ∃ _h : IsLegalRemoval S T, grundy (S \ T) = k}
termination_by S.card
decreasing_by exact Finset.card_lt_card (Finset.sdiff_ssubset _h.2.1 _h.1)

theorem main : ∀ n : ℕ, 2 ≤ n → grundy (Finset.Icc 1 n ×ˢ Finset.Icc 1 n) = 0 := by
  sorry

end OMA.S_square_boards_in_two_dimensional_nim21
