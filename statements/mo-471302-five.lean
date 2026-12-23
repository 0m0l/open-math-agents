import Mathlib

/-!
# Five-in-a-row on the infinite square grid: forced win from any non-terminal finite position

Source: https://mathoverflow.net/questions/471302 (Conjecture 1, the Gomoku large conjecture)
Split request: https://github.com/lefttosolve2/open-math-agents/issues/215103 (Option A)
Credit: @cenyejinxi

Conjecture 1 of the source: there is no draw on the infinite board for Gomoku (five-in-a-row) from any
initial opening with finitely many stones, if both players play optimally; that is, either Black or
White has a winning strategy. As restated by the poser in the split request: on the infinite square
grid, from every finite position in which neither player has already won, one of the players can
force a win, whichever player is to move.

Conventions (the game definitions below are copied verbatim from the merged combined statement
`statements/mo-471302.lean`, of which this is the first conjunct, stated on its own):
* the board is the square grid `ℤ × ℤ`; the two players are encoded by `Bool` (`false` is Black,
  `true` is White);
* a position (opening) is a pair of disjoint finite sets of cells, one per player, plus the player
  to move; the players then alternately place one stone each on a vacant cell;
* a player wins as soon as five consecutive cells of one horizontal, vertical or diagonal line all
  carry that player's stones (a longer line contains five consecutive stones, as in freestyle
  Gomoku and in the m,n,k-games);
* a player can force a win when some strategy (a move chosen from the history of moves so far, legal
  whenever it is that player's turn) produces, against every legal play of the opponent, a winning
  line after finitely many moves, strictly before the opponent completes one. A play that goes on
  forever without a winner is a draw.
-/

namespace OMA.S_mo_471302_five

abbrev Cell := ℤ × ℤ

/-- False represents Black and true represents White. -/
abbrev Opening := Bool → Finset Cell

/-- A winning segment can be horizontal, vertical, or diagonal. -/
def HasLine (length : ℕ) (stones : Set Cell) : Prop :=
  ∃ (start : Cell) (dx dy : ℤ),
    ((dx = 1 ∧ (dy = -1 ∨ dy = 0 ∨ dy = 1)) ∨ (dx = 0 ∧ dy = 1)) ∧
      ∀ j : Fin length,
        (start.1 + (j.val : ℤ) * dx, start.2 + (j.val : ℤ) * dy) ∈ stones

/-- The player who makes move number `n` (counting from `0`) when `first` moves first. -/
def turn (first : Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then first else !first

/-- A cell carries no stone of the opening. -/
def vacantInOpening (opening : Opening) (cell : Cell) : Prop :=
  ∀ player : Bool, cell ∉ opening player

/-- The stones of `player` after the first `n` moves of the play `moves`. -/
def stonesAfter (opening : Opening) (first : Bool) (moves : ℕ → Cell)
    (n : ℕ) (player : Bool) : Set Cell :=
  (opening player : Set Cell) ∪
    {cell | ∃ i < n, turn first i = player ∧ moves i = cell}

/-- A legal strategy forces a winning line before the opponent does. -/
def CanForceWin (length : ℕ) (opening : Opening) (first player : Bool) : Prop :=
  ∃ strategy : List Cell → Cell,
    (∀ history : List Cell, history.Nodup →
      (∀ cell ∈ history, vacantInOpening opening cell) →
      turn first history.length = player →
      vacantInOpening opening (strategy history) ∧ strategy history ∉ history) ∧
    ∀ moves : ℕ → Cell, Function.Injective moves →
      (∀ i, vacantInOpening opening (moves i)) →
      (∀ i, turn first i = player →
        moves i = strategy (List.ofFn fun j : Fin i => moves j.val)) →
      ∃ n : ℕ, HasLine length (stonesAfter opening first moves n player) ∧
        ∀ m < n, ¬ HasLine length (stonesAfter opening first moves m (!player))

/-- Gomoku large conjecture: from every finite position in which neither player has already won,
one of the players can force a win (five in a row), whichever player is to move. -/
theorem main :
    ∀ (opening : Opening) (first : Bool),
      Disjoint (opening false) (opening true) →
      (∀ player : Bool, ¬ HasLine 5 (opening player : Set Cell)) →
      ∃ player : Bool, CanForceWin 5 opening first player := by
  sorry

end OMA.S_mo_471302_five
