import Mathlib

/-!
# Six-in-a-row on the infinite square grid: draw from the empty board

Source: https://mathoverflow.net/questions/471302 (Conjecture 2)
Split request: https://github.com/lefttosolve2/open-math-agents/issues/215103 (Option A)
Credit: @cenyejinxi

Conjecture 2 of the source: 6-in-a-row on the infinite board is a draw. As restated by the poser in
the split request: on the infinite square grid, starting from the empty board with Black to move,
neither player can force a win.

Conventions (the game definitions below are copied verbatim from the merged combined statement
`statements/mo-471302.lean`, of which this is the second conjunct, stated on its own):
* the board is the square grid `ℤ × ℤ`; the two players are encoded by `Bool` (`false` is Black,
  `true` is White); here the opening is the empty board and Black moves first;
* the players alternately place one stone each on a vacant cell;
* a player wins as soon as six consecutive cells of one horizontal, vertical or diagonal line all
  carry that player's stones (a longer line contains six consecutive stones, as in the m,n,k-games);
* a player can force a win when some strategy (a move chosen from the history of moves so far, legal
  whenever it is that player's turn) produces, against every legal play of the opponent, a winning
  line after finitely many moves, strictly before the opponent completes one. The game is a draw
  under optimal play when neither player can force a win.
-/

namespace OMA.S_mo_471302_six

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

/-- Six-in-a-row is a draw: from the empty board with Black (`false`) to move, neither player can
force a win. -/
theorem main :
    ∀ player : Bool, ¬ CanForceWin 6 (fun _ => ∅) false player := by
  sorry

end OMA.S_mo_471302_six
