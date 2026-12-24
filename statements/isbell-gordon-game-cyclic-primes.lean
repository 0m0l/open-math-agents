import Mathlib

/-!
# Isbell's Gordon-game conjecture: Black wins the Gordon game on ℤ_p for every prime p > 5

Source: https://arxiv.org/abs/2612.15582 (Conjecture 1, Isbell's Gordon-game conjecture as stated in
the dynamic survey DS10; the game is defined in Section 1.1)

Let G be a finite group with identity e. In the Gordon game Γ(G), introduced by Isbell, a counter
starts on e; White and Black move it alternately (White first), and the move to x_{k+1} is legal
iff x_{k+1} ∉ {e, x_1, …, x_k} and x_k⁻¹ x_{k+1} ∉ {x_1, x_1⁻¹ x_2, …, x_{k-1}⁻¹ x_k}. So a play
of length k lists k distinct nonidentity positions reached by k distinct steps. The first player
unable to move loses; W (resp. B) denotes a forced win for White (resp. Black).
For ℤ_n, written additively as on the problem page: the counter starts at x_0 = 0, and the move
from x_k to x_{k+1} is legal iff x_{k+1} ∉ {x_0, x_1, …, x_k} and the step x_{k+1} - x_k differs
from all earlier steps x_1 - x_0, …, x_k - x_{k-1} (all mod n).

Conjecture 1 (Isbell). Black wins Γ(ℤ_p) for every prime p > 5.
The problem page asks: does Black have a winning strategy on ℤ_p for every prime p > 5?

Conventions:
- ℤ_n is `ZMod n`; `main` quantifies over natural numbers p with `Nat.Prime p` and `5 < p`.
- A state of the game records the current position x_k (`pos`), the set {x_0, …, x_k} of visited
  positions (`visited`) and the set {x_1 - x_0, …, x_k - x_{k-1}} of steps used (`steps`); the
  legality of every later move depends only on these (the paper's step-coordinate state, plus the
  current position). The start is (0, {0}, ∅): no step has been used yet, so White's first move
  may go to any nonzero position. Moving the counter to y is legal iff y ∉ visited and
  y - pos ∉ steps, and it leads to (y, insert y visited, insert (y - pos) steps). A zero step is
  excluded automatically, since the current position is always visited.
- That Black has a winning strategy is the inductive predicate `BlackWins`, read at states where
  White is to move: Black wins from s iff Black has a reply map such that every legal White move y has
  a legal Black reply after which Black again wins (by choice, the same as: for every legal y
  there is a legal reply z with Black winning afterwards; a single map is used only because Lean
  rejects an inductive nested under ∃). If White has no legal move at s, White loses and
  `BlackWins s` holds. Every play ends after at most n - 1 moves (each move visits a new element
  of `ZMod n`), so this inductive predicate is exactly the existence of a winning strategy for
  Black, the second player.
- The yes/no question is stated as the proposition it asks about, which is the conjecture itself:
  Black wins for every prime p > 5.

Credit: @cenyejinxi
-/

namespace OMA.S_isbell_gordon_game_cyclic_primes

/-- A state of the Gordon game on `ZMod n` after the moves x_1, …, x_k: the current position
`pos = x_k`, the visited positions `visited = {x_0, x_1, …, x_k}` and the steps used so far
`steps = {x_1 - x_0, …, x_k - x_{k-1}}`. -/
structure State (n : ℕ) where
  pos : ZMod n
  visited : Finset (ZMod n)
  steps : Finset (ZMod n)

/-- The start of the game: the counter is at x_0 = 0, the only visited position, and no step has
been used yet. -/
def start (n : ℕ) : State n where
  pos := 0
  visited := {0}
  steps := ∅

/-- Moving the counter from `s.pos` to `y` is legal: `y` is a new position and the step
`y - s.pos` differs from all earlier steps. -/
def State.Legal {n : ℕ} (s : State n) (y : ZMod n) : Prop :=
  y ∉ s.visited ∧ y - s.pos ∉ s.steps

/-- The state after moving the counter from `s.pos` to `y`. -/
def State.move {n : ℕ} (s : State n) (y : ZMod n) : State n where
  pos := y
  visited := insert y s.visited
  steps := insert (y - s.pos) s.steps

/-- `BlackWins s`, for a state `s` with White to move: Black has a winning strategy from `s`.
Black has a reply `reply y` to each move `y` of White such that, whenever White's move `y` is
legal, the reply is legal and Black again has a winning strategy from the state after both moves.
When White has no legal move at `s`, White loses and the conditions hold vacuously. -/
inductive BlackWins {n : ℕ} : State n → Prop
  | intro (s : State n) (reply : ZMod n → ZMod n)
      (reply_legal : ∀ y, s.Legal y → (s.move y).Legal (reply y))
      (reply_wins : ∀ y, s.Legal y → BlackWins ((s.move y).move (reply y))) :
      BlackWins s

theorem main : ∀ p : ℕ, p.Prime → 5 < p → BlackWins (start p) := by
  sorry

end OMA.S_isbell_gordon_game_cyclic_primes
