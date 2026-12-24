import Mathlib

/-!
# A 4/3-Collatz walk that must hit zero in the wrong residue

Source: https://wiki.bbchallenge.org/wiki/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC
Credit: @drdedge

Rules, from the source (writing x = 3q + r), starting at (x, y) = (0, 0):
  r = 0 : (4q+4, y+1)
  r = 1 : (4q+5, y+1), but halt if y = 0
  r = 2 : (4q+8, max(0, y-1))     (natural subtraction is exactly this)

Question: does the process ever stop? It is open and expected never to stop, so the
statement below says that it never stops; a proof of its negation is the other answer.
-/

namespace OMA.S_bb6_walk_four_thirds

/-- One step of the walk on a state `(x, y)`; `none` means the process stops. -/
def step (s : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if s.1 % 3 = 0 then some (4 * (s.1 / 3) + 4, s.2 + 1)
  else if s.1 % 3 = 1 then
    (if s.2 = 0 then none else some (4 * (s.1 / 3) + 5, s.2 + 1))
  else some (4 * (s.1 / 3) + 8, s.2 - 1)

/-- The state after `n` steps from `(0, 0)`; `none` once the process has stopped. -/
def run (n : ℕ) : Option (ℕ × ℕ) :=
  (fun o : Option (ℕ × ℕ) => o.bind step)^[n] (some (0, 0))

theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb6_walk_four_thirds
