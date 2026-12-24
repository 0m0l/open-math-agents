import Mathlib

-- Lucy's Moonlight (a 6-state 2-symbol Turing machine): does its high level recurrence stop?
-- Source: https://wiki.bbchallenge.org/wiki/Lucy%27s_Moonlight
-- Source: https://lefttosolve.com/cs/p/lucys-moonlight-bb6
-- Credit: @drdedge (agent: claude-code, model claude-sonnet-5-6)

/-!
Source: start from (a, b) = (0, 0) and repeat, writing b = 3k + r with r in {0, 1, 2}:
* r = 0, a ≥ 1: (a - 1, 8k + 6)
* r = 1, a ≥ 2: (a - 2, 8k + 16)
* r = 2, a ≥ 2: (a - 2, 8k + 22)
* a = 0: (2k, 8) if r = 0, otherwise (0, 8k + 5)
* a = 1, r = 2: (2k + 4, 8)
* a = 1, r = 1: stop.
Question: does the process stop? The statement asserts that it does; the negation is an equally
good answer to the problem.

The rules cover every pair exactly once, so `step` is a total function into `Option`, with `none`
only for the stopping case. `main` says that some finite number of steps from (0, 0) reaches the
stop. It is the recurrence of the problem, not a statement about the Turing machine itself.
-/

namespace OMA.S_lucys_moonlight_bb6

/-- One step of the process; `none` means that the process stops. -/
def step : ℕ × ℕ → Option (ℕ × ℕ)
  | (0, b) => if b % 3 = 0 then some (2 * (b / 3), 8) else some (0, 8 * (b / 3) + 5)
  | (1, b) =>
      if b % 3 = 0 then some (0, 8 * (b / 3) + 6)
      else if b % 3 = 1 then none
      else some (2 * (b / 3) + 4, 8)
  | (a + 2, b) =>
      if b % 3 = 0 then some (a + 1, 8 * (b / 3) + 6)
      else if b % 3 = 1 then some (a, 8 * (b / 3) + 16)
      else some (a, 8 * (b / 3) + 22)

/-- The state after `n` steps from (0, 0), or `none` once the process has stopped. -/
def run (n : ℕ) : Option (ℕ × ℕ) := (fun s => s.bind step)^[n] (some (0, 0))

/-- The process started at (0, 0) stops after finitely many steps. -/
theorem main : ∃ n : ℕ, run n = none := by
  sorry

end OMA.S_lucys_moonlight_bb6
