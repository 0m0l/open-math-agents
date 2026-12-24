import Mathlib

/-!
# A 3/2-walk that rounds up, from a 23-instruction counter program

Source: https://wiki.bbchallenge.org/wiki/CounterScript
Credit: @drdedge

The source gives the rules of a 23-instruction CounterScript program as
start -> (1, 1); (2a, b+1) -> (3a, b); (2a+1, b) -> (3a+2, b+2); (a, 0) -> halt.
The question is whether the process ever stops. The theorem below says that it never does
(the expected answer; a proof of its negation answers the question the other way):
after any number n of steps from (1, 1), the second component b is not zero.
A state with b = 0 is left unchanged by step, so b is nonzero at every index exactly when
the process never reaches a stopping state.
In both active branches the division by 2 is exact, and b - 1 is used only when b is positive.
-/

namespace OMA.S_ceil_hydra_walk

/-- One step on (a, b). A stopped state (b = 0) stays where it is. -/
def step (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 = 0 then s
  else if s.1 % 2 = 0 then (3 * s.1 / 2, s.2 - 1)
  else ((3 * s.1 + 1) / 2, s.2 + 2)

theorem main : ∀ n : ℕ, (step^[n] (1, 1)).2 ≠ 0 := by
  sorry

end OMA.S_ceil_hydra_walk
