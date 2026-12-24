import Mathlib.Data.Nat.Notation

/-!
# A counter with resets whose fate is unknown

Problem: https://lefttosolve.com/cs/p/bb6-reset-counter
Source: https://wiki.bbchallenge.org/wiki/1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE
Credit: @thatoneguy006

The question in the brief concerns the reset process. It stops both on a halt and on entry to the translated cycle case of the source. This does not claim that the latter halts the original machine. The initial (0,3) goes to (3,0), then (0,9). At (0,0) the reset process stops.
-/

namespace OMA.S_bb6_reset_counter


def step (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let (n, m) := x
  if 3 ≤ m then
    if n % 2 = 0 then some (3*n/2 + 3, m-3) else some ((3*n+5)/2, m-2)
  else if m = 2 then
    if n % 2 = 1 then some (0, 3*n+5) else none
  else if (n+m) % 2 = 1 then some (0, 3*(n+m)) else none

def run : ℕ → Option (ℕ × ℕ)
  | 0 => some ((0, 3))
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb6_reset_counter
