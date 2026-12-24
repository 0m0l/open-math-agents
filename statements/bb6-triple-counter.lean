import Mathlib.Data.Nat.Notation

/-!
# Three counters with resets: does the machine stop?

Problem: https://lefttosolve.com/cs/p/bb6-triple-counter
Source: https://wiki.bbchallenge.org/wiki/1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE
Credit: @thatoneguy006

The five disjoint cases are the unaccelerated rules. (3,0,0) goes to (2,0,2), while any (0,0,c) stops and (0,1,0) resets to (9,0,0).
-/

namespace OMA.S_bb6_triple_counter


def step (x : ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ) :=
  match x with
  | (a, b+2, c) => some (a, b, c+3)
  | (a+1, 0, c) => some (a, c, 2)
  | (a+1, 1, c) => some (a, c, 6)
  | (0, 1, c) => some (2*c+9, 0, 0)
  | (0, 0, _) => none

def run : ℕ → Option (ℕ × ℕ × ℕ)
  | 0 => some ((3, 0, 0))
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb6_triple_counter
