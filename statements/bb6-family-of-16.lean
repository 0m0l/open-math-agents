import Mathlib.Data.Nat.Notation

/-!
# One orbit, sixteen undecided 6-state machines

Problem: https://lefttosolve.com/cs/p/bb6-family-of-16
Source: https://wiki.bbchallenge.org/wiki/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC
Credit: @thatoneguy006

The N rules preserve n at least four from (4,4). Its successor is (9,2). With m zero, even n stops but odd n resets. The source offsets 2k+4 and 2k+5 both give the displayed reset formulas.
-/

namespace OMA.S_bb6_family_of_16


def step (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let (n, m) := x
  if n % 2 = 0 then
    if 2 ≤ m then some (3*(n/2)+3, m-2)
    else if m = 1 then some (4, 3*n+8) else none
  else if 1 ≤ m then some (3*(n/2)+4, m-1) else some (4, 3*n+7)

def run : ℕ → Option (ℕ × ℕ)
  | 0 => some ((4, 4))
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb6_family_of_16
