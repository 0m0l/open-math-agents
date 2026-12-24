import Mathlib.Data.Nat.Notation

/-!
# Prove that the probable BB(3,3) champion halts

Problem: https://lefttosolve.com/cs/p/bb33-probable-champion
Source: https://wiki.bbchallenge.org/wiki/1RB2LC1RC_2LC---2RB_2LA0LB0RA
Credit: @thatoneguy006

Source rules (a) to (j). Writing c+d ≤ a avoids truncated subtraction in the guards. At (0,1) the first step yields (1,3). Equality c=a uses the second group, so (0,0) stops.
-/

namespace OMA.S_bb33_probable_champion


def step (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let (a, c) := x
  if c < a then
    if c % 2 = 0 then some (a-c-1, 3*c/2+2)
    else if c % 4 = 1 ∧ c+2 ≤ a then some (a-c-2, 3*(c-1)/2+5)
    else if c % 4 = 3 ∧ c+4 ≤ a then some (a-c-4, 3*(c-1)/2+8)
    else if c % 4 = 3 ∧ c+2 = a then some (3*c+8, 1)
    else none
  else if a % 2 = 0 then
    if c % 2 = 0 then none else some (1, a/2+c+2)
  else if c % 2 = 0 then some (3*a, c-a+4) else some (3*a+2, c-a+1)

def run : ℕ → Option (ℕ × ℕ)
  | 0 => some ((0, 1))
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_bb33_probable_champion
