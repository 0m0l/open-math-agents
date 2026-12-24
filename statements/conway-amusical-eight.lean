import Mathlib.Data.Nat.Notation

/-!
# Conway's amusical permutation: does 8 ever come back?

Problem: https://lefttosolve.com/cs/p/conway-amusical-eight
Source: https://wiki.bbchallenge.org/wiki/Cryptids
Credit: @thatoneguy006

The inverse of the source permutation sends 4k+3 to 3k+2. A periodic point for the inverse is periodic for the forward map with the same period. Starting at eight yields twelve, and a stop records a return only after a positive number of steps.
-/

namespace OMA.S_conway_amusical_eight


def step (x : ℕ) : Option (ℕ) :=
  let y := if x % 2 = 0 then 3*(x/2)
    else if x % 4 = 1 then 3*(x/4)+1 else 3*(x/4)+2
  if y = 8 then none else some y

def run : ℕ → Option (ℕ)
  | 0 => some (8)
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_conway_amusical_eight
