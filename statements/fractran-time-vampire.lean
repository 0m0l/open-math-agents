import Mathlib.Data.Nat.Notation

/-!
# Time Vampire: a six-fraction program that should stop, but only after centuries

Problem: https://lefttosolve.com/cs/p/fractran-time-vampire
Source: https://wiki.bbchallenge.org/wiki/Fractran
Credit: @thatoneguy006

All denominators are positive. A zero remainder is precisely integrality, and the first success implements program order. Starting at two the first step gives 9. At one no fraction is applicable. The question concerns this program, independent of an accelerated description.
-/

namespace OMA.S_fractran_time_vampire

def program : List (ℕ × ℕ) :=
  [(14, 15), (1, 66), (9, 2), (121, 3), (5, 7), (10, 11)]

def step (x : ℕ) : Option (ℕ) :=
  program.findSome? fun (p,q) =>
    if (x*p) % q = 0 then some (x*p/q) else none

def run : ℕ → Option (ℕ)
  | 0 => some (2)
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_fractran_time_vampire
