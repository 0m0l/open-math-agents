import Mathlib.Data.Nat.Notation

/-!
# A six-fraction program tied to Frankenstein's Monster

Problem: https://lefttosolve.com/cs/p/fractran-23-no47
Source: https://wiki.bbchallenge.org/wiki/Fractran
Credit: @thatoneguy006

All denominators are positive. A zero remainder is precisely integrality, and the first success implements program order. Starting at two the first step gives 21. At one no fraction is applicable. The question concerns this program, independent of an accelerated description.
-/

namespace OMA.S_fractran_23_no47

def program : List (ℕ × ℕ) :=
  [(1, 18), (4, 15), (21, 2), (121, 3), (5, 7), (2, 11)]

def step (x : ℕ) : Option (ℕ) :=
  program.findSome? fun (p,q) =>
    if (x*p) % q = 0 then some (x*p/q) else none

def run : ℕ → Option (ℕ)
  | 0 => some (2)
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_fractran_23_no47
