import Mathlib.Data.Nat.Notation

/-!
# Fenrir: the five fractions between us and the 22nd Fractran Busy Beaver

Problem: https://lefttosolve.com/cs/p/fenrir-fractran-22
Source: https://wiki.bbchallenge.org/wiki/Fractran
Credit: @thatoneguy006

All denominators are positive. A zero remainder is precisely integrality, and the first success implements program order. Starting at two the first step gives 33. At one no fraction is applicable. The question concerns this program, independent of an accelerated description.
-/

namespace OMA.S_fenrir_fractran_22

def program : List (ℕ × ℕ) :=
  [(1, 15), (27, 77), (49, 3), (10, 49), (33, 2)]

def step (x : ℕ) : Option (ℕ) :=
  program.findSome? fun (p,q) =>
    if (x*p) % q = 0 then some (x*p/q) else none

def run : ℕ → Option (ℕ)
  | 0 => some (2)
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_fenrir_fractran_22
