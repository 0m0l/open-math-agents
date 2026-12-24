import Mathlib

/-!
# Bonus Cryptid

Source: https://wiki.bbchallenge.org/wiki/Bonus_cryptid
Problem: https://lefttosolve.com/p/bonus-cryptid-bb25
Credit: @TheBeems

This is the stopping question for the arithmetic walk in the problem.
It starts at the specified intermediate configuration. An attempted
decrement at zero ends the walk. In particular, leaving the given rules
at A(3q+2, 0) does not assert that the underlying Turing machine halts.
-/

namespace OMA.S_bonus_cryptid_bb25

/-- One rule application, with an absorbing stopped state. -/
def advanceWalk : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => none
  | some (a, b) =>
    let q := a / 3
    if a % 3 = 1 then some (4 * q + 3, b + 3)
    else if b = 0 then none
    else if a % 3 = 0 then some (4 * q + 3, b - 1)
    else some (4 * q + 5, b - 1)

/-- Does the walk ever stop? -/
theorem main :
    ∃ t : ℕ, (advanceWalk^[t]) (some (1287547464911049659, 10)) = none := by
  sorry

end OMA.S_bonus_cryptid_bb25
