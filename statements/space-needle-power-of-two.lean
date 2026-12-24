import Mathlib.Data.Nat.Notation

/-!
# Space Needle: does this one-line sequence ever hit a power of two?

Problem: https://lefttosolve.com/cs/p/space-needle-power-of-two
Source: https://wiki.bbchallenge.org/wiki/Space_Needle
Credit: @thatoneguy006

The odd part of a positive integer uniquely gives 2a+1. A power of two occurs exactly at a=0, so no continuation beyond it is needed. Six is three times two, giving ten at the next step. Halving a positive even input strictly decreases it. Using the input as fuel therefore always reaches the odd part.
-/

namespace OMA.S_space_needle_power_of_two

def splitOdd (fuel x b : ℕ) : Option ℕ :=
  match fuel with
  | 0 => none
  | n+1 =>
    if x % 2 = 0 then splitOdd n (x/2) (b+1)
    else some b

def step (x : ℕ) : Option (ℕ) :=
  match splitOdd x x 0 with
  | none => none
  | some b =>
    let a := (x / 2^b) / 2
    if a = 0 then none else some (x + b + 3*a)

def run : ℕ → Option (ℕ)
  | 0 => some (6)
  | n + 1 => (run n).bind step

/-- No finite number of applications reaches the stop case. -/
theorem main : ∀ n : ℕ, run n ≠ none := by
  sorry

end OMA.S_space_needle_power_of_two
