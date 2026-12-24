import Mathlib

/-!
# A316589: Prime numbers p whose number of steps to reach 1 in Collatz (3x+1) problem is a prime number k and, in addition, the least prime n

Source: https://oeis.org/A316589

Formalization: AI-generated with OpenAI Codex (gpt-6.1-terra), orchestrated by Claude Code, submitted by Fran Suskovic Stipanovic (@hungryfish123).

The entry verifies that 149 and 163 are prime and each reaches 1 in 23 Collatz steps, with 23 prime, and identifies the intervening primes and their nonprime step counts. The Collatz map halves even numbers and sends odd numbers to three times the number plus one, counting each application as one step and stopping at the first occurrence of 1. The step count is computed with 100 steps of fuel and returns none if 1 is not reached within that fuel; the stated counts return some exact numbers. The interval of primes is the open interval from 149 to 163.
-/

namespace OMA.S_oeis_a316589

/-- One ordinary Collatz step. -/
def collatz (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- First hitting time of 1 within the given fuel, or none if fuel is exhausted. -/
def stepsWithin : Nat → Nat → Option Nat
  | 0, n => if n = 1 then some 0 else none
  | fuel + 1, n => if n = 1 then some 0 else (stepsWithin fuel (collatz n)).map Nat.succ

/-- First hitting time of 1, searched for up to 100 steps. -/
def steps (n : Nat) : Option Nat := stepsWithin 100 n

theorem main : Nat.Prime 149 ∧ steps 149 = some 23 ∧ Nat.Prime 23 ∧
    (Finset.Ioo 149 163).filter Nat.Prime = {151, 157} ∧
    steps 151 = some 15 ∧ steps 157 = some 36 ∧ ¬ Nat.Prime 15 ∧
    ¬ Nat.Prime 36 ∧ Nat.Prime 163 ∧ steps 163 = some 23 := by
  sorry

end OMA.S_oeis_a316589
