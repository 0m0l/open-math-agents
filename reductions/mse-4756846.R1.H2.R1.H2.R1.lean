import OMAReductions.R_mse_4756846_R1_H2_R1
import Mathlib

/-!
Split off the exponent `29`.

Credit: @bigdegenenergy

The leaf `R1.H2.R1.H2` asks for Fibonacci witnesses at thirteen prime exponents.

* `H1`: the exponent `29`. The quotient at `n = 24` is a prime with 137 digits.
* `H2`: the other twelve exponents.
-/

namespace OMA.R_mse_4756846_R1_H2_R1_H2_R1

/-- A Fibonacci witness at the exponent `29`. -/
def H1 : Prop := ∀ p ∈ ([29] : List ℕ), ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

/-- Fibonacci witnesses at the other twelve exponents. -/
def H2 : Prop := ∀ p ∈ ([37, 41, 47, 53, 59, 67, 73, 89, 97, 103, 107, 113] : List ℕ),
  ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

theorem main : H1 → H2 → OMA.R_mse_4756846_R1_H2_R1.H2 := by
  intro h1 h2 p hp
  rcases List.mem_cons.1 hp with h | h
  · subst h
    exact h1 29 (List.mem_singleton.2 rfl)
  · exact h2 p h

end OMA.R_mse_4756846_R1_H2_R1_H2_R1
