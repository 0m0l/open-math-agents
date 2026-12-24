import OMAReductions.R_mse_4756846_R1_H2_R1_H2_R1
import Mathlib

/-!
Group the twelve exponents by the size of the smallest known witness.

Credit: @bigdegenenergy

The leaf `R1.H2.R1.H2.R1.H2` asks for Fibonacci witnesses at twelve prime exponents.
A probable-prime search over `1 < n < 200` gives these smallest witnesses.

* `H1`: the exponents `47` and `89`. The quotients at `n = 17` and `n = 8` are probable
  primes with 157 and 135 digits.
* `H2`: the exponents `37, 59, 97, 103`. The quotients at `n = 37, 37, 14, 15` are probable
  primes with 274, 441, 268 and 306 digits.
* `H3`: the exponents `41, 53, 67, 73, 107, 113`. The search finds only `n = 129` at `41`
  (1073 digits) and no witness at the other five exponents.
-/

namespace OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1

/-- Fibonacci witnesses at the exponents `47` and `89`. -/
def H1 : Prop := ∀ p ∈ ([47, 89] : List ℕ), ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

/-- Fibonacci witnesses at the exponents `37`, `59`, `97` and `103`. -/
def H2 : Prop := ∀ p ∈ ([37, 59, 97, 103] : List ℕ), ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

/-- Fibonacci witnesses at the exponents without a small witness. -/
def H3 : Prop := ∀ p ∈ ([41, 53, 67, 73, 107, 113] : List ℕ), ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

theorem main : H1 → H2 → H3 → OMA.R_mse_4756846_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 p hp
  have hsplit : p ∈ ([47, 89] : List ℕ) ∨ p ∈ ([37, 59, 97, 103] : List ℕ) ∨
      p ∈ ([41, 53, 67, 73, 107, 113] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  rcases hsplit with h | h | h
  · exact h1 p h
  · exact h2 p h
  · exact h3 p h

end OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1
