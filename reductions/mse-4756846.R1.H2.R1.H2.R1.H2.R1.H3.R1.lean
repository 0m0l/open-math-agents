import OMAReductions.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split off the exponent `41`, where a witness is known.

Credit: @bigdegenenergy

The leaf `R1.H2.R1.H2.R1.H2.R1.H3` asks for Fibonacci witnesses at six prime exponents.

* `H1`: the quotient at `(p, n) = (41, 129)` is prime. It has 1073 digits and passes
  probable-prime tests. This is a closed primality claim with no search left.
* `H2`: witnesses at the other five exponents `53, 67, 73, 107, 113`. A probable-prime search
  finds no witness with `1 < n < 240`.
-/

namespace OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-- The quotient at the exponent `41` and the index `129` is prime. -/
def H1 : Prop :=
  ((Nat.fib 129 ^ 41 + Nat.fib 130 ^ 41) / (Nat.fib 129 + Nat.fib 130)).Prime

/-- Fibonacci witnesses at the exponents `53`, `67`, `73`, `107` and `113`. -/
def H2 : Prop := ∀ p ∈ ([53, 67, 73, 107, 113] : List ℕ), ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

theorem main : H1 → H2 → OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 p hp
  rcases List.mem_cons.1 hp with h | h
  · subst h
    exact ⟨129, by norm_num, h1⟩
  · exact h2 p h

end OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1
