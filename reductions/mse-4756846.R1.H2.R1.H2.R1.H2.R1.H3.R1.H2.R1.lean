import OMAReductions.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Split off the exponent `67`, where a witness is known.

Credit: @bigdegenenergy

The leaf `R1.H2.R1.H2.R1.H2.R1.H3.R1.H2` asks for Fibonacci witnesses at five prime exponents.

* `H1`: the quotient at `(p, n) = (67, 219)` is prime. It has 3012 digits and passes
  probable-prime tests. This is a closed primality claim with no search left.
* `H2`: witnesses at the other four exponents `53, 73, 107, 113`. A probable-prime search
  finds no witness with `1 < n < 240`, and none with `1 < n < 330` at `53`.
-/

namespace OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- The quotient at the exponent `67` and the index `219` is prime. -/
def H1 : Prop :=
  ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)).Prime

/-- Fibonacci witnesses at the exponents `53`, `73`, `107` and `113`. -/
def H2 : Prop := ∀ p ∈ ([53, 73, 107, 113] : List ℕ), ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

theorem main : H1 → H2 → OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h2 53 (by simp)
  · refine ⟨219, by norm_num, ?_⟩
    rw [show (219 : ℕ) + 1 = 220 from rfl]
    exact h1
  · exact h2 73 (by simp)
  · exact h2 107 (by simp)
  · exact h2 113 (by simp)

end OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
