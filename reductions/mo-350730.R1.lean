import OMAStatements.S_mo_350730

-- Reduction mo-350730.R1 of Primitive roots modulo primes related to Fibonacci numbers or Lucas numbers
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_350730_R1

open OMA.S_mo_350730

/-- Part (i): a primitive root which is a product of two Fibonacci numbers. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k m : ℕ, Nat.fib k * Nat.fib m < p ∧
    IsPrimitiveRoot ((Nat.fib k * Nat.fib m : ℕ) : ZMod p) (p - 1)

/-- Part (ii): a primitive root which is a product of two Lucas numbers. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k m : ℕ, lucas k * lucas m < p ∧
    IsPrimitiveRoot ((lucas k * lucas m : ℕ) : ZMod p) (p - 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_350730.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_350730_R1
