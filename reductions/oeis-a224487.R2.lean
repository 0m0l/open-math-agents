import OMAStatements.S_oeis_a224487

-- Reduction oeis-a224487.R2 of A224487: Least integer b > F(n) such that sum_{k=1}^n F(k)*b^{k-1} is prime, where F = A000045.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split both parts of Sun's conjecture by parity of n.

namespace OMA.R_oeis_a224487_R2

open OMA.S_oeis_a224487

/-- H1: both parts of the conjecture for even n > 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Even n →
    (∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite

/-- H2: both parts of the conjecture for odd n > 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    (∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224487.main := by
  intro h1 h2
  constructor
  · intro n hn
    rcases Nat.even_or_odd n with he | ho
    · exact (h1 n hn he).1
    · exact (h2 n hn ho).1
  · intro n hn
    rcases Nat.even_or_odd n with he | ho
    · exact (h1 n hn he).2
    · exact (h2 n hn ho).2

end OMA.R_oeis_a224487_R2
