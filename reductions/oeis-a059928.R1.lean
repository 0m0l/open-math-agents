import OMAStatements.S_oeis_a059928

-- Reduction oeis-a059928.R1 of OEIS A059928:
-- Periodic point counts of the toral automorphism of Lehmer's polynomial.
-- H1 is the unconditional algebraic theorem that every term a(n) = |det(A^n - I)|
-- is a perfect square (via the reciprocal symmetry of Lehmer's polynomial).
-- H2 is the open Mersenne-type primality conjecture for A087612 = sqrt(a(n)).

namespace OMA.R_oeis_a059928_R1

open OMA.S_oeis_a059928

/-- Known structural theorem: every periodic-point count `a n` (`n ≥ 1`) is a perfect square. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsSquare (a n)

/-- Open conjecture: the sequence of square roots `Nat.sqrt (a n)` contains infinitely many primes. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | 1 ≤ n ∧ (Nat.sqrt (a n)).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059928.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a059928_R1
