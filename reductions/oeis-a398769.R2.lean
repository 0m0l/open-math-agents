import OMAStatements.S_oeis_a398769

-- Reduction oeis-a398769.R2 of A398769: Odd numbers k such that k is a multiple of (product of digits of k) * (sum of digits of k).
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split by whether the digit 5 occurs, independently of the digit-alphabet split in R1.

namespace OMA.R_oeis_a398769_R2

/-- H1: the case where the digit 5 occurs. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 2 = 1 →
    (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k →
    5 ∈ Nat.digits 10 k →
    1 ∈ Nat.digits 10 k

/-- H2: the complementary case where the digit 5 does not occur. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 2 = 1 →
    (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k →
    5 ∉ Nat.digits 10 k →
    1 ∈ Nat.digits 10 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398769.main := by
  intro h1 h2 k hk hdiv
  by_cases h5 : 5 ∈ Nat.digits 10 k
  · exact h1 k hk hdiv h5
  · exact h2 k hk hdiv h5

end OMA.R_oeis_a398769_R2
