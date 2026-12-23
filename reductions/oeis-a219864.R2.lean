import OMAStatements.S_oeis_a219864

-- Reduction oeis-a219864.R2 of A219864: Number of ways to write n as p+q with p and 2pq+1 both prime.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the infinite parity cases: even n > 7 and odd n > 7.

namespace OMA.R_oeis_a219864_R2

/-- H1: the even-n case of Sun's conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 < n → Even n →
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ Nat.Prime (2 * p * q + 1)

/-- H2: the odd-n case of Sun's conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 < n → Odd n →
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ Nat.Prime (2 * p * q + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219864.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a219864_R2
