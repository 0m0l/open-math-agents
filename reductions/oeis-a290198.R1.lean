import OMAStatements.S_oeis_a290198

namespace OMA.R_oeis_a290198_R1

open OMA.S_oeis_a290198

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, n ≤ 3 → a n = Nat.fib (2 * n + 1))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 2 ^ (n + 1) - 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290198.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a290198_R1
