import OMAStatements.S_oeis_a186886

namespace OMA.R_oeis_a186886_R1

open OMA.S_oeis_a186886

/-- Every relevant set is nonempty. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (S n).Nonempty

/-- The product of the shifted primes is the least element. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → IsLeast (S n) (∏ i ∈ Finset.range n, Nat.nth Nat.Prime (i + 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186886.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a186886_R1
