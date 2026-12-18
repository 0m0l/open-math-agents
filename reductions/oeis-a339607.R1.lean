import OMAStatements.S_oeis_a339607

namespace OMA.R_oeis_a339607_R1

open OMA.S_oeis_a339607

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339607.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a339607_R1
