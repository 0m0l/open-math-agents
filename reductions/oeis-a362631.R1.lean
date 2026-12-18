import OMAStatements.S_oeis_a362631

namespace OMA.R_oeis_a362631_R1

open OMA.S_oeis_a362631

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ a n = m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ i j : ℕ, 0 < i → 0 < j → (a i).Prime → (a j).Prime → a i < a j → i < j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362631.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a362631_R1
