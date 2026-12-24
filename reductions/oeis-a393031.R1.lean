import OMAStatements.S_oeis_a393031

namespace OMA.R_oeis_a393031_R1

open OMA.S_oeis_a393031

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ways 1919 = 4

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, ways n = 4 → n ≤ 1919

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393031.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a393031_R1
