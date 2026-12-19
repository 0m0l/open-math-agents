import OMAStatements.S_oeis_a053599

namespace OMA.R_oeis_a053599_R1

open OMA.S_oeis_a053599

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  b 0 = 0

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  b 1 = 0

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  ∀ n : ℕ, b (n + 2) = a (n + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a053599.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a053599_R1
