import OMAStatements.S_oeis_a274605

namespace OMA.R_oeis_a274605_R1

open OMA.S_oeis_a274605

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  IsTerm 23268

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ k : ℕ, 23268 < k → ¬ IsTerm k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274605.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a274605_R1
