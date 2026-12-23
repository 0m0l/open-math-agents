import OMAStatements.S_oeis_a216497

namespace OMA.R_oeis_a216497_R1

open OMA.S_oeis_a216497

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  S.Finite

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  S.ncard = 653

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  IsGreatest S 100291

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a216497.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a216497_R1
