import OMAStatements.S_oeis_a066337

namespace OMA.R_oeis_a066337_R1

open OMA.S_oeis_a066337

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  recurrence

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  generatingFunction

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066337.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a066337_R1
