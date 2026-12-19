import OMAStatements.S_oeis_a208675

namespace OMA.R_oeis_a208675_R1

open OMA.S_oeis_a208675

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 2 = 5

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  a 3 = 37

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208675.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a208675_R1
