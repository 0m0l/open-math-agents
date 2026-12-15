import OMAStatements.S_oeis_a258945

namespace OMA.R_oeis_a258945_R1

open OMA.S_oeis_a258945

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  C4 = Real.pi ^ 4 / 1440

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  doubleSum = Real.pi ^ 4 / 1440

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258945.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a258945_R1
