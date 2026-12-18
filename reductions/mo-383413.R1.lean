import OMAStatements.S_mo_383413

namespace OMA.R_mo_383413_R1

open OMA.S_mo_383413

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Transcendental ℚ cOne

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Transcendental ℚ cTwo

theorem main : H1 → H2 → type_of% @OMA.S_mo_383413.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_383413_R1
