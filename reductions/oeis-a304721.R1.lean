import OMAStatements.S_oeis_a304721

namespace OMA.R_oeis_a304721_R1

open OMA.S_oeis_a304721

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  {m : ℕ | P m}.Finite

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  {m : ℕ | P m}.ncard = 112

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304721.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a304721_R1
